// WhoLiked VRChat - serveur minimal.
// GET /u/<pseudo>  -> texte lu par Udon (likes "L" + republications "F" du pseudo, chaque video recoit un numero de slot)
// GET /v/<slot>    -> flux mp4 de la video (proxy, Range supporte) pour le lecteur video VRChat
// Le cookie du compte bot est lu dans cookie.txt (ou la variable TT_COOKIE). Jamais renvoye au client.
const http = require("http");
const fs = require("fs");
const crypto = require("crypto");
const https = require("https");
const { spawn } = require("child_process");
const axios = require("axios");
// connexions TLS reutilisees vers TikTok : evite une poignee de main par requete
axios.defaults.httpsAgent = new https.Agent({ keepAlive: true, maxSockets: 64 });
const { TiktokService } = require("@tobyg74/tiktok-api-dl/lib/services/tiktokService");
const { _getUserLikedParams, _getUserRepostsParams } = require("@tobyg74/tiktok-api-dl/lib/constants/params");

const PORT = +process.env.PORT || 8787;
const SLOTS = +process.env.SLOTS || 16384; // doit egaler le nombre d'URL /v/N pre-cuites dans le monde
// Les instances ouvertes avant le monde du 16/12/2026 n'ont que 4096 liens : elles ne recoivent que des numeros en dessous.
// Le nouveau monde se reconnait a ses liens : /u//pseudo (deux barres) et /k/<n>?w ; les anciens serveurs les comprennent aussi.
const OLD_SLOTS = Math.min(4096, SLOTS);
const isNewWorld = (url) => url.startsWith("/u//") || /^\/k\/\d+\?w$/.test(url);
// Videos tirees au hasard par liste et par joueur : 25, pour une partie de 50 manches a 2 joueurs. Avec 40, les 4096 numeros
// faisaient un tour complet en 2 a 5 min la nuit (inscriptions des 14 et 15/12 rejouees) : des numeros d'une partie en cours
// passaient a la video d'un autre joueur (~18 % des manches d'une partie de 8 min ; 0 % avec 25 et le recyclage ci-dessous).
const PER_LIST = 25;
const MAX_FETCH = 200;        // videos lues chez TikTok par liste (reponse apres ~12 s, le reste en fond) ; 300 -> 200 le 14/12 : un tiers de demandes en moins chez TikTok
const COOKIE = (process.env.TT_COOKIE || fs.readFileSync(__dirname + "/cookie.txt", "utf8")).trim();
const UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/107.0.0.0 Safari/537.36 Edg/107.0.1418.35";

let BOOT = String(Date.now()); // les slots vivent en memoire : un redemarrage les invalide (sauf passage de relais)
// Version affichee au monde (ligne 3 de la page d'accueil) : le monde previent les joueurs quand elle change.
// Sur nos serveurs, c'est le commit GitHub reellement installe (lu dans .git, mis a jour par wholiked-update) :
// le menu debug du monde le compare au dernier commit de GitHub.
function gitCommit() {
  try {
    const head = fs.readFileSync(__dirname + "/.git/HEAD", "utf8").trim();
    if (!head.startsWith("ref: ")) return head; // HEAD detache : c'est deja le commit
    const ref = head.slice(5);
    try { return fs.readFileSync(__dirname + "/.git/" + ref, "utf8").trim(); }
    catch { const l = fs.readFileSync(__dirname + "/.git/packed-refs", "utf8").split("\n").find((x) => x.endsWith(" " + ref)); return l ? l.split(" ")[0] : ""; }
  } catch { return ""; }
}
const VER = (process.env.RENDER_GIT_COMMIT || gitCommit() || "local").slice(0, 12);
const slots = new Array(SLOTS).fill(null); // slot -> { id, author, play }
const slotUse = new Map(); // numero -> derniere utilisation, du plus ancien au plus recent : le plus ancien est recycle en premier
for (let i = 0; i < SLOTS; i++) slotUse.set(i, 0);
const touch = (s) => { slotUse.delete(s); slotUse.set(s, Date.now()); };
let slotAge = Infinity; // diagnostic : plus jeune numero recycle depuis la derniere ligne diag
// Une meme video garde le meme slot (re-inscription, deux joueurs qui l'ont likee) :
// l'historique "deja passee" du monde, tenu par numero de slot, la reconnait.
const slotOf = new Map(); // id TikTok -> slot
const held = (v) => { const s = slots[slotOf.get(v.id)]; return !!s && s.id === v.id; };
const take = (v, max = SLOTS) => { // max : nombre de liens que le monde du joueur connait
  const old = slotOf.get(v.id);
  if (old !== undefined && old < max && slots[old] && slots[old].id === v.id) { slots[old] = v; touch(old); return old; }
  let s, used;
  for ([s, used] of slotUse) if (s < max) break; // le plus ancien ; s'arrete au 1er tour pour le nouveau monde
  slotAge = Math.min(slotAge, Date.now() - used); touch(s);
  if (slots[s] && slotOf.get(slots[s].id) === s) slotOf.delete(slots[s].id);
  slots[s] = v; slotOf.set(v.id, s);
  return s;
};
// Videos lues recemment (toutes instances) : evitees pendant NO_REPEAT_MS dans les nouveaux tirages.
const NO_REPEAT_MS = 30 * 86400000; // 30 j : jamais vues d'abord, puis les plus anciennement vues (ne bloque jamais)
const PLAYED_MAX = 500000;           // ~19 Mo sur disque au maximum, ~15 jours (200000 atteint le 20/12 : 8 jours seulement)
const SYNC_MAX = 200000;             // copie envoyee aux autres serveurs : ~7,6 Mo, ils ont 15 s pour la recevoir et la fusionnent avec la leur
const playedAt = new Map(); // id TikTok -> date de lecture, dans l'ordre des lectures (la plus ancienne en tete)
// Sauvegarde sur disque : l'historique survit aux mises a jour et redemarrages.
// StateDirectory=wholiked dans le service systemd -> /var/lib/wholiked ; sinon a cote de server.js.
const PLAYED_FILE = (process.env.STATE_DIRECTORY || __dirname) + "/played.json";
let playedDirty = false;
try {
  for (const [id, t] of JSON.parse(fs.readFileSync(PLAYED_FILE, "utf8"))) if (Date.now() - t < NO_REPEAT_MS) playedAt.set(id, t);
} catch (e) { if (e.code !== "ENOENT") console.error("historique illisible :", e.message); }
function markPlayed(id, t = Date.now()) {
  if ((playedAt.get(id) || 0) >= t) return;
  playedAt.delete(id); playedAt.set(id, t); // en fin de Map : l'ordre reste chronologique
  for (const k of playedAt.keys()) { if (playedAt.size <= PLAYED_MAX) break; playedAt.delete(k); }
  playedDirty = true;
}
function savePlayed() {
  if (!playedDirty) return;
  try { fs.writeFileSync(PLAYED_FILE + ".tmp", JSON.stringify([...playedAt])); fs.renameSync(PLAYED_FILE + ".tmp", PLAYED_FILE); memState = "OK"; playedDirty = false; } // rate : reessaye dans 5 min
  catch (e) { memState = "KO " + (e.code || "?"); console.error("sauvegarde historique impossible :", e.message); }
}
// Etat de la memoire sur disque, affiche dans le menu debug du monde (ligne 4 "MEM:") : OK si le dossier est inscriptible
// (KO EROFS = commande StateDirectory jamais lancee sur ce serveur), puis selon la derniere sauvegarde.
let memState;
try { fs.accessSync(PLAYED_FILE.slice(0, PLAYED_FILE.lastIndexOf("/")), fs.constants.W_OK); memState = "OK"; }
catch (e) { memState = "KO " + (e.code || "?"); }
if (require.main === module) {
  setInterval(savePlayed, 5 * 60000).unref();
  for (const sig of ["SIGTERM", "SIGINT"]) process.on(sig, () => { savePlayed(); saveRelay(); process.exit(0); });
}
// Copie de secours de l'historique de l'autre serveur, deposee par la surveillance de l'hote (seed.json, format de /state) :
// sert quand l'autre serveur s'est eteint d'un coup et ne peut plus etre interroge. Fusionnee puis supprimee.
const SEED_FILE = PLAYED_FILE.slice(0, PLAYED_FILE.lastIndexOf("/")) + "/seed.json";
function loadSeed() {
  let raw;
  try { raw = fs.readFileSync(SEED_FILE, "utf8"); } catch { return 0; }
  try { fs.unlinkSync(SEED_FILE); } catch {}
  let n = 0;
  try {
    for (const [id, t] of JSON.parse(raw).playedAt || []) if (typeof id === "string" && Date.now() - t < NO_REPEAT_MS) { markPlayed(id, +t); n++; }
    console.log("copie de l'autre serveur fusionnee : " + n + " videos vues");
  } catch (e) { console.error("copie de l'autre serveur illisible :", e.message); }
  return n;
}
if (require.main === module) { loadSeed(); setInterval(loadSeed, 30000).unref(); }
// Une video en echec n'est pas "vue", mais on ne la repropose pas avant 1 h (sinon elle reviendrait a chaque partie).
const FAIL_MS = 3600000, failedAt = new Map();
// Videos que TikTok ne rend plus (supprimee, compte prive, refusee ici, sans lien). La nuit du 18/12, 10 d'entre elles ont ete
// redemandees chez TikTok chaque seconde pendant 2 a 3 min. Les codes 10101 et 100004 sont passagers : l'essai suivant marche.
const DEAD = [10204, 10216, 10222, 10231], deadAt = new Map();
const isDead = (v) => Date.now() - (deadAt.get(v.id) || 0) < FAIL_MS;
function dead(v, why) {
  if (deadAt.size >= 5000) deadAt.clear();
  deadAt.set(v.id, Date.now()); failedAt.set(v.id, Date.now());
  return new Error("illisible chez TikTok (" + why + ")");
}
// Une autre video de la meme liste prend ce numero pour tout le monde : la manche reste juste. Jamais vue et sans numero de preference.
// 3 remplacantes au plus par numero : si TikTok se met a tout refuser, on ne lui redemande pas toute la liste.
function replaceDead(slot, v) {
  const n = (v.sub || 0) + 1, hit = lists.get(v.from), rank = (o) => (held(o) ? 2 : 0) + (recent(o) ? 1 : 0);
  const ok = n > 3 || !hit ? [] : hit.list.filter((o) => !o.conv && o.id !== v.id && !(Date.now() - (failedAt.get(o.id) || 0) < FAIL_MS));
  if (!ok.length) return null;
  const alt = { ...ok.reduce((a, b) => (rank(b) < rank(a) ? b : a)), sub: n };
  slots[slot] = alt; slotOf.delete(v.id); convStats.mortes++;
  if (!held(alt)) slotOf.set(alt.id, slot);
  return alt;
}
const recent = (v) => Date.now() - (playedAt.get(v.id) || 0) < NO_REPEAT_MS || Date.now() - (failedAt.get(v.id) || 0) < FAIL_MS;

// Signatures TikTok : la bibliotheque monte 2 faux navigateurs (jsdom) neufs par page puis les jette : ~34 ms de CPU par page
// et beaucoup de memoire a ramasser quand des dizaines de listes se lisent ensemble. On en garde un seul, charge une fois
// (~15 ms par page). S'il plante, ou si TikTok refuse une page signee avec lui, on le jette et on refait la page avec un neuf.
const signer = new TiktokService();
const { JSDOM } = require(require.resolve("jsdom", { paths: [require.resolve("@tobyg74/tiktok-api-dl")] }));
let signWin = null, signUses = 0;
const signStats = { neufs: 0, relances: 0, vides: 0 }; // diagnostic
function dropSignWindow() { try { if (signWin) signWin.close(); } catch {} signWin = null; }
function signWindow() {
  if (signWin && signUses < 1000) { signUses++; return signWin; } // renouvele de temps en temps : son etat interne ne grossit pas sans fin
  dropSignWindow();
  const w = new JSDOM("", signer.getJsdomOptions()).window;
  w.eval(signer.signaturejs);
  w.byted_acrawler.init({ aid: 24, dfp: true });
  w.eval(signer.webmssdk);
  signWin = w; signUses = 1; signStats.neufs++;
  return w;
}
// Meme requete qu'avant (generateSignature puis generateXBogus, qui rajoute _signature une 2e fois avant de calculer le X-Bogus).
function signUrl(url) {
  const w = signWindow();
  const sig = w.byted_acrawler.sign({ url: url.toString() });
  url.searchParams.append("_signature", sig);
  url.searchParams.append("_signature", sig);
  url.searchParams.append("X-Bogus", w._0x32d649(url.searchParams.toString()));
}
async function fetchPage(path, qs, retry = true) {
  const again = () => { dropSignWindow(); signStats.relances++; return fetchPage(path, qs, false); }; // une seule relance, navigateur neuf
  const url = new URL(`https://www.tiktok.com${path}?${qs}`);
  try { signUrl(url); } catch (e) { if (retry) return again(); throw e; }
  let data;
  try {
    ({ data } = await axios.get(url.toString(), {
      timeout: 15000,
      headers: { "user-agent": UA, cookie: COOKIE, "x-tt-params": signer.generateXTTParams(url.searchParams.toString()) },
    }));
  } catch (e) {
    const st = e.response && e.response.status;
    if (retry && st >= 400 && st < 500) return again(); // refus (4xx) : peut-etre la signature
    throw e; // delai depasse, panne TikTok : pas la faute du navigateur
  }
  // Reponse vide ou page HTML : TikTok qui freine, ou republications cachees. Pas de relance : la nuit du 12/12, 1788 relances
  // avec un navigateur neuf ont toutes repondu vide aussi (et doublaient les demandes pendant que TikTok freinait).
  // Les lectures en fond (joueurs deja servis) se mettent en pause 30 s : on laisse TikTok souffler.
  if (!data || typeof data !== "object") { signStats.vides++; bgPauseUntil = Date.now() + 30000; }
  return data || {};
}

// Jusqu'a MAX_FETCH videos page par page (30 par page), puis PER_LIST tirees au hasard :
// chaque inscription donne un autre tirage, et pas seulement les plus recentes.
// Depuis Render, TikTok repond lentement (~10-15 s par page) et les pages se suivent (curseur = date) :
// on repond au joueur apres FIRST_MS avec ce qu'on a, et la suite se charge en fond dans la meme liste.
// Le monde redemande un tirage a chaque fin de partie : il pioche alors dans la liste complete.
// Liste gardee 2 h : un joueur qui se re-inscrit (Retry, nouvelle partie) repond tout de suite avec un nouveau tirage.
// 30 min -> 2 h le 14/12 : un joueur se reinscrit ~6 fois par nuit, 24 % de lectures TikTok en moins (nuit du 13/12 rejouee).
// Les liens video des listes sont valables 48 h (mesure le 14/12).
const LIST_TTL = 2 * 3600000;
const FIRST_MS = +process.env.FIRST_MS || 12000; // le joueur attend au plus ~12 s (+ la page en cours)
const BG_MAX_MS = 180000;     // chargement en fond : 3 min max
const LIST_OLD = 12 * 3600000; // passe 2 h, la liste ne sert plus que de secours si TikTok refuse de la relire
const lists = new Map(); // kind+id -> { t, list }
// Une liste (~300 liens TikTok) pese plusieurs centaines de Ko : l'ancien plafond de 2000 listes depassait la memoire
// de Node (~520 Mo) -> 3 plantages la nuit du 10/12 (970 pseudos). On jette les listes perimees (> LIST_OLD)
// et on en garde 1200 au plus (pic de la nuit du 13/12 avec 2 h : 1208 ; ~200 videos par liste, tas limite a 1200 Mo).
const LISTS_MAX = 1200;
function keepList(key, hit) {
  const now = Date.now();
  for (const [k, h] of lists) if (now - h.t > LIST_OLD) lists.delete(k);
  lists.delete(key); lists.set(key, hit); // en fin de Map : la plus recente
  for (const k of lists.keys()) { if (lists.size <= LISTS_MAX) break; lists.delete(k); }
}
// 1re page vide sans code de statut = TikTok bloque notre adresse (de vrais likes prives ont un statut 0). 3 de suite : on arrete
// de demander 20 s, puis UN SEUL essai part ; encore vide : 40 s, 80 s, 2 min au plus (le monde reessaie seul toutes les 5 min).
const FREINE = "TikTok freine : reessaie dans quelques minutes";
const brake = { L: { n: 0, until: 0, wait: 0, probe: false }, R: { n: 0, until: 0, wait: 0, probe: false } };
function braking(kind, empty) {
  const b = brake[kind], now = Date.now();
  if (!empty) { Object.assign(b, { n: 0, until: 0, wait: 0, probe: false }); return false; }
  if (++b.n >= 3 && (b.probe || b.until <= now)) { b.wait = Math.min(b.wait * 2 || 20000, 120000); b.until = now + b.wait; b.probe = false; tokens = Math.min(tokens, 5); } // et on reprend doucement
  return true;
}
function blocked(kind) {
  const b = brake[kind], now = Date.now();
  if (b.until > now) return true;
  if (b.wait) { b.until = now + 20000; b.probe = true; } // fin de pause : celui-ci essaie, les autres attendent sa reponse (20 s : delai max d'une page)
  return false;
}
// Rythme des pages de listes. Mesure du 13 au 16/12 : jamais de blocage jusqu'a ~30 listes en 5 min (~200 pages), blocage a chaque
// fois a partir de ~40 (~290 pages), toujours apres un redemarrage (tout le monde se reinscrit d'un coup). Ici : 40 pages d'un coup puis
// 0,6/s, soit 220 au plus en 5 min. La 1re page (celle que le joueur attend) passe avant les suites, qui laissent 20 places libres.
const PACE = 0.6, BURST = 40, KEEP = 20;
let tokens = BURST, tokAt = Date.now();
async function turn(first) {
  for (const t0 = Date.now(); ;) {
    const now = Date.now();
    tokens = Math.min(BURST, tokens + Math.max(0, now - tokAt) / 1000 * PACE); tokAt = now;
    if (tokens >= (first ? 1 : KEEP)) { tokens--; return; }
    if (first && now - t0 > 15000) throw new Error(FREINE); // trop de monde d'un coup : le monde reessaie seul
    await new Promise((r) => setTimeout(r, 500));
  }
}
async function fetchList(kind, id, secUid) {
  const key = kind + id;
  let hit = lists.get(key);
  if (!hit || Date.now() - hit.t > LIST_TTL) {
    const old = hit;
    try {
      if (brake[kind].until > Date.now()) throw new Error(FREINE);
      hit = { t: Date.now(), list: [] };
      await readList(kind, id, secUid, hit); // rend la main apres la 1re salve ; la liste continue de grandir
      // liste vide gardee 30 s seulement : le joueur peut la rendre publique puis Retry, mais un Retry en boucle ne sollicite plus TikTok
      keepList(key, hit.list.length ? hit : { t: Date.now() - LIST_TTL + 30000, list: [] });
    } catch (e) { if (!old || !old.list.length) throw e; hit = old; } // TikTok bloque ou en panne : son ancienne liste plutot qu'une erreur
  }
  const list = [...hit.list];
  for (let i = list.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [list[i], list[j]] = [list[j], list[i]]; }
  // d'abord les videos pas vues recemment ; s'il en manque, les plus anciennement vues
  const ok = list.filter((v) => !v.conv || convOk(v)), fresh = ok.filter((v) => !recent(v));
  const seen = ok.filter(recent).sort((a, b) => (playedAt.get(a.id) || Infinity) - (playedAt.get(b.id) || Infinity) || 0);
  // celles qui ont deja un numero d'abord : un nouveau tirage ne consomme des numeros que pour remplacer les videos passees
  const all = [...fresh.filter(held), ...fresh.filter((v) => !held(v)), ...seen];
  let out = [], nConv = 0; const spare = [];
  for (const v of all) {
    if (out.length < PER_LIST && (!v.conv || nConv < PER_CONV)) { out.push(v); if (v.conv) nConv++; }
    else if (!v.conv) { spare.push(v); if (spare.length >= PER_CONV) break; }
  }
  out = out.map((v) => (v.conv ? { ...v, alt: spare.shift() } : v)) // alt : sa remplacante si la conversion n'aboutit pas a temps
    .filter((v) => v.conv !== "lourde" || v.alt);
  out.total = hit.list.length; // nombre deja charge (affiche dans le menu debug du monde)
  return out;
}

// Qualite : le lecteur du monde affiche 720p au plus (maximumResolution 720), donc on vise 720p / 3 Mb/s ;
// a defaut 1080p / 6 Mb/s. TikTok sert d'habitude du H.264 540-720p a ~1 Mb/s ; certaines videos "original" montent
// a 15-24 Mb/s sans version plus legere : le lecteur VRChat recevait les premieres images puis calait (debit trop haut
// pour le serveur et les joueurs). Celles-la (pick -> null) passent par la conversion plus bas, ou sont ecartees sans ffmpeg.
// La plus legere d'au moins 540p, depuis le 16/12 : la connexion du serveur sature le soir (-18 % a envoyer, mesure sur 150 videos).
const CAPS = [[720, 3e6], [1080, 6e6]];
function pick(vi) {
  const fits = (w, h, fps, br, dim, bps) => Math.min(w || 0, h || 0) <= dim && !(fps > 60) && !(br > bps);
  const alts = (vi.bitrateInfo || []).filter((b) => b.CodecType === "h264" && b.PlayAddr && (b.PlayAddr.UrlList || []).length);
  for (const [dim, bps] of CAPS) {
    const ok = alts.filter((b) => fits(b.PlayAddr.Width, b.PlayAddr.Height, b.BitrateFPS, b.Bitrate, dim, bps)).sort((a, b) => a.Bitrate - b.Bitrate);
    const light = ok.find((b) => b.Bitrate > 0 && Math.min(b.PlayAddr.Width, b.PlayAddr.Height) >= 540), main = fits(vi.width, vi.height, 0, vi.bitrate, dim, bps);
    if (light && !(main && vi.bitrate <= light.Bitrate)) return { play: light.PlayAddr.UrlList[0] };
    if (main) return { play: vi.playAddr };
    if (ok.length) return { play: ok[ok.length - 1].PlayAddr.UrlList[0] };
  }
  return null;
}
// Publication de la liste TikTok -> ce qu'on garde (null : rien a lire). conv : a convertir avant de l'envoyer.
function listItem(v, viaPage) {
  if (!v.author) return null;
  const vi = v.video || {}, it = { id: v.id, author: v.author.uniqueId, viaPage };
  if (v.imagePost) return { ...it, play: "images:" + v.id, conv: "images" };
  if (!vi.playAddr) return null;
  const pk = pick(vi);
  if (pk) return { ...it, ...pk };
  const secs = Math.max(1, vi.duration || CONV_SECS), part = Math.min(1, CONV_SECS / secs);
  return { ...it, play: vi.playAddr, conv: "lourde", bytes: (+vi.size || (vi.bitrate || 25e6) / 8 * secs) * part,
    work: secs * part * ((vi.width || 1080) * (vi.height || 1920)) / (1080 * 1920) * (/hevc|h265|bytevc1/i.test(vi.codecType || "") ? 1.7 : 1) };
}

// diagnostic visible sur la page d'accueil du serveur (aucune donnee sensible) : pages lues et raison de l'arret
const diag = [];
function note(kind, pages, items, raw, why, t0) {
  diag.push(`${new Date().toISOString().slice(11, 19)} ${kind} pages=${pages} videos=${items} brut=${raw} ${Date.now() - t0}ms arret=${why}`);
  if (diag.length > 12) diag.shift();
}

// Remplit hit.list page apres page. La promesse rendue se resout des que FIRST_MS est passe (ou a la fin),
// et echoue seulement si la toute premiere page est refusee.
let reading = 0; // listes en cours de lecture chez TikTok (diagnostic)
// Diagnostic du 12/12 : 30 lectures simultanees (tout le monde se reinscrit apres un redemarrage) -> tas a 855 Mo,
// retombe a 58 Mo une fois finies. Chaque joueur recoit sa 1re reponse sans attendre ; la SUITE de la lecture (pages en
// fond) passe par une file : 6 au plus en meme temps.
const BG_READS = 6;
let bgActive = 0, bgPauseUntil = 0; const bgQueue = [];
const bgAcquire = () => bgActive < BG_READS ? (bgActive++, Promise.resolve()) : new Promise((r) => bgQueue.push(r));
function bgRelease() { const next = bgQueue.shift(); if (next) next(); else bgActive--; }
function readList(kind, id, secUid, hit) {
  const seenIds = new Set(), nc = { images: 0, lourde: 0 };
  let cursor = 0, raw = 0, page = 0, why = "max", answered = false, ok, ko, firstAt = 0;
  const ready = new Promise((res, rej) => { ok = res; ko = rej; });
  const answer = (err) => { if (answered) return; answered = true; firstAt = hit.list.length; err ? ko(err) : ok(); };
  const t0 = Date.now();
  let bg = false, tBg = 0; // tBg : debut de la suite en fond (l'attente dans la file ne compte pas dans BG_MAX_MS)
  const timer = setTimeout(() => { if (hit.list.length) answer(); }, FIRST_MS);
  (async () => {
    let retried = false;
    for (; page < 16 && seenIds.size < MAX_FETCH; page++) { // ~1 video sur 6 n'a pas de lien lisible : ~8 pages pour en avoir 200
      if (answered && !bg) { await bgAcquire(); bg = true; tBg = Date.now(); } // joueur deja servi : la suite attend son tour
      if (bg && bgPauseUntil > Date.now()) await new Promise((r) => setTimeout(r, bgPauseUntil - Date.now())); // TikTok freine
      if (Date.now() - (bg ? tBg : t0) >= BG_MAX_MS) { why = "temps"; break; }
      const qs = kind === "L"
        ? _getUserLikedParams(id, secUid, 30).replace(/cursor=\d+/, "cursor=" + cursor)
        : _getUserRepostsParams(secUid, cursor, 30);
      let d;
      try { await turn(page === 0); if (page === 0 && blocked(kind)) throw new Error(FREINE); d = await fetchPage(kind === "L" ? "/api/favorite/item_list/" : "/api/repost/item_list/", qs); }
      catch (e) { why = "refus:" + String(e.message).slice(0, 40); if (page === 0) { clearTimeout(timer); note(kind, 0, 0, 0, why, t0); return answer(e); } break; } // refus TikTok : on garde les pages deja lues
      if (page === 0 && braking(kind, d.statusCode === undefined)) { clearTimeout(timer); note(kind, 0, 0, 0, "bloque par TikTok", t0); return answer(new Error(FREINE)); }
      // reponse vide en fond : la meme page est redemandee une fois apres la pause, au lieu de couper la liste
      if (bg && d.statusCode === undefined && !retried) { retried = true; page--; continue; }
      raw += (d.itemList || []).length;
      for (const v of d.itemList || []) {
        const it = seenIds.has(v.id) ? null : listItem(v, kind === "R");
        if (!it) continue;
        seenIds.add(v.id); it.from = kind + id; // sa liste : replaceDead y prend une remplacante
        if (it.conv) nc[it.conv]++;
        if (!it.conv || ffmpegOk) hit.list.push(it);
      }
      if (Date.now() - t0 >= FIRST_MS && hit.list.length) answer();
      if (!d.hasMore || !(d.itemList || []).length || !d.cursor) {
        why = `fin(hasMore=${!!d.hasMore},n=${(d.itemList || []).length},status=${d.statusCode})`;
        page++; break;
      }
      cursor = d.cursor;
    }
    clearTimeout(timer);
    const early = answered ? ` reponse_a=${firstAt}` : "";
    answer();
    note(kind, page, hit.list.length, raw, `${why}${early} images=${nc.images} lourdes=${nc.lourde}`, t0);
  })().catch((e) => { clearTimeout(timer); answer(e); }).finally(() => { reading--; if (bg) bgRelease(); });
  reading++;
  return ready;
}

// Page profil avec le cookie (sans cookie, TikTok bloque les IP de serveurs cloud comme Render).
const PAGE_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36";
// Pare-feu SlardarWAF : <p id="cs" class="BASE64(JSON)"> contient v.a / v.c (prefixe et empreinte sha256).
// Il faut trouver i tel que sha256(prefixe + i) = empreinte, puis renvoyer le JSON avec d = base64(i)
// dans le cookie nomme par <p id="wci" class="...">. Meme methode que yt-dlp pour TikTok.
let wafCookie = "", wafInfo = "", pauseUntil = 0;
function solveWaf(html) {
  const attr = (id) => (new RegExp(`<p id="${id}" class="([^"]*)"`).exec(html) || [])[1];
  const cs = attr("cs"), name = attr("wci") || "_wafchallengeid";
  if (!cs) { wafInfo = "pas-de-cs"; return null; }
  let ch;
  try { ch = JSON.parse(Buffer.from(cs, "base64").toString("utf8")); } catch { wafInfo = "cs-illisible"; return null; }
  const v = ch.v || {};
  const A = Buffer.from(String(v.a || ""), "base64"), C = Buffer.from(String(v.c || ""), "base64");
  for (const [pre, want] of [[A, C], [C, A]]) { // l'ordre a/c n'est pas documente : on essaie les deux
    for (let i = 0; i <= 1000000; i++) {
      if (crypto.createHash("sha256").update(Buffer.concat([pre, Buffer.from(String(i))])).digest().equals(want)) {
        ch.d = Buffer.from(String(i)).toString("base64");
        wafInfo = "resolu i=" + i;
        return name + "=" + Buffer.from(JSON.stringify(ch)).toString("base64");
      }
    }
  }
  wafInfo = "non-resolu cles=" + Object.keys(ch).join("/") + " v=" + Object.keys(v).join("/");
  return null;
}

const profiles = new Map(); // pseudo -> { id, secUid, uniqueId } : ne change pas, evite de re-solliciter TikTok
// Page web TikTok (profil ou video) avec gestion du pare-feu : renvoie { d: donnees de la page, setc: cookies poses }.
async function tiktokPage(path, scope) {
  const get = (extra) => axios.get("https://www.tiktok.com" + path, {
    timeout: 15000, maxRedirects: 0, validateStatus: () => true,
    headers: { "user-agent": PAGE_UA, cookie: COOKIE + extra, "accept-language": "en-US,en;q=0.9" },
  });
  const parse = (data) => {
    const m = /<script id="__UNIVERSAL_DATA_FOR_REHYDRATION__"[^>]*>([\s\S]*?)<\/script>/.exec(data);
    return m && JSON.parse(m[1]).__DEFAULT_SCOPE__[scope];
  };
  if (Date.now() < pauseUntil) throw new Error("TikTok limite, pause " + Math.ceil((pauseUntil - Date.now()) / 1000) + "s");
  let r = await get(wafCookie), d = parse(r.data);
  if (!d && r.status === 403 && wafCookie) { wafCookie = ""; r = await get(""); d = parse(r.data); } // cookie de passage use
  if (!d) { // pare-feu TikTok ("Please wait...") : on resout l'enigme puis on reessaie une fois
    const c = solveWaf(String(r.data));
    if (c) { wafCookie = "; " + c; r = await get(wafCookie); d = parse(r.data); }
  }
  if (!d && r.status === 403) pauseUntil = Date.now() + 60000; // insister prolonge le blocage (~2-3 min mesures)
  if (!d) { // diagnostic : debut de page, longues valeurs masquees
    const body = String(r.data).replace(/[A-Za-z0-9_\-+/=%.]{24,}/g, "#").replace(/\s+/g, " ").slice(0, 300);
    throw new Error(`page illisible: http=${r.status} len=${String(r.data).length} waf=${wafInfo} body=${body}`);
  }
  return { d, setc: (r.headers["set-cookie"] || []).map((c) => c.split(";")[0]) };
}

async function profile(pseudo) {
  const key = pseudo.toLowerCase();
  if (profiles.has(key)) return profiles.get(key);
  const { d } = await tiktokPage("/@" + pseudo, "webapp.user-detail");
  if (d.statusCode === 10221 || d.statusCode === 10202 || !d.userInfo) return null; // pseudo inexistant
  const u = d.userInfo.user, p = { id: u.id, secUid: u.secUid, uniqueId: u.uniqueId };
  if (profiles.size > 5000) profiles.clear();
  profiles.set(key, p);
  return p;
}

// Deux demandes simultanees du meme pseudo (double clic, Retry) partagent le meme travail.
const inflight = new Map();
function userOnce(pseudo, max) {
  const k = pseudo.toLowerCase() + "/" + max;
  if (!inflight.has(k)) inflight.set(k, user(pseudo, max).finally(() => inflight.delete(k)));
  return inflight.get(k);
}

async function user(pseudo, max) {
  const p = await profile(pseudo); // une erreur ici -> "ERROR" (Retry), pas "pseudo introuvable"
  if (!p) return "NOTFOUND\n";
  const { id: uid, secUid, uniqueId } = p;
  // Les lignes "F" sont les REPUBLICATIONS (toujours publiques : liste vide = rien republie, d'ou "F:NONE").
  // Les favoris TikTok ne sont pas utilises : leur API renvoie toujours ceux du compte du cookie (verifie).
  const [likes, reposts] = await Promise.all([
    fetchList("L", uid, secUid), // refus TikTok -> "ERROR" (Reessayer), pas "likes prives"
    fetchList("R", uid, secUid).catch(() => []),
  ]);
  const out = ["OK", uniqueId, `L:${likes.length ? "OK" : "PRIVATE"}`, `F:${reposts.length ? "OK" : "NONE"}`];
  for (const v of likes) out.push(`L|${take(v, max)}|${v.author}`);
  for (const v of reposts) out.push(`F|${take(v, max)}|${v.author}`);
  out.push(`N|${likes.total || 0}|${reposts.total || 0}`); // totaux charges ; ignore par les anciennes versions du monde
  return out.join("\n") + "\n";
}

// Videos gardees en memoire : les joueurs d'une instance demandent la meme video au meme moment.
// Un seul telechargement chez TikTok, puis envoi depuis la memoire (Range gere ici). Plus vieilles jetees au-dela de 150 Mo.
// 64 Mo : les videos de plusieurs minutes depassent 40 Mo (mesure : 44 Mo) et etaient relayees a chaque requete.
const CACHE_MAX = 150 * 1024 * 1024, VIDEO_MAX = 64 * 1024 * 1024;
// Envoi progressif : le lecteur recoit les premiers octets des qu'ils arrivent de TikTok (avant : il attendait le
// telechargement complet, 5 a 15 s de plus sur la 1re video). Le fichier complet reste en memoire pour les autres joueurs.
const vcache = new Map(); // slot -> entree (voir getVideo)
// Videos trop grosses pour la memoire (jusqu'a 327 Mo vues la nuit du 12/12) : avant, chaque demande du lecteur refaisait
// une verification chez TikTok avant le relais (45 fois pour la meme video). Lien de lecture TikTok -> lien a relayer
// (pour une republication, celui de la page de la video : le lien de la liste est refuse par TikTok).
const tooBig = new Map();
let vbytes = 0;
// Garde-fou : les videos sorties du cache mais encore en envoi restent en memoire (2,5 Go au plantage du 15/12). Au-dela de 1,5 Go
// de videos en memoire, les nouvelles sont relayees directement (presque rien en memoire) au lieu d'etre chargees en entier.
const MEM_VIDEOS_MAX = 1536 * 1024 * 1024;
function dropVideo(slot) { const e = vcache.get(slot); if (e) { e.dropped = true; vbytes -= e.size; vcache.delete(slot); } }
// Lien a lire chez TikTok. Republication : le lien de la liste est refuse par TikTok (verifie), celui de la page marche.
async function videoLink(v) {
  if (!v.viaPage) return { link: v.play, ck: COOKIE, ua: UA };
  const { it, ck } = await pageItem(v);
  const link = (pick(it.video) || { play: it.video.playAddr }).play;
  if (!link) throw dead(v, "sans lien");
  return { link, ck, ua: PAGE_UA };
}
// Publication lue sur sa page, et les cookies qui donnent acces a ses fichiers
async function pageItem(v) {
  const { d, setc } = await tiktokPage(`/@${v.author}/video/${v.id}`, "webapp.video-detail");
  if (!d.itemInfo || !d.itemInfo.itemStruct) { if (d.statusCode === 10204) markPlayed(v.id); throw DEAD.includes(d.statusCode) ? dead(v, d.statusCode) : new Error("illisible chez TikTok (" + d.statusCode + ")"); } // 10204 : supprimee ou privee, inutile de la reproposer
  return { it: d.itemInfo.itemStruct, ck: COOKIE + (setc.length ? "; " + setc.join("; ") : "") };
}

// ---------- conversion (ffmpeg) : publications en images, et videos trop lourdes dont TikTok n'a pas de version legere ----------
// Le monde demande la video suivante ~28 s avant de l'afficher (6 s apres le debut d'une manche de 30 s + 4 s de revelation) :
// on convertit a ce moment-la, donc seulement ce qui est vraiment joue. Sans ffmpeg sur le serveur, rien de tout ca n'est propose.
const FFMPEG = process.env.FFMPEG || "ffmpeg";
const CONV_DIR = PLAYED_FILE.slice(0, PLAYED_FILE.lastIndexOf("/")) + "/conv"; // vide au demarrage
const CONV_SECS = 36;                  // ce qui peut s'afficher dans une manche ; la video tourne en boucle dans le monde
const PER_CONV = 5;                    // au plus 5 par tirage de 25
const CONV_KEEP_MS = 3600000, CONV_DISK = 1024 ** 3, DISK_FREE = 1.5 * 1024 ** 3; // gardee 1 h apres sa derniere lecture, 1 Go en tout
const CONV_QUEUE = { images: 4, lourde: 1 }; // en attente au plus, en plus de celle en cours (une file pour chaque)
const tune = { wait: 35000, live: 18000, kill: 60000, net: 2e6 }; // attente au plus : joueur seul (prechargement) / partie deja a l'ecran / ffmpeg ; net : octets/s pour le 720p
const convTune = (o) => Object.assign(tune, o); // tests
const convStats = { images: 0, lourde: 0, ratees: 0, remplacees: 0, mortes: 0 }, convWait = { images: 0, lourde: 0 };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
// Mesures glissantes, pour ne proposer que les lourdes pretes a temps : le serveur s'adapte seul a sa connexion et a son processeur.
let dlRate = 2.5e6, convSlow = 1;      // octets/s recus de TikTok ; temps reel / temps prevu
const learn = (old, x) => old * 0.9 + x * 0.1;
const WORK_RATE = 1.6;                 // secondes de 1080p converties par seconde en 540p a 60 images/s (Ryzen 3 3200G ; meme cout que l'ancien 720p a 30)
// Une originale a 30 images/s reste a 30, en 720p ; tout le reste, et le moindre doute, part a 60 (demande du 17/12). A 60 : 720p si la
// connexion et le processeur suivent, sinon 540p, meme poids et meme calcul qu'un 720p a 30. Le 720p a 60 demande 1,7 fois plus de calcul.
const HD_COST = 1.7;
const heavyDim = (v) => dlRate >= tune.net && v.work * HD_COST / WORK_RATE * convSlow <= 24 ? 720 : 540;

let ffmpegOk = false;
const convReady = new Promise((done) => {
  const p = spawn(FFMPEG, ["-hide_banner", "-encoders"], { env: { PATH: process.env.PATH }, stdio: ["ignore", "pipe", "ignore"] });
  let out = ""; p.stdout.on("data", (c) => (out += c));
  p.on("error", () => done(false));
  p.on("close", () => {
    try { fs.rmSync(CONV_DIR, { recursive: true, force: true }); fs.mkdirSync(CONV_DIR, { recursive: true }); ffmpegOk = out.includes("libx264"); } catch {}
    done(ffmpegOk);
  });
}).then((ok) => { if (require.main === module) console.log("conversion images et videos lourdes :", ok ? "active" : "inactive (ffmpeg absent)"); return ok; });

const jobs = new Map(); // id TikTok -> conversion { state: "" | "ok" | "ko", done, file, size, t0, used, ips, live }
// Une video a convertir peut-elle etre proposee maintenant ?
function convOk(v) {
  if (!ffmpegOk || !/^\d{5,25}$/.test(v.id)) return false; // l'id sert de nom de fichier
  const j = jobs.get(v.id);
  if (j && j.state) return j.state === "ok";
  if (convWait[v.conv] >= CONV_QUEUE[v.conv]) return false;
  return v.conv === "images" || (v.bytes / dlRate <= 12 && Math.max(v.bytes / dlRate, v.work / WORK_RATE) * convSlow <= 24);
}
function convert(v) {
  const old = jobs.get(v.id);
  if (old) return old;
  const j = { state: "", t0: Date.now(), used: Date.now(), ips: new Set(), live: 0, size: 0, file: `${CONV_DIR}/${v.id}.mp4` };
  if (!ffmpegOk || !/^\d{5,25}$/.test(v.id) || convWait[v.conv] >= CONV_QUEUE[v.conv]) { j.state = "ko"; j.done = Promise.resolve(); return j; } // pas retenue : elle pourra revenir
  jobs.set(v.id, j); convWait[v.conv]++;
  j.done = lanes[v.conv] = lanes[v.conv].then(() => runJob(j, v));
  return j;
}
const lanes = { images: Promise.resolve(), lourde: Promise.resolve() }; // une conversion a la fois par file
async function runJob(j, v) {
  convWait[v.conv]--;
  if (j.skip) { j.state = "ko"; jobs.delete(v.id); return; } // deja remplacee avant d'avoir commence
  const t = Date.now(), dir = `${CONV_DIR}/${v.id}`, stop = j.stop = new AbortController(), signal = stop.signal;
  const late = setTimeout(() => stop.abort(), tune.kill);
  try {
    const f = fs.statfsSync(CONV_DIR); if (f.bavail * f.bsize < DISK_FREE) throw new Error("disque presque plein");
    fs.mkdirSync(dir, { recursive: true });
    await (v.conv === "images" ? convImages : convHeavy)(v, dir, signal, j);
    j.size = fs.statSync(dir + "/out.mp4").size; fs.renameSync(dir + "/out.mp4", j.file);
    j.state = "ok"; j.used = Date.now(); convStats[v.conv]++;
    console.log(`conversion ${v.conv}${j.fmt ? " " + j.fmt : ""} : ${((Date.now() - t) / 1000).toFixed(1)} s, ${(j.size / 1e6).toFixed(1)} Mo`);
  } catch (e) {
    j.state = "ko"; convStats.ratees++;
    console.error(`conversion ${v.conv} ratee apres ${((Date.now() - t) / 1000).toFixed(1)} s :`, String(e.message).replace(/https?:\S+/g, "#").slice(0, 160));
  }
  clearTimeout(late);
  if (v.conv === "lourde" && (j.state === "ok" || signal.aborted)) convSlow = learn(convSlow, Math.min(5, (Date.now() - t) / 1000 / Math.max(1, v.bytes / dlRate, v.work * (j.hd60 ? HD_COST : 1) / WORK_RATE)));
  stop.abort(); // telechargement coupe en route : ffmpeg ne doit pas rester a attendre la suite
  fs.rm(dir, { recursive: true, force: true, maxRetries: 3 }, () => {});
}
// Menage toutes les 5 min : fichiers plus lus depuis 1 h, echecs de plus d'1 h (nouvel essai permis), et 1 Go au plus.
function convClean(now = Date.now()) {
  let total = 0;
  for (const [id, j] of [...jobs].sort((a, b) => b[1].used - a[1].used)) {
    if (!j.state) continue;
    if (now - j.used < CONV_KEEP_MS && (total += j.size) <= CONV_DISK) continue;
    jobs.delete(id); if (j.state === "ok") fs.unlink(j.file, () => {});
  }
  convSlow = 1 + (convSlow - 1) * 0.9; // sinon, trop lente une fois = plus jamais proposee donc plus jamais mesuree
}
if (require.main === module) setInterval(convClean, 5 * 60000).unref();

// ffmpeg en priorite basse (les joueurs passent avant). Son environnement ne contient pas le cookie ni la cle de synchro,
// et il ne lit que des fichiers locaux. stdin : flux a convertir au fil du telechargement.
function ffmpeg(args, signal, stdin) {
  const [cmd, ...a] = [...(process.platform === "win32" ? [] : ["nice", "-n", "19"]), FFMPEG, "-y", "-hide_banner", "-loglevel", "error", ...args];
  const p = spawn(cmd, a, { signal, killSignal: "SIGKILL", env: { PATH: process.env.PATH }, stdio: [stdin ? "pipe" : "ignore", "ignore", "pipe"] });
  let err = ""; p.stderr.on("data", (c) => (err = (err + c).slice(-300)));
  if (stdin) p.stdin.on("error", () => {}); // ffmpeg a fini avant la fin du flux
  p.done = new Promise((ok, ko) => { p.on("error", ko); p.on("close", (c) => (c === 0 ? ok() : ko(new Error("ffmpeg " + c + " " + err.trim())))); });
  p.done.catch(() => {}); // l'echec est lu plus tard par "await p.done"
  return p;
}
// Reglage mesure le 16/12 : "superfast" demande 2 fois moins de calcul que "veryfast" pour une image equivalente.
const X264 = ["-c:v", "libx264", "-preset", "superfast", "-crf", "24", "-maxrate", "3M", "-bufsize", "6M", "-threads", "2", "-movflags", "+faststart"];
const WL = ["-protocol_whitelist", "file,pipe"];

// L'originale est-elle a 30 images/s ? Lu dans l'index du fichier (moov). Index illisible ou incomplet, cadence qui varie : non.
function is30(b) {
  try {
    const moov = mp4Box(b.subarray(b.indexOf("moov") - 4), "moov");
    for (let tr = mp4Box(moov, "trak"); tr; tr = mp4Box(moov, "trak", tr.next)) {
      const mdia = mp4Box(tr, "mdia"), mdhd = mp4Box(mdia, "mdhd");
      if (mp4Box(mdia, "hdlr").toString("latin1", 8, 12) !== "vide") continue;
      const scale = mdhd.readUInt32BE(mdhd[0] ? 20 : 12), stts = mp4Box(mp4Box(mp4Box(mdia, "minf"), "stbl"), "stts");
      let n = 0, time = 0, fast = 0; // fast : images affichees moins de 1/45 s
      for (let i = 0; i < stts.readUInt32BE(4); i++) { const c = stts.readUInt32BE(8 + i * 8), d = stts.readUInt32BE(12 + i * 8); n += c; time += c * d; if (d * 45 < scale) fast += c; }
      const fps = n * scale / time;
      return fps > 29 && fps < 31 && fast < n / 50;
    }
  } catch {}
  return false;
}

// Video lourde -> 30 ou 60 images/s (is30), 720p (~3 Mb/s a 30, ~4,5 a 60) ou 540p (~3 Mb/s) selon heavyDim, son d'origine. Convertie pendant le telechargement quand c'est possible.
async function convHeavy(v, dir, signal, j) {
  const { link, ck, ua } = await videoLink(v);
  const r = await axios.get(link, { responseType: "stream", signal, validateStatus: () => true, headers: { "user-agent": ua, cookie: ck, referer: "https://www.tiktok.com/" } });
  if (r.status !== 200 || !/video|octet/.test(r.headers["content-type"] || "")) { r.data.destroy(); throw new Error("pas servable (" + r.status + ")"); }
  const run = (input, info) => {
    // HDR (PQ ou HLG) : sans cette etape, l'image sort grise
    const i = info.indexOf("colrnclx"), hdr = i >= 0 && i + 12 <= info.length && [16, 18].includes(info.readUInt16BE(i + 10));
    const fps = is30(info) ? 30 : 60, dim = fps === 30 ? 720 : hdr ? 540 : heavyDim(v); // HDR a 60 : la conversion des couleurs prend 2 fois plus longtemps en 720p a 60 (15 s au lieu de 8)
    j.hd60 = dim === 720 && fps === 60; j.fmt = dim + "p" + fps;
    const vf = `scale='if(gt(iw,ih),-2,min(${dim},iw))':'if(gt(iw,ih),min(${dim},ih),-2)':flags=fast_bilinear`
      + (hdr ? ",zscale=t=linear:npl=100,format=gbrpf32le,zscale=p=bt709,tonemap=hable:desat=0,zscale=t=bt709:m=bt709:r=tv" : "") + ",format=yuv420p,fps=" + fps; // fps en dernier : une originale a 25 n'est redimensionnee qu'une fois par image
    return ffmpeg([...WL, "-f", "mov", "-i", input, "-map", "0:v:0", "-map", "0:a:0?", "-t", String(CONV_SECS), "-vf", vf, ...X264, ...(j.hd60 ? ["-maxrate", "4500k", "-bufsize", "9M"] : []), "-c:a", "copy", dir + "/out.mp4"], signal, input === "pipe:0");
  };
  const write = (w, c) => new Promise((ok) => { // false : ffmpeg a tout ce qu'il lui faut (36 s), inutile de continuer a telecharger
    if (w.destroyed || w.closed) return ok(false);
    if (w.write(c)) return ok(true);
    const end = (x) => () => { w.off("drain", d); w.off("close", f); ok(x); }, d = end(true), f = end(false);
    w.on("drain", d); w.on("close", f);
  });
  let head = [], n = 0, out = null, ff = null;
  for await (const c of r.data) {
    n += c.length;
    if (!out) {
      head.push(c); if (n < 65536) continue;
      const h = Buffer.concat(head);
      // L'index (moov) est parfois apres les images (mdat) : il faut alors le fichier complet avant de commencer
      const m = h.indexOf("moov"), d = h.indexOf("mdat");
      if (m >= 4 && (d < 0 || m < d) && n < 4e6 && n < m - 4 + h.readUInt32BE(m - 4)) continue; // index entier, pour is30
      if (m >= 0 && (d < 0 || m < d)) { ff = run("pipe:0", h); out = ff.stdin; } else { out = fs.createWriteStream(dir + "/src"); out.on("error", () => {}); } // disque plein : fichier incomplet, ffmpeg echoue
      if (!(await write(out, h))) break;
    } else if (!(await write(out, c))) break;
  }
  if (!out) throw new Error("fichier trop court");
  out.end();
  if (!ff) {
    if (!out.closed) await new Promise((ok, ko) => { out.on("close", ok); out.on("error", ko); });
    const fd = await fs.promises.open(dir + "/src"), tail = Buffer.alloc(Math.min(n, 1 << 20));
    await fd.read(tail, 0, tail.length, n - tail.length); await fd.close();
    ff = run(dir + "/src", tail);
  }
  await ff.done;
}

// Publication en images -> video : 1 image reste affichee, plusieurs defilent (3 s chacune), avec le son d'origine en boucle.
// Les images sont mises cote a cote en une seule bande fixe et on deplace le cadre dessus : presque rien a calculer.
async function convImages(v, dir, signal) {
  const { it, ck } = await pageItem(v);
  const src = ((it.imagePost && it.imagePost.images) || []).slice(0, CONV_SECS / 3);
  if (!src.length) throw new Error("aucune image");
  const get = async (url, cookie) => {
    const r = await axios.get(url, { responseType: "arraybuffer", timeout: 20000, signal, maxContentLength: 20e6, headers: { "user-agent": PAGE_UA, referer: "https://www.tiktok.com/", ...(cookie ? { cookie } : {}) } });
    return Buffer.from(r.data);
  };
  const sound = it.music && it.music.playUrl ? get(it.music.playUrl, ck).catch(() => null) : null; // son retire : diaporama muet
  const args = [];
  await Promise.all(src.map(async (im, i) => {
    const b = await get(im.imageURL.urlList[0]);
    // type lu dans le fichier et impose a ffmpeg : un faux "fichier image" ne peut pas lui faire lire autre chose
    const f = b[0] === 0xff && b[1] === 0xd8 ? "jpeg_pipe" : b[0] === 0x89 && b[1] === 0x50 ? "png_pipe" : b.toString("latin1", 8, 12) === "WEBP" ? "webp_pipe" : "";
    if (!f) throw new Error("format d'image inconnu");
    fs.writeFileSync(`${dir}/${i}`, b); args[i] = [...WL, "-f", f, "-i", `${dir}/${i}`];
  }));
  const n = args.length, snd = await sound;
  if (n > 1) args.push(args[0]); // la 1re revient au bout de la bande : le defilement boucle sans a-coup
  // cadre a la forme de l'image la plus haute (entre 9:16 et 16:9) : le monde agrandit les images larges
  const ratio = Math.max(9 / 16, Math.min(16 / 9, ...src.map((im) => im.imageWidth / im.imageHeight || 9 / 16)));
  const even = (x) => 2 * Math.round(x / 2), W = even(ratio >= 1 ? 720 * ratio : 720), H = even(ratio >= 1 ? 720 : 720 / ratio);
  const fit = args.map((_, i) => `[${i}:v]scale=${W}:${H}:force_original_aspect_ratio=decrease:flags=fast_bilinear:out_range=tv,pad=${W}:${H}:(ow-iw)/2:(oh-ih)/2,setsar=1,format=yuv420p[p${i}]`).join(";");
  const move = n > 1 ? args.map((_, i) => `[p${i}]`).join("") + `hstack=inputs=${n + 1},loop=-1:1,setpts=N/30/TB,crop=${W}:${H}:'${W}*(mod(floor(t/3),${n})+clip((mod(t,3)-2.65)/0.35,0,1))':0[v]` : "[p0]loop=-1:1,setpts=N/30/TB[v]";
  let a = ["-f", "lavfi", "-i", "anullsrc=r=44100:cl=stereo"];
  if (snd && snd.length) { fs.writeFileSync(dir + "/son", snd); a = ["-stream_loop", "-1", ...WL, "-f", snd.toString("latin1", 4, 8) === "ftyp" ? "mov" : "mp3", "-i", dir + "/son"]; }
  const out = (audio) => ffmpeg([...args.flat(), ...audio, "-filter_complex", fit + ";" + move, "-map", "[v]", "-map", args.length + ":a:0", "-r", "30", "-t", String(CONV_SECS), ...X264, "-c:a", "aac", "-b:a", "128k", dir + "/out.mp4"], signal).done;
  await out(a);
}

// Video a convertir demandee par un joueur : on attend qu'elle soit prete. Si elle echoue ou tarde, une autre video du meme
// joueur (alt) prend ce numero pour tout le monde : la manche reste juste, et le monde n'affiche pas l'auteur.
// Une seule adresse = l'hote qui precharge : on a le temps. Deux adresses = les autres prechargent aussi (monde du 16/12 au soir :
// 14 a 20 s apres le debut de la manche d'avant) : il reste ~18 s avant l'affichage.
async function settle(slot, v, ip, res) {
  const j = convert(v);
  j.ips.add(ip); if (j.ips.size > 1 && !j.live) j.live = Date.now();
  while (!j.state && !res.destroyed) {
    const left = v.alt ? Math.min(j.t0 + tune.wait, j.live ? j.live + tune.live : Infinity) - Date.now() : 1000;
    if (left <= 0) break;
    await Promise.race([j.done, sleep(Math.min(left, 500))]);
  }
  const now = slots[slot];
  if (now && now.id !== v.id) return now; // deja remplacee pour un autre joueur : meme si la conversion finit a l'instant, tous voient la meme (#3)
  if (j.state === "ok") j.used = Date.now();
  if (j.state === "ok" || res.destroyed || !v.alt) return v;
  if (slots[slot] && slots[slot].id === v.id) { // le 1er qui renonce remplace, les autres suivent
    slots[slot] = v.alt; slotOf.delete(v.id); convStats.remplacees++; j.skip = true;
    if (v.conv === "lourde" && j.stop) j.stop.abort(); // trop lente : elle libere la file et la connexion (les images, courtes, se terminent et resserviront)
    if (!held(v.alt)) slotOf.set(v.alt.id, slot);
  }
  return slots[slot];
}
function getVideo(slot, v) {
  const e = vcache.get(slot);
  if (e && e.play === v.play && !e.failed) { vcache.delete(slot); vcache.set(slot, e); return e; } // plus recent en dernier
  dropVideo(slot); // slot reattribue a une autre video, ou echec precedent
  // buf : memoire de la taille annoncee ; got : octets deja recus ; wake() reveille les envois en attente
  const entry = { play: v.play, size: 0, buf: null, got: 0, done: false, failed: false, waiters: [] };
  entry.wake = () => { const w = entry.waiters; entry.waiters = []; w.forEach((f) => f()); };
  entry.more = () => new Promise((r) => entry.waiters.push(r));
  // Sortie du cache pendant son chargement : elle n'y compte plus. Avant, elle restait comptee pour toujours ; la nuit du
  // 14/12 le compteur est monte a 2,8 Go pour 5 videos, le cache se vidait a chaque demande, tout etait retelecharge -> plantage.
  const account = () => {
    if (vcache.get(slot) === entry) vbytes += entry.size;
    for (const [k, o] of vcache) { if (vbytes <= CACHE_MAX) break; if (k !== slot && o.size) dropVideo(k); } // size 0 = en chargement : rien a liberer
  };
  entry.ready = (async () => { // resolu quand la taille est connue (ou echec)
    if (v.conv) { // deja complete sur le disque
      const j = convert(v); await j.done;
      if (j.state !== "ok") throw new Error("conversion ratee");
      j.used = Date.now(); entry.buf = await fs.promises.readFile(j.file);
      entry.size = entry.got = entry.buf.length; entry.done = true; account();
      return true;
    }
    const { link, ck, ua } = await videoLink(v);
    const r = await axios.get(link, {
      responseType: "stream", timeout: 30000, validateStatus: () => true,
      headers: { "user-agent": ua, cookie: ck, referer: "https://www.tiktok.com/" },
    });
    const total = +r.headers["content-length"] || 0;
    if (r.status === 200 && total > VIDEO_MAX && /video|octet/.test(r.headers["content-type"] || "")) { // trop grosse : les prochaines demandes partent directement en relais, avec ce lien
      if (tooBig.size >= 500) tooBig.clear(); // shortcut: oubli en bloc, au pire une verification de plus chez TikTok par video
      tooBig.set(v.play, { link, ck, ua });
      r.data.destroy(); if (vcache.get(slot) === entry) dropVideo(slot);
      return false; // relayee : ce n'est pas un echec
    }
    if (r.status !== 200 || !/video|octet/.test(r.headers["content-type"] || "") || !total) {
      r.data.destroy(); throw new Error(`pas servable (${r.status}, ${total} o)`);
    }
    entry.buf = Buffer.allocUnsafe(total); entry.size = total; account();
    const t0 = Date.now();
    // TikTok qui se tait en plein envoi : sans ce delai, la video et les joueurs qui l'attendent restaient en memoire pour toujours
    let idle; const arm = () => { clearTimeout(idle); idle = setTimeout(() => r.data.destroy(new Error("TikTok muet 30 s")), 30000); };
    arm();
    r.data.on("data", (c) => { arm(); const n = Math.min(c.length, total - entry.got); c.copy(entry.buf, entry.got, 0, n); entry.got += n; entry.wake(); });
    r.data.on("end", () => { clearTimeout(idle); entry.done = entry.got === total; if (entry.done && total > 2e6) dlRate = learn(dlRate, total / Math.max(1, Date.now() - t0) * 1000); if (!entry.done) fail("coupee a " + entry.got); entry.wake(); });
    r.data.on("error", (err) => { clearTimeout(idle); fail(err.message); });
    return true;
  })().catch((err) => { fail(err.message); return false; });
  function fail(msg) {
    if (entry.failed) return;
    if (failedAt.size >= 5000) failedAt.clear();
    failedAt.set(v.id, Date.now());
    console.error("video", slot, String(msg).slice(0, 120));
    entry.failed = true; if (vcache.get(slot) === entry) dropVideo(slot); // le prochain essai retelechargera
    entry.wake();
  }
  vcache.set(slot, entry);
  return entry;
}

// Une manche montre 34 s de video et le lecteur telechargeait le fichier entier : 41 % du volume pour rien (150 videos mesurees).
// On s'arrete d'envoyer apres SHOWN_SECS de video ; la suite ne part que si la connexion est encore ouverte HOLD_MS plus tard.
const SHOWN_SECS = 42, HOLD_MS = 60000;
function mp4Box(b, type, from = 0) { // contenu de la 1re boite MP4 de ce type ; next : position de la suivante
  for (let p = from; p + 8 <= b.length;) {
    const n = b.readUInt32BE(p); if (n < 8) return null;
    if (b.toString("latin1", p + 4, p + 8) === type) return p + n > b.length ? null : Object.assign(b.subarray(p + 8, p + n), { next: p + n });
    p += n;
  }
  return null;
}
// Position dans le fichier du 1er bloc qui commence apres SHOWN_SECS, son et image compris ; Infinity : tout envoyer (courte, ou format inattendu)
function cutAt(moov) {
  let cut = 0;
  for (let tr = mp4Box(moov, "trak"); tr; tr = mp4Box(moov, "trak", tr.next)) {
    const mdia = mp4Box(tr, "mdia"), mdhd = mp4Box(mdia, "mdhd"), stbl = mp4Box(mp4Box(mdia, "minf"), "stbl");
    const stts = mp4Box(stbl, "stts"), stsc = mp4Box(stbl, "stsc"), stco = mp4Box(stbl, "stco"), co = stco || mp4Box(stbl, "co64");
    let left = SHOWN_SECS * mdhd.readUInt32BE(mdhd[0] ? 20 : 12), n = 0, found = false;
    for (let i = 0; i < stts.readUInt32BE(4) && !found; i++) {
      const c = stts.readUInt32BE(8 + i * 8), d = stts.readUInt32BE(12 + i * 8);
      if (c * d > left) { n += Math.floor(left / d); found = true; } else { n += c; left -= c * d; }
    }
    if (!found) return Infinity; // piste plus courte
    const chunks = co.readUInt32BE(4), runs = stsc.readUInt32BE(4);
    let k = 0, run = 0;
    for (let s = 0; k < chunks && s <= n; k++) { // k : 1er bloc qui commence apres l'echantillon n
      while (run + 1 < runs && stsc.readUInt32BE(8 + (run + 1) * 12) <= k + 1) run++;
      s += stsc.readUInt32BE(12 + run * 12);
    }
    if (k >= chunks) return Infinity;
    cut = Math.max(cut, stco ? co.readUInt32BE(8 + k * 4) : Number(co.readBigUInt64BE(8 + k * 8)));
  }
  return cut || Infinity;
}
function holdAt(entry) {
  if (entry.hold) return entry.hold;
  const b = entry.buf.subarray(0, entry.got);
  try {
    const moov = mp4Box(b, "moov");
    if (moov) return (entry.hold = cutAt(moov));
  } catch { return (entry.hold = Infinity); }
  if (entry.done || b.indexOf("mdat", 0, "latin1") >= 0) entry.hold = Infinity; // index a la fin du fichier : tout envoyer
  return Infinity;
}
const until = (res, ev, ms) => new Promise((ok) => { // attend cet evenement, le depart du joueur, ou ms
  const f = () => { clearTimeout(t); res.off(ev, f); res.off("close", f); ok(); }, t = ms && setTimeout(f, ms);
  res.on(ev, f); if (ev !== "close") res.on("close", f);
});
// envoie buf[start..end] au fur et a mesure de l'arrivee ; false si le telechargement a echoue en route
const streaming = new Set(); // envois en cours (diagnostic : une video retenue par un envoi bloque reste en memoire)
async function sendRange(entry, res, start, end) {
  let pos = start, closed = false;
  const t0 = Date.now();
  streaming.add(res); res.wlEntry = entry;
  res.on("close", () => { closed = true; streaming.delete(res); entry.wake(); });
  while (pos <= end && !closed) {
    const hold = holdAt(entry), wait = t0 + HOLD_MS - Date.now();
    if (pos === hold && wait > 0) { await until(res, "close", wait); continue; }
    const upto = Math.min(entry.got, end + 1, pos < hold && wait > 0 ? hold : Infinity);
    if (upto > pos) { const ok = res.write(entry.buf.subarray(pos, upto)); pos = upto; if (!ok) await new Promise((r) => { const f = () => { res.off("drain", f); res.off("close", f); r(); }; res.on("drain", f); res.on("close", f); }); continue; }
    if (entry.failed) { streaming.delete(res); return false; }
    await entry.more();
  }
  streaming.delete(res);
  res.end();
  return true;
}

// video de rechauffe (1 s, noire, silencieuse, 2,7 Ko) : le monde la lit dans le lobby pour que le lecteur VRChat
// et son resolveur de liens soient deja prets a la 1re partie (sinon les 2 premieres videos trainaient)
const WARM = Buffer.from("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", "base64");
function sendWarm(req, res) {
  const m = /^bytes=(\d*)-(\d*)$/.exec(req.headers.range || ""), n = WARM.length;
  const h = { "content-type": "video/mp4", "accept-ranges": "bytes", "cache-control": "no-store" };
  if (!m || (!m[1] && !m[2])) { h["content-length"] = n; res.writeHead(200, h); return res.end(WARM); }
  const start = m[1] ? +m[1] : Math.max(0, n - +m[2]), end = m[1] && m[2] ? Math.min(+m[2], n - 1) : n - 1;
  if (start >= n || start > end) { res.writeHead(416, { "content-range": `bytes */${n}` }); return res.end(); }
  h["content-range"] = `bytes ${start}-${end}/${n}`; h["content-length"] = end - start + 1; res.writeHead(206, h);
  res.end(WARM.subarray(start, end + 1));
}

let relays = 0; // relais directs en cours (videos trop grosses pour la memoire)
async function video(slot, req, res) {
  // joueur qui ne lit plus rien pendant 90 s (connexion decrochee sans fermeture) : on coupe, la video est liberee
  res.setTimeout(90000, () => res.destroy());
  let v = slots[slot];
  if (!v) { res.writeHead(404); return res.end(); }
  touch(slot); // numero en cours d'utilisation : recycle en dernier
  if (isDead(v) && !(v = replaceDead(slot, v))) { res.writeHead(404); return res.end(); } // rien a mettre a la place, et TikTok n'est plus redemande
  if (v.conv) v = await settle(slot, v, clientIp(req), res);
  const cached = vcache.get(slot);
  const full = !v.conv && !(cached && cached.play === v.play) && process.memoryUsage().arrayBuffers > MEM_VIDEOS_MAX;
  const entry = tooBig.has(v.play) || full ? null : getVideo(slot, v);
  const ready = entry && (await entry.ready);
  // Joueur parti pendant l'attente de TikTok : son depart est deja passe, l'envoi l'attendrait pour toujours en gardant la video
  // en memoire (108 envois fantomes pour 8 connexions le matin du 15/12).
  if (res.destroyed) return;
  if (!ready && isDead(v)) return video(slot, req, res); // on vient de l'apprendre : meme demande, avec sa remplacante
  if (ready) {
    const size = entry.size;
    const h = { "content-type": "video/mp4", "accept-ranges": "bytes" };
    const m = /^bytes=(\d*)-(\d*)$/.exec(req.headers.range || "");
    let start = 0, end = size - 1;
    if (m && (m[1] || m[2])) {
      start = m[1] ? +m[1] : Math.max(0, size - +m[2]); // "bytes=-N" = N derniers octets
      end = m[1] && m[2] ? Math.min(+m[2], size - 1) : size - 1;
      if (start >= size || start > end) { res.writeHead(416, { "content-range": `bytes */${size}` }); return res.end(); }
      h["content-range"] = `bytes ${start}-${end}/${size}`;
      h["content-length"] = end - start + 1; res.writeHead(206, h);
    } else { h["content-length"] = size; res.writeHead(200, h); }
    if (req.method === "HEAD") return res.end(); // sans ca, l'arret a 42 s faisait attendre la reponse 60 s
    if (await sendRange(entry, res, start, end)) markPlayed(v.id); // notee vue seulement si elle est bien partie (avant : des la demande, meme en cas d'echec)
    else res.destroy(); // coupure TikTok en route : le lecteur reessaiera
    return;
  }
  if (v.conv) { res.writeHead(404); return res.end(); } // ratee et sans remplacante
  // trop grosse ou echec du cache : relais direct comme avant
  const src = tooBig.get(v.play) || (full ? await videoLink(v) : { link: v.play, ck: COOKIE, ua: UA });
  // delai sur la reponse seulement : le timeout d'axios est une inactivite de la connexion, et quand le lecteur lit
  // lentement (pause du relais) il coupait la video en plein milieu
  const ac = new AbortController(), wait = setTimeout(() => ac.abort(), 20000);
  const up = await axios.get(src.link, {
    responseType: "stream", signal: ac.signal, validateStatus: () => true,
    headers: { "user-agent": src.ua, cookie: src.ck, referer: "https://www.tiktok.com/", ...(req.headers.range ? { range: req.headers.range } : {}) },
  });
  clearTimeout(wait);
  if (res.destroyed) return up.data.destroy(); // parti pendant l'attente
  if (up.status === 404 || up.status === 410) markPlayed(v.id); // retiree de TikTok : sinon elle serait retiree au sort sans arret
  if (up.status >= 400 || /text|json/.test(up.headers["content-type"] || "")) { // page d'erreur : jamais envoyee comme une video (#4)
    up.data.destroy();
    res.writeHead(up.status >= 400 ? up.status : 502, up.status === 416 && up.headers["content-range"] ? { "content-range": up.headers["content-range"] } : {});
    return res.end();
  }
  const h = { "content-type": "video/mp4", "accept-ranges": "bytes" };
  for (const k of ["content-length", "content-range"]) if (up.headers[k]) h[k] = up.headers[k];
  res.writeHead(up.status, h);
  if (req.method === "HEAD") { up.data.destroy(); return res.end(); }
  markPlayed(v.id);
  relays++;
  let done = false; const stop = () => { if (done) return; done = true; relays--; up.data.destroy(); };
  res.on("close", stop); up.data.on("end", stop); up.data.on("error", stop); // joueur parti : on arrete aussi le telechargement TikTok
  // meme arret apres la partie visible (une video de 54 min partait en entier vers chaque joueur)
  const t0 = Date.now(); let pos = +(/^bytes=(\d+)/.exec(req.headers.range || "") || [0, 0])[1], head = pos ? null : { buf: Buffer.alloc(0), got: 0 };
  try {
    for await (const c of up.data) {
      const from = pos; pos += c.length;
      if (head) { head.buf = Buffer.concat([head.buf, c]); head.got = head.buf.length; holdAt(head); if (head.hold || head.got > 16e6) { src.hold = head.hold; head = null; } }
      if (!res.write(c)) await until(res, "drain");
      const wait = t0 + HOLD_MS - Date.now();
      if (from < src.hold && pos >= src.hold && wait > 0) await until(res, "close", wait);
    }
    res.end();
  } catch { res.destroy(); } // coupure TikTok ou joueur parti
}

// pseudo demande, meme si le joueur a abime le lien dans VRChat : /u/x, /x, /u//x, /u/@x, /u/x/ -> "x" ; sinon null
function pseudoOf(path) {
  const segs = path.split("/").map((s) => s.trim()).filter(Boolean);
  const viaU = segs[0] === "u"; if (viaU) segs.shift();
  if (segs.length !== 1) return null;
  if (!viaU && /\.(ico|txt|php|html?|xml|json|js|css|png|jpe?g|gif|svg|env|map)$/i.test(segs[0])) return null; // robots / sondes, pas des pseudos
  const p = segs[0].replace(/^@+/, "");
  return /^[\w.]{2,24}$/.test(p) ? p : null;
}

// Limite anti-abus : demandes par adresse et par minute (un joueur reste tres en dessous),
// plus un plafond global de nouveaux pseudos lus chez TikTok, qui protege le compte robot meme contre beaucoup d'adresses.
// Derriere Tailscale Funnel ou Render, la vraie adresse est la derniere de x-forwarded-for (le relais remplace celle envoyee par le client).
// Le port 8787 ne doit donc pas etre joignable directement (pare-feu), sinon l'en-tete serait falsifiable.
const LIMITS = { u: 10, v: 600, autre: 120 };
let hits = new Map(), hitsMin = 0;
function clientIp(req) {
  const ip = String(req.headers["x-forwarded-for"] || req.socket.remoteAddress).split(",").pop().trim();
  return ip.includes(":") ? ip.split(":").slice(0, 4).join(":") : ip; // IPv6 : un abonne a tout un /64, on compte le /64
}
function tooMany(req, kind) {
  const m = Math.floor(Date.now() / 60000);
  if (m !== hitsMin) { hits = new Map(); hitsMin = m; }
  const ip = clientIp(req);
  const n = (hits.get(kind + ip) || 0) + 1;
  hits.set(kind + ip, n);
  return n > LIMITS[kind];
}
const NEW_MAX = 60, NEW_WIN = 10 * 60000;
let newAt = [];
function newPseudoOk() {
  const now = Date.now();
  newAt = newAt.filter((t) => now - t < NEW_WIN);
  if (newAt.length >= NEW_MAX) return false;
  newAt.push(now);
  return true;
}

// Pseudo tape seul (sans le lien) : VRChat interdit au monde de fabriquer un lien, il envoie donc le pseudo
// 2 caracteres a la fois avec des liens pre-faits /k/<n> (un chargement / 5 s : ~30 s pour 10 caracteres).
// n < 1444 : paire de caracteres ; 1444..1481 : dernier caractere seul ; K_START : on recommence ; K_END : pseudo complet -> profil.
// Les morceaux sont regroupes par adresse : deux joueurs sur la meme connexion qui valident en meme temps se melangeraient
// (shortcut: rare, le joueur voit "introuvable" et recommence ; ajouter un jeton si ca devient genant).
const KEYS = "abcdefghijklmnopqrstuvwxyz0123456789._", K2 = KEYS.length * KEYS.length;
const K_START = K2 + KEYS.length, K_END = K_START + 1, TYPING_MS = 6 * 3600000;
const typing = new Map(); // adresse -> { buf : pseudo en cours, last : dernier pseudo complet (rechargements), t }
function keyPiece(ip, n) { // renvoie le pseudo a charger (fin), "" pour un morceau, null si rien a charger
  const now = Date.now();
  if (typing.size > 5000) for (const [k, e] of typing) if (now - e.t > TYPING_MS) typing.delete(k);
  let e = typing.get(ip);
  if (!e || now - e.t > TYPING_MS) { e = { buf: "", last: "", t: now }; typing.set(ip, e); }
  e.t = now;
  if (n === K_START) { e.buf = ""; return ""; }
  if (n === K_END) { const p = e.buf || e.last; e.buf = ""; e.last = p; return p || null; } // fin seule = rechargement du dernier pseudo
  if (e.buf.length < 30) e.buf += n < K2 ? KEYS[Math.floor(n / KEYS.length)] + KEYS[n % KEYS.length] : KEYS[n - K2];
  return "";
}

// Annonce de l'admin, tapée dans le panneau du monde : /a/<code> [chrono] <texte>, ou /a/<code> stop.
// Chrono : 10 (minutes), 90s, 2h, 1h30. Tous les joueurs la reçoivent dans la réponse au ping (ligne "ANN:<secondes restantes>|<texte>").
// Le dépôt est public : seule l'empreinte du code est ici, et le code n'est jamais écrit dans les journaux.
const ANN_HASH = Buffer.from("ba443e439819b4916c05e51bae81d60bf9260c08f6ce0d89dee94e5315a489fa", "hex");
const ANN_FILE = PLAYED_FILE.slice(0, PLAYED_FILE.lastIndexOf("/")) + "/annonce.json"; // survit aux redémarrages
const ANN_TAIL_MS = 5 * 60000, ANN_MAX_MS = 48 * 3600000; // le chrono reste à 0 pendant 5 min, puis l'annonce disparaît
let ann = null; // { text, end } ; end = 0 : pas de chrono, l'annonce reste jusqu'au "stop"
try { ann = JSON.parse(fs.readFileSync(ANN_FILE, "utf8")); } catch {}
function annLine(now = Date.now()) {
  if (!ann || (ann.end && now > ann.end + ANN_TAIL_MS)) return "";
  return "ANN:" + (ann.end ? Math.ceil((ann.end - now) / 1000) : "") + "|" + ann.text;
}
function chronoMs(w) {
  const m = /^(?:(\d+)h)?(?:(\d+)(?:min|m|(?=$)))?(?:(\d+)s)?$/i.exec(w); // nombre seul = minutes
  return m ? Math.min(ANN_MAX_MS, ((+m[1] || 0) * 3600 + (+m[2] || 0) * 60 + (+m[3] || 0)) * 1000) : -1;
}
function announce(raw, now = Date.now()) {
  const words = raw.trim().split(/\s+/), code = words.shift() || "";
  if (!crypto.timingSafeEqual(crypto.createHash("sha256").update(code).digest(), ANN_HASH)) return "ANNERR\nCode refusé\n";
  if (words.length === 1 && words[0].toLowerCase() === "stop") ann = null;
  else {
    const ms = words.length ? chronoMs(words[0]) : -1;
    if (ms >= 0) words.shift();
    const text = words.join(" ").replace(/[<\r\n]/g, (c) => (c === "<" ? "‹" : " ")).slice(0, 140); // "<" casserait l'affichage du monde
    if (!text && ms <= 0) return "ANNERR\nMessage vide\n";
    ann = { text, end: ms > 0 ? now + ms : 0 };
  }
  try { fs.writeFileSync(ANN_FILE, JSON.stringify(ann), { mode: 0o600 }); } catch (e) { console.error("annonce non sauvegardée :", e.code); }
  return "ANNOK\n" + annLine(now) + "\n";
}

const server = http.createServer(async (req, res) => {
  let path; try { path = decodeURIComponent(req.url.split("?")[0]); } catch { path = req.url.split("?")[0]; }
  const [, kind, arg] = path.split("/");
  console.log(new Date().toISOString(), req.method, kind, kind === "a" ? "(annonce)" : arg); // jamais le code
  countReq(req, kind);
  if (kind === "a") {
    if (tooMany(req, "autre")) { res.writeHead(429, { "retry-after": "30" }); return res.end(); }
    let raw; try { raw = decodeURIComponent(req.url.slice(3)); } catch { raw = ""; } // "?" fait partie du texte
    res.writeHead(200, { "content-type": "text/plain; charset=utf-8" });
    return res.end(raw ? announce(raw) : "ANNERR\nAdresse abîmée\n");
  }
  try {
    const asked = kind === "v" || kind === "state" || kind === "warm" || kind === "ping" || kind === "k" || !kind ? null : pseudoOf(path); // /ping = racine (anciennes versions du monde)
    const keyN = kind === "k" && /^\d+$/.test(arg) && +arg <= K_END ? +arg : -1;
    const lim = kind === "u" || asked || keyN === K_END ? "u" : kind === "v" ? "v" : "autre";
    if (tooMany(req, lim)) {
      console.log("limite atteinte :", lim);
      if (lim === "u") { res.writeHead(200, { "content-type": "text/plain; charset=utf-8" }); return res.end("ERROR\nTrop de demandes : reessaie dans une minute\n"); }
      res.writeHead(429, { "retry-after": "30" }); return res.end();
    }
    let typed = null;
    if (keyN >= 0) {
      typed = keyPiece(clientIp(req), keyN);
      if (keyN !== K_END) { res.writeHead(200, { "content-type": "text/plain" }); return res.end("PIECE\n"); }
      if (!typed) { res.writeHead(200, { "content-type": "text/plain; charset=utf-8" }); return res.end("ERROR\nPseudo perdu : reessaie\n"); }
    }
    if (kind === "u" || asked || typed) {
      const pseudo = asked || typed || "";
      if (!/^[\w.]{2,24}$/.test(pseudo)) { res.writeHead(200); return res.end("NOTFOUND\n"); }
      const k = pseudo.toLowerCase(), max = isNewWorld(req.url) ? SLOTS : OLD_SLOTS;
      if (!profiles.has(k) && !inflight.has(k + "/" + max) && !newPseudoOk()) { res.writeHead(200, { "content-type": "text/plain; charset=utf-8" }); return res.end("ERROR\nServeur tres demande : reessaie dans quelques minutes\n"); }
      res.writeHead(200, { "content-type": "text/plain; charset=utf-8" });
      return res.end(await userOnce(pseudo, max));
    }
    if (kind === "v" && /^\d+$/.test(arg) && +arg < SLOTS) return await video(+arg, req, res);
    if (kind === "state") return sendState(req, res);
    if (kind === "warm") return sendWarm(req, res);
    res.writeHead(200, { "content-type": "text/plain" }); res.end("WhoLiked server OK\n" + BOOT + "\nVER:" + VER + "\nMEM:" + memState + " " + playedAt.size + "\n" + diag.join("\n") + "\n" + (annLine() && annLine() + "\n")); // BOOT change a chaque redemarrage -> le monde recharge les joueurs
  } catch (e) {
    console.error(e.message);
    if (kind === "v") { if (res.headersSent) return res.destroy(); res.writeHead(502); return res.end(); } // pas de texte a la place d'une video (#4)
    if (!res.headersSent) res.writeHead(200);
    res.end("ERROR\n" + String(e.message).slice(0, 900) + "\n"); // le monde ne lit que la 1re ligne
  }
});
// Passage de relais lors d'une mise a jour : pendant un deploiement, Render demarre le nouveau serveur
// alors que l'ancien repond encore a l'adresse publique. Le nouveau lui demande son etat (numeros de videos,
// historique "deja vues", listes chargees) : les parties en cours continuent sans coupure.
// Cle derivee du cookie (meme valeur sur les deux serveurs, jamais affichee) : personne d'autre ne lit /state.
const STATE_KEY = crypto.createHash("sha256").update("wholiked-relais:" + COOKIE).digest("hex").slice(0, 32);
// Les deux serveurs ont des cookies TikTok differents : la synchro "deja vues" utilise sa propre cle,
// SYNC_KEY (meme valeur dans /etc/wholiked/env des deux serveurs, 16 car. minimum). Sans elle, pas de synchro.
const SYNC_KEY = (process.env.SYNC_KEY || "").trim().length >= 16 ? process.env.SYNC_KEY.trim() : "";
function sendState(req, res) {
  const q = new URL(req.url, "http://x").searchParams;
  const since = +q.get("played") || 0;
  const k = Buffer.from(q.get("k") || "");
  const want = Buffer.from(since ? SYNC_KEY : STATE_KEY);
  if (!want.length || k.length !== want.length || !crypto.timingSafeEqual(k, want)) { res.writeHead(404); return res.end(); }
  if (since) { // synchro entre les deux serveurs : seulement les videos vues depuis "since"
    res.writeHead(200, { "content-type": "application/json" });
    return res.end(JSON.stringify({ playedAt: [...playedAt].filter(([, t]) => t > since).slice(-SYNC_MAX) }));
  }
  const fresh = [...lists].filter(([, h]) => Date.now() - h.t < 30 * 60000);
  res.writeHead(200, { "content-type": "application/json" });
  res.end(JSON.stringify({ boot: BOOT, nextSlot: slotUse.keys().next().value, slotUse: [...slotUse], slots, playedAt: [...playedAt], lists: fresh }));
}
// Ordre exact de recyclage des numeros (proposition de goobitydop, #5). Avec le seul nextSlot, un numero ancien mais reutilise
// juste avant le redemarrage etait recycle parmi les premiers, en pleine partie.
function restoreSlotUse(order, nextSlot) {
  const usage = (e) => Array.isArray(e) && Number.isInteger(e[0]) && e[0] >= 0 && e[0] < SLOTS && Number.isSafeInteger(e[1]) && e[1] >= 0;
  if (Array.isArray(order) && order.length === SLOTS && order.every(usage) && new Map(order).size === SLOTS) {
    slotUse.clear(); for (const [i, t] of order) slotUse.set(i, t);
  } else for (let i = 0; i < SLOTS; i++) touch(((nextSlot > 0 ? nextSlot | 0 : 0) + i) % SLOTS); // ancien serveur : nextSlot = le plus ancien
}
function takeState(s) {
  if (!s || !Array.isArray(s.slots) || s.slots.length !== SLOTS) return false;
  s.slots.forEach((v, i) => { slots[i] = v; if (v) slotOf.set(v.id, i); });
  restoreSlotUse(s.slotUse, s.nextSlot);
  for (const [id, t] of s.playedAt || []) markPlayed(id, t); // garde la date la plus recente des deux serveurs
  for (const [k, h] of s.lists || []) keepList(k, h);
  for (const [k, p] of s.profiles || []) profiles.set(k, p);
  BOOT = String(s.boot); // meme BOOT : le monde ne recharge pas les joueurs
  return true;
}
// Meme relais sur disque, pour un redemarrage sur la meme machine (mise a jour) : numeros, listes et profils sont repris.
// Sans lui, tous les joueurs se reinscrivaient d'un coup et TikTok bloquait notre adresse pendant pres d'une heure (16/12, deux fois).
const RELAY_FILE = PLAYED_FILE.slice(0, PLAYED_FILE.lastIndexOf("/")) + "/relais.json", RELAY_MS = 10 * 60000;
function saveRelay() {
  try { fs.writeFileSync(RELAY_FILE, JSON.stringify({ at: Date.now(), boot: BOOT, nextSlot: slotUse.keys().next().value, slotUse: [...slotUse], slots, lists: [...lists], profiles: [...profiles] }), { mode: 0o600 }); }
  catch (e) { console.error("relais non ecrit :", e.code || e.message); }
}
function loadRelay() {
  let s;
  try { s = JSON.parse(fs.readFileSync(RELAY_FILE, "utf8")); } catch { return ""; }
  finally { try { fs.unlinkSync(RELAY_FILE); } catch {} } // une seule fois : un plantage juste apres ne doit pas le relire
  if (!(Date.now() - s.at < RELAY_MS) || !takeState(s)) return "";
  return `memoire reprise : ${s.slots.filter(Boolean).length} videos, ${lists.size} listes, ${profiles.size} profils`;
}
async function inherit(base) {
  try {
    const { status, data: s } = await axios.get(base + "/state?k=" + STATE_KEY, { timeout: 20000, validateStatus: () => true });
    if (status !== 200 || !takeState(s)) return "aucun etat (http " + status + ")";
    return `etat repris : ${s.slots.filter(Boolean).length} videos, ${lists.size} listes`;
  } catch (e) { return "pas de relais : " + String(e.message).slice(0, 60); }
}
// Synchro de l'historique "deja vues" avec les autres serveurs (PEER_URL = leurs adresses https, separees par des virgules) :
// toutes les 2 min, on recupere ce que chacun a vu depuis la derniere fois. Meme route /state et meme cle que le relais.
// Un serveur eteint : la requete echoue sans bruit et on reprend au prochain tour (rien n'est perdu, "since" ne bouge pas).
// 1re copie = 30 jours (~2,3 Mo, de 9 a plus de 90 s via Funnel, mesure le 14/12) : 5 min max au lieu de 20 s, sinon elle
// echouait toujours et "since" ne bougeait jamais. Ensuite, quelques Ko.
const peers = new Map(); // adresse -> { since, busy }
async function syncPeer(base) {
  const p = peers.get(base) || { since: Date.now() - NO_REPEAT_MS, busy: false };
  peers.set(base, p);
  if (p.busy) return; // une copie lente ne se superpose pas a la suivante
  p.busy = true;
  try {
    const asked = Date.now();
    const { status, data } = await axios.get(base + "/state?k=" + encodeURIComponent(SYNC_KEY) + "&played=" + (p.since - 10 * 60000), { timeout: 300000, validateStatus: () => true });
    if (status !== 200 || !data || !Array.isArray(data.playedAt)) return;
    for (const [id, t] of data.playedAt) if (asked - t < NO_REPEAT_MS) markPlayed(id, t); // garde la date la plus recente
    p.since = asked;
  } catch {} finally { p.busy = false; }
}
const PEERS = (process.env.PEER_URL || "").split(",").map((u) => u.trim().replace(/\/+$/, "")).filter(Boolean);
if (require.main === module && PEERS.length && SYNC_KEY) {
  const all = () => PEERS.forEach(syncPeer);
  all(); setInterval(all, 2 * 60000).unref();
}
// ---------- diagnostic (une ligne "diag" par minute dans le journal ; que des compteurs, aucun en-tete ni adresse) ----------
// Type de client deduit du User-Agent, jamais enregistre tel quel. VRChat passe par 3 clients : textes (Unity),
// lecteur video, et yt-dlp qui se presente comme un navigateur. But : voir qui appelle le serveur avant de filtrer.
function clientKind(ua) {
  if (!ua) return "vide";
  if (/UnityPlayer|UnityWebRequest/i.test(ua)) return "unity";
  if (/AVPro|stagefright|ExoPlayer|NSPlayer|Windows-Media|Lavf|libmpv|VLC|AppleCoreMedia|Dalvik/i.test(ua)) return "lecteur";
  if (/curl|wget|python|Go-http|axios|node-fetch|undici|java|okhttp|bot|spider|crawl|scan/i.test(ua)) return "robot";
  if (/Mozilla/i.test(ua)) return "navig";
  return "autre";
}
let reqCount = {};
function countReq(req, kind) {
  const k = (["u", "v", "k", "warm", "state"].includes(kind) ? kind : kind ? "autre" : "racine") + ":" + clientKind(req.headers["user-agent"]);
  reqCount[k] = (reqCount[k] || 0) + 1;
}
const MO = (b) => Math.round(b / 1048576);
function diagLine() {
  const m = process.memoryUsage();
  let items = 0, chars = 0;
  for (const h of lists.values()) for (const v of h.list) { items++; chars += v.play.length + v.id.length + v.author.length; }
  let held = 0, heldN = 0; const seen = new Set();
  for (const res of streaming) { const e = res.wlEntry; if (e && e.dropped && !seen.has(e)) { seen.add(e); held += e.size; heldN++; } } // sorties du cache mais encore en envoi
  const reqs = Object.entries(reqCount).sort((a, b) => b[1] - a[1]).map(([k, n]) => k + "=" + n).join(" ");
  reqCount = {};
  const age = slotAge === Infinity ? "-" : Math.min(9999, Math.round(slotAge / 60000)) + "min"; slotAge = Infinity;
  server.getConnections((err, socks) => console.log(
    `diag rss=${MO(m.rss)} tas=${MO(m.heapUsed)}/${MO(m.heapTotal)} hors-tas=${MO(m.external)} buffers=${MO(m.arrayBuffers)}` +
    ` | listes=${lists.size} videos=${items} ~${MO(chars * 2)}Mo lectures=${reading} fond=${bgActive}+${bgQueue.length}attente signeur=${signStats.neufs}neufs/${signStats.relances}relances vides=${signStats.vides} rythme=${Math.floor(tokens)}/${BURST} frein=${Object.keys(brake).filter((k) => brake[k].wait).join("") || "-"} profils=${profiles.size}` +
    ` | cache=${vcache.size}v/${MO(vbytes)}Mo envois=${streaming.size} retenues=${heldN}v/${MO(held)}Mo relais=${relays}` +
    ` | conv images=${convStats.images} lourdes=${convStats.lourde} ratees=${convStats.ratees} remplacees=${convStats.remplacees} mortes=${convStats.mortes} attente=${convWait.images}+${convWait.lourde} debit=${(dlRate / 1e6).toFixed(1)}Mo/s lenteur=${convSlow.toFixed(2)} numeros=${age}` +
    ` | sockets=${err ? "?" : socks} vues=${playedAt.size} | req/min ${reqs || "-"}`));
}
if (require.main === module) setInterval(diagLine, 60000).unref();

if (require.main === module) {
  const base = process.env.INHERIT_FROM || process.env.RENDER_EXTERNAL_URL, kept = loadRelay();
  (!kept && base ? inherit(base) : Promise.resolve(kept || "premier demarrage")).then((msg) => {
    diag.push(new Date().toISOString().slice(11, 19) + " demarrage v" + VER + " : " + msg);
    server.listen(PORT, () => console.log("WhoLiked server on :" + PORT + " (" + msg + ")"));
  });
}
// Render gratuit s'endort apres 15 min sans visite (~50 s de reveil pour le premier joueur).
// KEEP_AWAKE=1 dans Render : le serveur se visite lui-meme toutes les 10 min (RENDER_EXTERNAL_URL est fourni par Render).
if (require.main === module && process.env.KEEP_AWAKE === "1" && process.env.RENDER_EXTERNAL_URL)
  setInterval(() => axios.get(process.env.RENDER_EXTERNAL_URL, { timeout: 10000, validateStatus: () => true }).catch(() => {}), 10 * 60000);
module.exports = { announce, annLine, inherit, turn, saveRelay, loadRelay, brake, boot: () => BOOT, profiles, pick, holdAt, take, slotOf, slotUse, failedAt, jobs, convStats, convert, convOk, listItem, convReady, convClean, convTune, syncPeer, PEERS, fetchList, bgNow: () => [bgActive, bgQueue.length], solveWaf, fetchPage, signWindow, signStats,profile, playedAt, markPlayed, savePlayed, loadSeed, keepList, lists, slots, vcache, server, diagLine, relaysNow: () => relays, keyPiece, KEYS, K_START, K_END, syncPeer };
