// WhoLiked VRChat - serveur minimal.
// GET /u/<pseudo>  -> texte lu par Udon (likes "L" + republications "F" du pseudo, chaque video recoit un numero de slot)
// GET /v/<slot>    -> flux mp4 de la video (proxy, Range supporte) pour le lecteur video VRChat
// Le cookie du compte bot est lu dans cookie.txt (ou la variable TT_COOKIE). Jamais renvoye au client.
const http = require("http");
const fs = require("fs");
const crypto = require("crypto");
const https = require("https");
const axios = require("axios");
// connexions TLS reutilisees vers TikTok : evite une poignee de main par requete
axios.defaults.httpsAgent = new https.Agent({ keepAlive: true, maxSockets: 64 });
const { TiktokService } = require("@tobyg74/tiktok-api-dl/lib/services/tiktokService");
const { _getUserLikedParams, _getUserRepostsParams } = require("@tobyg74/tiktok-api-dl/lib/constants/params");

const PORT = +process.env.PORT || 8787;
const SLOTS = 4096;           // doit egaler le nombre d'URL /v/N pre-cuites dans le monde
const PER_LIST = 40;          // videos tirees au hasard par liste et par joueur (une partie fait au plus 30 manches)
const MAX_FETCH = 300;        // videos lues chez TikTok par liste (reponse apres ~12 s, le reste en fond)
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
let nextSlot = 0;
// Une meme video garde le meme slot (re-inscription, deux joueurs qui l'ont likee) :
// l'historique "deja passee" du monde, tenu par numero de slot, la reconnait.
const slotOf = new Map(); // id TikTok -> slot
const take = (v) => {
  const old = slotOf.get(v.id);
  if (old !== undefined && slots[old] && slots[old].id === v.id) { slots[old] = v; return old; }
  const s = nextSlot; nextSlot = (nextSlot + 1) % SLOTS;
  if (slots[s] && slotOf.get(slots[s].id) === s) slotOf.delete(slots[s].id);
  slots[s] = v; slotOf.set(v.id, s);
  return s;
};
// Videos lues recemment (toutes instances) : evitees pendant NO_REPEAT_MS dans les nouveaux tirages.
const NO_REPEAT_MS = 30 * 86400000; // 30 j : jamais vues d'abord, puis les plus anciennement vues (ne bloque jamais)
const PLAYED_MAX = 200000;           // ~7 Mo sur disque au maximum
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
  playedDirty = false;
  try { fs.writeFileSync(PLAYED_FILE + ".tmp", JSON.stringify([...playedAt])); fs.renameSync(PLAYED_FILE + ".tmp", PLAYED_FILE); memState = "OK"; }
  catch (e) { memState = "KO " + (e.code || "?"); console.error("sauvegarde historique impossible :", e.message); }
}
// Etat de la memoire sur disque, affiche dans le menu debug du monde (ligne 4 "MEM:") : OK si le dossier est inscriptible
// (KO EROFS = commande StateDirectory jamais lancee sur ce serveur), puis selon la derniere sauvegarde.
let memState;
try { fs.accessSync(PLAYED_FILE.slice(0, PLAYED_FILE.lastIndexOf("/")), fs.constants.W_OK); memState = "OK"; }
catch (e) { memState = "KO " + (e.code || "?"); }
if (require.main === module) {
  setInterval(savePlayed, 5 * 60000).unref();
  for (const sig of ["SIGTERM", "SIGINT"]) process.on(sig, () => { savePlayed(); process.exit(0); });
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
const recent = (v) => Date.now() - (playedAt.get(v.id) || 0) < NO_REPEAT_MS;

// Signatures TikTok : la bibliotheque monte 2 faux navigateurs (jsdom) neufs par page puis les jette : ~34 ms de CPU par page
// et beaucoup de memoire a ramasser quand des dizaines de listes se lisent ensemble. On en garde un seul, charge une fois
// (~15 ms par page). S'il plante, ou si TikTok refuse une page signee avec lui, on le jette et on refait la page avec un neuf.
const signer = new TiktokService();
const { JSDOM } = require(require.resolve("jsdom", { paths: [require.resolve("@tobyg74/tiktok-api-dl")] }));
let signWin = null, signUses = 0;
const signStats = { neufs: 0, relances: 0 }; // diagnostic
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
  if (retry && (!data || typeof data !== "object")) return again(); // reponse vide ou page HTML : signature refusee ?
  return data || {};
}

// Jusqu'a MAX_FETCH videos page par page (30 par page), puis PER_LIST tirees au hasard :
// chaque inscription donne un autre tirage, et pas seulement les plus recentes.
// Depuis Render, TikTok repond lentement (~10-15 s par page) et les pages se suivent (curseur = date) :
// on repond au joueur apres FIRST_MS avec ce qu'on a, et la suite se charge en fond dans la meme liste.
// Le monde redemande un tirage a chaque fin de partie : il pioche alors dans la liste complete.
// Liste gardee 30 min : un joueur qui se re-inscrit (Retry, nouvelle partie) repond tout de suite
// avec un nouveau tirage. Pas plus longtemps : les liens video de TikTok expirent.
const FIRST_MS = +process.env.FIRST_MS || 12000; // le joueur attend au plus ~12 s (+ la page en cours)
const BG_MAX_MS = 180000;     // chargement en fond : 3 min max
const lists = new Map(); // kind+id -> { t, list }
// Une liste (~300 liens TikTok) pese plusieurs centaines de Ko : l'ancien plafond de 2000 listes depassait la memoire
// de Node (~520 Mo) -> 3 plantages la nuit du 10/12 (970 pseudos). On jette les listes perimees (> 30 min, liens expires)
// et on en garde 500 au plus, les plus anciennes partant d'abord.
const LISTS_MAX = 500;
function keepList(key, hit) {
  const now = Date.now();
  for (const [k, h] of lists) if (now - h.t > 30 * 60000) lists.delete(k);
  lists.delete(key); lists.set(key, hit); // en fin de Map : la plus recente
  for (const k of lists.keys()) { if (lists.size <= LISTS_MAX) break; lists.delete(k); }
}
async function fetchList(kind, id, secUid) {
  const key = kind + id;
  let hit = lists.get(key);
  if (!hit || Date.now() - hit.t > 30 * 60000) {
    hit = { t: Date.now(), list: [] };
    await readList(kind, id, secUid, hit); // rend la main apres la 1re salve ; la liste continue de grandir
    if (hit.list.length) keepList(key, hit); // liste vide non gardee : le joueur peut la rendre publique puis Retry
  }
  const list = [...hit.list];
  for (let i = list.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [list[i], list[j]] = [list[j], list[i]]; }
  // d'abord les videos pas vues recemment ; s'il en manque, les plus anciennement vues
  const fresh = list.filter((v) => !recent(v));
  const seen = list.filter(recent).sort((a, b) => playedAt.get(a.id) - playedAt.get(b.id));
  const out = fresh.concat(seen).slice(0, PER_LIST);
  out.total = hit.list.length; // nombre deja charge (affiche dans le menu debug du monde)
  return out;
}

// Plafond de qualite : 1080p, 60 i/s, 6 Mb/s (largement assez pour un ecran VRChat).
// TikTok sert d'habitude du H.264 540-720p a ~1 Mb/s ; certaines videos "original" montent a 15-24 Mb/s (40 Mo et plus).
// Au-dessus du plafond : version H.264 plus legere si TikTok en propose une, sinon la video reste telle quelle.
const CAP_BPS = 6e6;
function pick(vi) {
  const ok = (w, h, fps, br) => Math.min(w || 0, h || 0) <= 1080 && !(fps > 60) && !(br > CAP_BPS);
  if (ok(vi.width, vi.height, 0, vi.bitrate)) return { play: vi.playAddr };
  const alt = (vi.bitrateInfo || [])
    .filter((b) => b.CodecType === "h264" && b.PlayAddr && (b.PlayAddr.UrlList || []).length && ok(b.PlayAddr.Width, b.PlayAddr.Height, b.BitrateFPS, b.Bitrate))
    .sort((a, b) => b.Bitrate - a.Bitrate)[0];
  return { play: alt ? alt.PlayAddr.UrlList[0] : vi.playAddr };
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
let bgActive = 0; const bgQueue = [];
const bgAcquire = () => bgActive < BG_READS ? (bgActive++, Promise.resolve()) : new Promise((r) => bgQueue.push(r));
function bgRelease() { const next = bgQueue.shift(); if (next) next(); else bgActive--; }
function readList(kind, id, secUid, hit) {
  const seenIds = new Set();
  let cursor = 0, raw = 0, page = 0, why = "max", answered = false, ok, ko, firstAt = 0;
  const ready = new Promise((res, rej) => { ok = res; ko = rej; });
  const answer = (err) => { if (answered) return; answered = true; firstAt = hit.list.length; err ? ko(err) : ok(); };
  const t0 = Date.now();
  let bg = false, tBg = 0; // tBg : debut de la suite en fond (l'attente dans la file ne compte pas dans BG_MAX_MS)
  const timer = setTimeout(() => { if (hit.list.length) answer(); }, FIRST_MS);
  (async () => {
    for (; page < 16 && seenIds.size < MAX_FETCH; page++) { // ~1 video sur 6 n'a pas de lien lisible : ~12 pages pour en avoir 300
      if (answered && !bg) { await bgAcquire(); bg = true; tBg = Date.now(); } // joueur deja servi : la suite attend son tour
      if (Date.now() - (bg ? tBg : t0) >= BG_MAX_MS) { why = "temps"; break; }
      const qs = kind === "L"
        ? _getUserLikedParams(id, secUid, 30).replace(/cursor=\d+/, "cursor=" + cursor)
        : _getUserRepostsParams(secUid, cursor, 30);
      let d;
      try { d = await fetchPage(kind === "L" ? "/api/favorite/item_list/" : "/api/repost/item_list/", qs); }
      catch (e) { why = "refus:" + String(e.message).slice(0, 40); if (page === 0) { clearTimeout(timer); note(kind, 0, 0, 0, why, t0); return answer(e); } break; } // refus TikTok : on garde les pages deja lues
      raw += (d.itemList || []).length;
      for (const v of d.itemList || []) if (v.video && v.video.playAddr && !seenIds.has(v.id)) {
        seenIds.add(v.id);
        hit.list.push({ id: v.id, author: v.author.uniqueId, ...pick(v.video), viaPage: kind === "R" });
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
    note(kind, page, hit.list.length, raw, why + early, t0);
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
function userOnce(pseudo) {
  const k = pseudo.toLowerCase();
  if (!inflight.has(k)) inflight.set(k, user(pseudo).finally(() => inflight.delete(k)));
  return inflight.get(k);
}

async function user(pseudo) {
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
  for (const v of likes) out.push(`L|${take(v)}|${v.author}`);
  for (const v of reposts) out.push(`F|${take(v)}|${v.author}`);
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
let vbytes = 0;
function dropVideo(slot) { const e = vcache.get(slot); if (e) { e.dropped = true; vbytes -= e.size; vcache.delete(slot); } }
function getVideo(slot, v) {
  const e = vcache.get(slot);
  if (e && e.play === v.play && !e.failed) { vcache.delete(slot); vcache.set(slot, e); return e; } // plus recent en dernier
  dropVideo(slot); // slot reattribue a une autre video, ou echec precedent
  // buf : memoire de la taille annoncee ; got : octets deja recus ; wake() reveille les envois en attente
  const entry = { play: v.play, size: 0, buf: null, got: 0, done: false, failed: false, waiters: [] };
  entry.wake = () => { const w = entry.waiters; entry.waiters = []; w.forEach((f) => f()); };
  entry.more = () => new Promise((r) => entry.waiters.push(r));
  entry.ready = (async () => { // resolu quand la taille est connue (ou echec)
    let link = v.play, ck = COOKIE, ua = UA;
    if (v.viaPage) { // republication : les liens de la liste sont refuses par TikTok (verifie), ceux de la page marchent
      const { d, setc } = await tiktokPage(`/@${v.author}/video/${v.id}`, "webapp.video-detail");
      link = pick(d.itemInfo.itemStruct.video).play;
      ck = COOKIE + (setc.length ? "; " + setc.join("; ") : ""); ua = PAGE_UA;
    }
    const r = await axios.get(link, {
      responseType: "stream", timeout: 30000, validateStatus: () => true,
      headers: { "user-agent": ua, cookie: ck, referer: "https://www.tiktok.com/" },
    });
    const total = +r.headers["content-length"] || 0;
    if (r.status !== 200 || !/video|octet/.test(r.headers["content-type"] || "") || !total || total > VIDEO_MAX) {
      r.data.destroy(); throw new Error(`pas servable (${r.status}, ${total} o)`);
    }
    entry.buf = Buffer.allocUnsafe(total); entry.size = total; vbytes += total;
    for (const k of vcache.keys()) { if (vbytes <= CACHE_MAX) break; if (k !== slot) dropVideo(k); }
    // TikTok qui se tait en plein envoi : sans ce delai, la video et les joueurs qui l'attendent restaient en memoire pour toujours
    let idle; const arm = () => { clearTimeout(idle); idle = setTimeout(() => r.data.destroy(new Error("TikTok muet 30 s")), 30000); };
    arm();
    r.data.on("data", (c) => { arm(); const n = Math.min(c.length, total - entry.got); c.copy(entry.buf, entry.got, 0, n); entry.got += n; entry.wake(); });
    r.data.on("end", () => { clearTimeout(idle); entry.done = entry.got === total; if (!entry.done) fail("coupee a " + entry.got); entry.wake(); });
    r.data.on("error", (err) => { clearTimeout(idle); fail(err.message); });
    return true;
  })().catch((err) => { fail(err.message); return false; });
  function fail(msg) {
    if (entry.failed) return;
    console.error("video", slot, String(msg).slice(0, 120));
    entry.failed = true; if (vcache.get(slot) === entry) dropVideo(slot); // le prochain essai retelechargera
    entry.wake();
  }
  vcache.set(slot, entry);
  return entry;
}

// envoie buf[start..end] au fur et a mesure de l'arrivee ; false si le telechargement a echoue en route
const streaming = new Set(); // envois en cours (diagnostic : une video retenue par un envoi bloque reste en memoire)
async function sendRange(entry, res, start, end) {
  let pos = start, closed = false;
  streaming.add(res); res.wlEntry = entry;
  res.on("close", () => { closed = true; streaming.delete(res); entry.wake(); });
  while (pos <= end && !closed) {
    const upto = Math.min(entry.got, end + 1);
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
  const v = slots[slot];
  if (!v) { res.writeHead(404); return res.end(); }
  markPlayed(v.id);
  const entry = getVideo(slot, v);
  if (await entry.ready) {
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
    if (!(await sendRange(entry, res, start, end))) res.destroy(); // coupure TikTok en route : le lecteur reessaiera
    return;
  }
  // trop grosse ou echec du cache : relais direct comme avant
  const up = await axios.get(v.play, {
    responseType: "stream", timeout: 20000, validateStatus: () => true,
    headers: { "user-agent": UA, cookie: COOKIE, referer: "https://www.tiktok.com/", ...(req.headers.range ? { range: req.headers.range } : {}) },
  });
  const h = { "content-type": "video/mp4", "accept-ranges": "bytes" };
  for (const k of ["content-length", "content-range"]) if (up.headers[k]) h[k] = up.headers[k];
  res.writeHead(up.status, h);
  relays++;
  let done = false; const stop = () => { if (done) return; done = true; relays--; up.data.destroy(); };
  res.on("close", stop); up.data.on("end", stop); up.data.on("error", stop); // joueur parti : on arrete aussi le telechargement TikTok
  up.data.pipe(res);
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

const server = http.createServer(async (req, res) => {
  let path; try { path = decodeURIComponent(req.url.split("?")[0]); } catch { path = req.url.split("?")[0]; }
  const [, kind, arg] = path.split("/");
  console.log(new Date().toISOString(), req.method, kind, arg);
  countReq(req, kind);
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
      const k = pseudo.toLowerCase();
      if (!profiles.has(k) && !inflight.has(k) && !newPseudoOk()) { res.writeHead(200, { "content-type": "text/plain; charset=utf-8" }); return res.end("ERROR\nServeur tres demande : reessaie dans quelques minutes\n"); }
      res.writeHead(200, { "content-type": "text/plain; charset=utf-8" });
      return res.end(await userOnce(pseudo));
    }
    if (kind === "v" && /^\d+$/.test(arg) && +arg < SLOTS) return await video(+arg, req, res);
    if (kind === "state") return sendState(req, res);
    if (kind === "warm") return sendWarm(req, res);
    res.writeHead(200, { "content-type": "text/plain" }); res.end("WhoLiked server OK\n" + BOOT + "\nVER:" + VER + "\nMEM:" + memState + " " + playedAt.size + "\n" + diag.join("\n") + "\n"); // BOOT change a chaque redemarrage -> le monde recharge les joueurs
  } catch (e) {
    console.error(e.message);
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
    return res.end(JSON.stringify({ playedAt: [...playedAt].filter(([, t]) => t > since) }));
  }
  const fresh = [...lists].filter(([, h]) => Date.now() - h.t < 30 * 60000);
  res.writeHead(200, { "content-type": "application/json" });
  res.end(JSON.stringify({ boot: BOOT, nextSlot, slots, playedAt: [...playedAt], lists: fresh }));
}
async function inherit(base) {
  try {
    const { status, data: s } = await axios.get(base + "/state?k=" + STATE_KEY, { timeout: 20000, validateStatus: () => true });
    if (status !== 200 || !s || !Array.isArray(s.slots) || s.slots.length !== SLOTS) return "aucun etat (http " + status + ")";
    s.slots.forEach((v, i) => { slots[i] = v; if (v) slotOf.set(v.id, i); });
    nextSlot = s.nextSlot | 0;
    for (const [id, t] of s.playedAt || []) markPlayed(id, t); // garde la date la plus recente des deux serveurs
    for (const [k, h] of s.lists || []) keepList(k, h);
    BOOT = String(s.boot); // meme BOOT : le monde ne recharge pas les joueurs
    return `etat repris : ${s.slots.filter(Boolean).length} videos, ${lists.size} listes`;
  } catch (e) { return "pas de relais : " + String(e.message).slice(0, 60); }
}
// Synchro de l'historique "deja vues" avec l'autre serveur (PEER_URL = son adresse https) : toutes les 2 min,
// on recupere ce qu'il a vu depuis la derniere fois. Meme route /state et meme cle que le relais : pas de nouveau pont.
// L'autre serveur eteint : la requete echoue sans bruit et on reprend au prochain tour (rien n'est perdu, "since" ne bouge pas).
let peerSince = Date.now() - NO_REPEAT_MS, peerState = "";
async function syncPeer(base) {
  try {
    const asked = Date.now();
    const { status, data } = await axios.get(base + "/state?k=" + encodeURIComponent(SYNC_KEY) + "&played=" + (peerSince - 10 * 60000), { timeout: 20000, validateStatus: () => true });
    if (status !== 200 || !data || !Array.isArray(data.playedAt)) { peerState = "http " + status; return; }
    for (const [id, t] of data.playedAt) if (asked - t < NO_REPEAT_MS) markPlayed(id, t); // garde la date la plus recente
    peerSince = asked; peerState = "OK " + data.playedAt.length;
  } catch (e) { peerState = "injoignable"; }
}
if (require.main === module && process.env.PEER_URL && SYNC_KEY) {
  syncPeer(process.env.PEER_URL);
  setInterval(() => syncPeer(process.env.PEER_URL), 2 * 60000).unref();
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
  server.getConnections((err, socks) => console.log(
    `diag rss=${MO(m.rss)} tas=${MO(m.heapUsed)}/${MO(m.heapTotal)} hors-tas=${MO(m.external)} buffers=${MO(m.arrayBuffers)}` +
    ` | listes=${lists.size} videos=${items} ~${MO(chars * 2)}Mo lectures=${reading} fond=${bgActive}+${bgQueue.length}attente signeur=${signStats.neufs}neufs/${signStats.relances}relances profils=${profiles.size}` +
    ` | cache=${vcache.size}v/${MO(vbytes)}Mo envois=${streaming.size} retenues=${heldN}v/${MO(held)}Mo relais=${relays}` +
    ` | sockets=${err ? "?" : socks} vues=${playedAt.size} | req/min ${reqs || "-"}`));
}
if (require.main === module) setInterval(diagLine, 60000).unref();

if (require.main === module) {
  const base = process.env.INHERIT_FROM || process.env.RENDER_EXTERNAL_URL;
  (base ? inherit(base) : Promise.resolve("premier demarrage")).then((msg) => {
    diag.push(new Date().toISOString().slice(11, 19) + " demarrage v" + VER + " : " + msg);
    server.listen(PORT, () => console.log("WhoLiked server on :" + PORT + " (" + msg + ")"));
  });
}
// Render gratuit s'endort apres 15 min sans visite (~50 s de reveil pour le premier joueur).
// KEEP_AWAKE=1 dans Render : le serveur se visite lui-meme toutes les 10 min (RENDER_EXTERNAL_URL est fourni par Render).
if (require.main === module && process.env.KEEP_AWAKE === "1" && process.env.RENDER_EXTERNAL_URL)
  setInterval(() => axios.get(process.env.RENDER_EXTERNAL_URL, { timeout: 10000, validateStatus: () => true }).catch(() => {}), 10 * 60000);
module.exports = { fetchList, bgNow: () => [bgActive, bgQueue.length], solveWaf, fetchPage, signWindow, signStats,profile, playedAt, markPlayed, savePlayed, loadSeed, keepList, lists, slots, vcache, server, diagLine, relaysNow: () => relays, keyPiece, KEYS, K_START, K_END, syncPeer };
