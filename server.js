// WhoLiked VRChat - serveur minimal.
// GET /u/<pseudo>  -> texte lu par Udon (likes + favoris du pseudo, chaque video recoit un numero de slot)
// GET /v/<slot>    -> flux mp4 de la video (proxy, Range supporte) pour le lecteur video VRChat
// Le cookie du compte bot est lu dans cookie.txt (ou la variable TT_COOKIE). Jamais renvoye au client.
const http = require("http");
const fs = require("fs");
const axios = require("axios");
const { TiktokService } = require("@tobyg74/tiktok-api-dl/lib/services/tiktokService");
const { _getUserLikedParams } = require("@tobyg74/tiktok-api-dl/lib/constants/params");

const PORT = +process.env.PORT || 8787;
const SLOTS = 4096;           // doit egaler le nombre d'URL /v/N pre-cuites dans le monde
const PER_LIST = 20;          // videos max par liste et par joueur
const COOKIE = (process.env.TT_COOKIE || fs.readFileSync(__dirname + "/cookie.txt", "utf8")).trim();
const UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/107.0.0.0 Safari/537.36 Edg/107.0.1418.35";

const slots = new Array(SLOTS).fill(null); // slot -> { id, author, play }
let nextSlot = 0;
const take = (v) => { const s = nextSlot; nextSlot = (nextSlot + 1) % SLOTS; slots[s] = v; return s; };

// Une seule page signee, pas de boucle (la lib boucle a l'infini quand la liste est privee).
async function fetchList(path, id, secUid) {
  const svc = new TiktokService();
  const url = new URL(`https://www.tiktok.com${path}?${_getUserLikedParams(id, secUid, PER_LIST)}`);
  const sig = svc.generateSignature(url);
  url.searchParams.append("_signature", sig);
  url.searchParams.append("X-Bogus", svc.generateXBogus(url, sig));
  const { data } = await axios.get(url.toString(), {
    timeout: 15000,
    headers: { "user-agent": UA, cookie: COOKIE, "x-tt-params": svc.generateXTTParams(url.searchParams.toString()) },
  });
  const items = (data && data.itemList) || [];
  return items.filter((v) => v.video && v.video.playAddr).slice(0, PER_LIST)
    .map((v) => ({ id: v.id, author: v.author.uniqueId, play: v.video.playAddr }));
}

// Page profil avec le cookie (sans cookie, TikTok bloque les IP de serveurs cloud comme Render).
const PAGE_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36";
const profiles = new Map(); // pseudo -> { id, secUid, uniqueId } : ne change pas, evite de re-solliciter TikTok
async function profile(pseudo) {
  const key = pseudo.toLowerCase();
  if (profiles.has(key)) return profiles.get(key);
  const get = (extra) => axios.get("https://www.tiktok.com/@" + pseudo, {
    timeout: 15000, maxRedirects: 0, validateStatus: () => true,
    headers: { "user-agent": PAGE_UA, cookie: COOKIE + extra, "accept-language": "en-US,en;q=0.9" },
  });
  const parse = (data) => {
    const m = /<script id="__UNIVERSAL_DATA_FOR_REHYDRATION__"[^>]*>([\s\S]*?)<\/script>/.exec(data);
    return m && JSON.parse(m[1]).__DEFAULT_SCOPE__["webapp.user-detail"];
  };
  let r = await get(""), d = parse(r.data);
  // Page anti-robot : on renvoie les cookies temporaires qu'elle pose et on reessaie une fois.
  const setc = (r.headers["set-cookie"] || []).map((c) => c.split(";")[0]);
  if (!d && setc.length) { r = await get("; " + setc.join("; ")); d = parse(r.data); }
  if (!d) { // diagnostic : noms des cookies poses + debut de page, longues valeurs masquees
    const names = setc.map((c) => c.split("=")[0]).join(",");
    const body = String(r.data).replace(/[A-Za-z0-9_\-+/=%.]{24,}/g, "#").replace(/\s+/g, " ").slice(0, 600);
    throw new Error(`profil illisible: http=${r.status} len=${String(r.data).length} setcookie=${names} body=${body}`);
  }
  if (d.statusCode === 10221 || d.statusCode === 10202 || !d.userInfo) return null; // pseudo inexistant
  const u = d.userInfo.user, p = { id: u.id, secUid: u.secUid, uniqueId: u.uniqueId };
  if (profiles.size > 5000) profiles.clear();
  profiles.set(key, p);
  return p;
}

async function user(pseudo) {
  const p = await profile(pseudo); // une erreur ici -> "ERROR" (Retry), pas "pseudo introuvable"
  if (!p) return "NOTFOUND\n";
  const { id: uid, secUid, uniqueId } = p;
  const [likes, favs] = await Promise.all([
    fetchList("/api/favorite/item_list/", uid, secUid).catch(() => []),
    fetchList("/api/user/collect/item_list/", uid, secUid).catch(() => []),
  ]);
  const out = ["OK", uniqueId, `L:${likes.length ? "OK" : "PRIVATE"}`, `F:${favs.length ? "OK" : "PRIVATE"}`];
  for (const v of likes) out.push(`L|${take(v)}|${v.author}`);
  for (const v of favs) out.push(`F|${take(v)}|${v.author}`);
  return out.join("\n") + "\n";
}

async function video(slot, req, res) {
  const v = slots[slot];
  if (!v) { res.writeHead(404); return res.end(); }
  const up = await axios.get(v.play, {
    responseType: "stream", timeout: 20000, validateStatus: () => true,
    headers: { "user-agent": UA, cookie: COOKIE, referer: "https://www.tiktok.com/", ...(req.headers.range ? { range: req.headers.range } : {}) },
  });
  const h = { "content-type": "video/mp4", "accept-ranges": "bytes" };
  for (const k of ["content-length", "content-range"]) if (up.headers[k]) h[k] = up.headers[k];
  res.writeHead(up.status, h);
  up.data.pipe(res);
}

http.createServer(async (req, res) => {
  const [, kind, arg] = decodeURIComponent(req.url.split("?")[0]).split("/");
  console.log(new Date().toISOString(), req.method, kind, arg);
  try {
    if (kind === "u" && arg) {
      const pseudo = arg.replace(/^@/, "").trim();
      if (!/^[\w.]{2,24}$/.test(pseudo)) { res.writeHead(200); return res.end("NOTFOUND\n"); }
      res.writeHead(200, { "content-type": "text/plain; charset=utf-8" });
      return res.end(await user(pseudo));
    }
    if (kind === "v" && /^\d+$/.test(arg) && +arg < SLOTS) return await video(+arg, req, res);
    res.writeHead(200, { "content-type": "text/plain" }); res.end("WhoLiked server OK\n");
  } catch (e) {
    console.error(e.message);
    if (!res.headersSent) res.writeHead(200);
    res.end("ERROR\n" + String(e.message).slice(0, 900) + "\n"); // le monde ne lit que la 1re ligne
  }
}).listen(PORT, () => console.log("WhoLiked server on :" + PORT));
