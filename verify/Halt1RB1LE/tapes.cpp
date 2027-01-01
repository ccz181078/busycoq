// Makes the saved tapes of 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---. Nothing here needs trust: Coq checks every tape.
//
//   tapes run DIR K R1 R2 ...   the tapes at the start of the rounds R1, R2, ... and of the round that halts, as DIR/R.bin;
//                               or until the last of them; K rounds run at once, one thread each. Starts again from the last tape in DIR.
//   tapes coq FILE NAME         the tape FILE as Coq strings: NAME.v and NAME_0.v, NAME_1.v, ...
//
// A round starts with the tape  0^inf 1 [B>] W 0^inf  and ends when the machine is back in that shape with a new word Omega(W). Omega is a
// transducer whose states are finite products of level states, built on demand and memoised:
//   F(a, d): a fresh block (a, 1) on top of the open run; N(s, d): the open run itself with (01)^s after it;
//   comp(l, r): r reads the word first, l reads what r writes. Reading 000 with a >= 2 turns F(a) into comp(F(a-3), MU).
// d is the length of the open run minus the zeros already written; zeros are written as soon as they are certain.
// The symbol H marks the halt ("B reads 011"), X a shape without a rule (never seen).
// Away from a few irregular places W is a word in the letters G = 10101011 and Z = 0000, and the states between two "defects" are counters
// F(3k, -2-2k) that have read a 1. A row of them is a polynomial over F2 (RowPoly.v); block() lets it read 64w letters at once, small() fewer
// than 64. defect() follows a defect with the exact rules of step(), three letters at a time.
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <vector>
typedef unsigned long long u64;
typedef unsigned u32;
using std::string;
enum Kind { ID, F, N, COMP, HALT, NORULE };
struct Node {
  Kind kind;
  bool alone;
  int d;
  unsigned char p, pl;
  u32 a, b, nx[2], out[2];
};  // p: the pl bits read and not yet used
static const u32 NO = ~0u, H = 1, X = 2;
static thread_local std::vector<Node> A;
static thread_local std::vector<string> S;
static thread_local std::unordered_map<string, u32> strId;
static thread_local std::unordered_map<u64, u32> compId;
static thread_local std::map<std::tuple<int, int, int, int, u32>, u32> leafId;
static thread_local u32 MU, KA;
static thread_local string MUout, KAout;
static u32 str(const string &s) {
  auto it = strId.find(s);
  if (it != strId.end()) return it->second;
  S.push_back(s);
  return strId[s] = S.size() - 1;
}
static u32 node(Node n) {
  n.nx[0] = n.nx[1] = NO;
  A.push_back(n);
  return A.size() - 1;
}
static void reset() {
  A.clear();
  S.clear();
  strId.clear();
  compId.clear();
  leafId.clear();
  MU = KA = NO;
  for (Kind k : {ID, HALT, NORULE}) {
    Node n{};
    n.kind = k;
    node(n);
  }
}
static bool dead(u32 n) { return A[n].kind >= HALT; }
static u32 leaf(Kind k, u32 a, int d, bool alone = false, int p = 0, int pl = 0) {
  auto key = std::make_tuple(k * 2 + alone, d, p, pl, a);
  auto it = leafId.find(key);
  if (it != leafId.end()) return it->second;
  Node n{};
  n.kind = k;
  n.alone = alone;
  n.d = d;
  n.p = p;
  n.pl = pl;
  n.a = a;
  return leafId[key] = node(n);
}
static u32 comp(u32 l, u32 r) {
  if (!l) return r;
  if (!r || dead(l)) return l;
  u64 key = (u64)l << 32 | r;
  auto it = compId.find(key);
  if (it != compId.end()) return it->second;
  Node n{};
  n.kind = COMP;
  n.a = l;
  n.b = r;
  return compId[key] = node(n);
}
static void feed(u32 &n, char c, string &o);
static void feeds(u32 &n, const string &s, string &o) {
  for (char c : s) {
    feed(n, c, o);
    if (dead(n)) return;
  }
}
// the open run ends with at least d + 2 + (this bound) zeros written, whatever comes
static void sureF(u32 a, int &d, string &o) {
  int lo = -2 - ((int)(a / 3) * 2 - (a % 3 ? 0 : 1));
  for (; d > lo; d--) o += '0';
}
static void sureN(int &d, string &o) {
  for (; d > 0; d--) o += '0';
}
static void sure(bool f, u32 a, int &d, string &o) {
  if (f)
    sureF(a, d, o);
  else
    sureN(d, o);
}
static void step(const Node x, int bit, string &o, u32 &res) {
  if (x.kind == COMP) {
    u32 r = x.b, l = x.a;
    string t;
    feed(r, '0' + bit, t);
    feeds(l, t, o);
    res = comp(l, r);
    return;
  }
  int p = x.p * 2 + bit, pl = x.pl + 1, d = x.d;
  u32 a = x.a;
  bool f = x.kind == F;
  auto close = [&](int less, const string &tail) {
    int z = d + 1 - less;
    if (z < 0) {
      o += 'X';
      res = X;
      return;
    }
    o += string(z, '0') + '1' + tail;
    res = ID;
  };
  if (pl == 2 && p == 2) {
    if (f) sureF(a + 1, d, o);
    res = leaf(x.kind, a + 1, d, x.alone);
    return;
  }  // 10
  if (pl == 2 && p == 3) {  // 11
    if (f) {
      d++;
      sure(a, a - 1, d, o);
      res = a ? leaf(F, a - 1, d) : leaf(N, 0, d);
      feeds(res, a ? "101" : "0101", o);
      return;
    }
    string t;
    for (u32 i = 0; i <= a; i++) t += "01";
    close(0, t);
    return;
  }
  if (f && pl == 1 && bit && a % 3 != 1) {
    int lo = -3 - ((int)(a / 3) * 2 - (a % 3 ? 0 : 1));
    for (; d > lo; d--) o += '0';
  }
  if (pl < 3) {
    res = leaf(x.kind, a, d, x.alone, p, pl);
    return;
  }
  if (p == 1) {
    if (f) sureF(a + 1, d, o);
    res = leaf(x.kind, a + 1, d, x.alone);
    feed(res, '1', o);
    return;
  }  // 001
  if (p == 3) {
    o += 'H';
    res = H;
    return;
  }  // 011
  if (p == 2) {  // 010
    if (!f) {
      if (a) {
        o += 'X';
        res = X;
        return;
      }
      sureF(0, d, o);
      res = leaf(F, 0, d);
      return;
    }
    d++;
    sure(a, a - 1, d, o);
    if (KA == NO) {
      int e = -1;
      sureF(0, e, KAout = "");
      KA = leaf(F, 0, e);
    }
    u32 l;
    if (a)
      l = leaf(F, a - 1, d);
    else {
      l = leaf(N, 0, d);
      feed(l, '0', o);
    }
    string t = KAout;
    u32 k = KA;
    feeds(l, t, o);
    res = comp(l, k);
    return;
  }
  if (f && a >= 2) {
    d += 2;
    sure(a > 2, a - 3, d, o);  // 000
    if (MU == NO) {
      int e = 1;
      string t;
      sureF(0, e, t);
      u32 m = leaf(F, 0, e);
      feed(m, '1', t);
      MU = m;
      MUout = t;
    }
    u32 l;
    if (a > 2)
      l = leaf(F, a - 3, d);
    else {
      l = leaf(N, 0, d);
      feed(l, '0', o);
    }
    string t = MUout;
    u32 m = MU;
    feeds(l, t, o);
    res = comp(l, m);
    return;
  }
  if (f && a == 1) {
    d++;
    close(0, "0101011");
    return;
  }
  if (f) {
    if (x.alone) {
      res = leaf(F, 0, d, true);
      feeds(res, "1111", o);
    } else
      close(0, "010111");
    return;
  }
  if (a == 0) {
    close(1, "1111");
    return;
  }
  if (a > 1) {
    o += 'X';
    res = X;
    return;
  }
  d++;
  sureN(d, o);
  res = leaf(N, 0, d);
  feeds(res, "1111", o);
}
static void feed(u32 &n, char c, string &o) {
  if (n == ID) {
    o += c;
    return;
  }
  if (dead(n)) return;
  if (c == 'H' || c == 'X') {
    o += c;
    n = c == 'H' ? H : X;
    return;
  }
  int b = c - '0';
  if (A[n].nx[b] == NO) {
    string t;
    u32 r = 0;
    step(A[n], b, t, r);
    u32 s = str(t);
    A[n].nx[b] = r;
    A[n].out[b] = s;
  }
  o += S[A[n].out[b]];
  n = A[n].nx[b];
}

// ---------- letters: 1 = G = 10101011, 0 = Z = 0000; chain of canonical elements (F,3k,'1') as lamps ----------
typedef std::vector<u64> V;
static u64 M6[6] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0f0f0f0f0f0f0f0full,
                    0x00ff00ff00ff00ffull, 0x0000ffff0000ffffull, 0x00000000ffffffffull},
           XP[64];
static inline u64 tay(u64 c) {
  for (int i = 0; i < 6; i++) c ^= (c >> (1 << i)) & M6[i];
  return c;
}
// add x^r * src (w words) into dst cyclic of w words (w power of two)
static inline void rotx(u64 *d, const u64 *s, size_t w, u64 r) {
  size_t q = (r >> 6) & (w - 1);
  int b = r & 63;
  if (!b) {
    for (size_t i = 0; i < w; i++) d[(i + q) & (w - 1)] ^= s[i];
    return;
  }
  size_t a = w - q;
  for (size_t i = 0; i < a; i++) d[i + q] ^= s[i] << b;
  for (size_t i = a; i < w; i++) d[i - a] ^= s[i] << b;
  size_t q1 = (q + 1) & (w - 1);
  a = w - q1;
  for (size_t i = 0; i < a; i++) d[i + q1] ^= s[i] >> (64 - b);
  for (size_t i = a; i < w; i++) d[i - a] ^= s[i] >> (64 - b);
}
static inline void shx(u64 *d, const u64 *s, size_t w, u64 r) {
  size_t q = r >> 6;
  int b = r & 63;
  d += q;
  if (!b) {
    for (size_t i = 0; i < w; i++) d[i] ^= s[i];
    return;
  }
  d[0] ^= s[0] << b;
  for (size_t i = 1; i < w; i++) d[i] ^= s[i] << b | s[i - 1] >> (64 - b);
  d[w] ^= s[w - 1] >> (64 - b);
}
static thread_local u64 bugs = 0;
// p: w words, chain polynomial mod 1+x^(64w); A, B: w+1 words each, Psi(out), Psi(in); E, Zc: zeros written, read. tmp: scratch 4w words
static void rec(const u64 *p, u64 n, const u64 *in, u64 *out, size_t w, u64 *A_, u64 *B_, u64 &E, u64 &Zc, u64 *tmp) {
  if (w == 1) {
    u64 c = tay(p[0]), l = in[0], o = 0;
    unsigned __int128 a = 0, b = 0;
    u64 e = 0, z = 0;
    for (int j = 0; j < 64; j++) {
      u64 li = l >> j & 1, oi = li ^ (c & 1);
      u64 mo = oi - 1, mi = li - 1;  // mo = all ones if Z
      o |= oi << j;
      c ^= ((c << 1) ^ 1) & mo;
      e += !oi;
      z += !li;
      c ^= XP[(n + e - z) & 63] & mi;
      bugs |= c & 1;
      c >>= 1;
      unsigned __int128 y = (unsigned __int128)1 << j;
      if (!oi) a ^= (a << 1) ^ y;
      if (!li) b ^= (b << 1) ^ y;
    }
    out[0] = o;
    E = e;
    Zc = z;
    u64 ah = a >> 64, bh = b >> 64;
    A_[0] = tay((u64)a) ^ ah;
    A_[1] = ah;
    B_[0] = tay((u64)b) ^ bh;
    B_[1] = bh;
    return;
  }
  size_t h = w / 2;
  u64 *q = tmp, *A1 = tmp + h, *B1 = A1 + h + 1, *N = B1 + h + 1, *t2 = N + w;
  for (size_t i = 0; i < h; i++) q[i] = p[i] ^ p[i + h];
  u64 E1, Z1, E2, Z2;
  rec(q, n, in, out, h, A1, B1, E1, Z1, t2);
  u64 n1 = n + E1 - Z1;
  memset(N, 0, 8 * w);
  rotx(N, p, w, E1);
  for (size_t i = 0; i <= h; i++) N[i & (w - 1)] ^= A1[i];
  {
    std::vector<u64> &bb = *new std::vector<u64>(w, 0);
    for (size_t i = 0; i <= h; i++) bb[i] = B1[i];
    rotx(N, bb.data(), w, n1);
    delete &bb;
  }
  for (size_t i = 0; i < h; i++) bugs |= N[i] ^ N[i + h];
  u64 *A2 = t2 + 0, *B2 = A2 + h + 1, *t3 = B2 + h + 1;
  rec(N, n1, in + h, out + h, h, A2, B2, E2, Z2, t3);
  E = E1 + E2;
  Zc = Z1 + Z2;
  memset(A_, 0, 8 * (w + 1));
  memset(B_, 0, 8 * (w + 1));
  {
    u64 *X[2] = {A_, B_};
    u64 *P1[2] = {A1, B1};
    u64 *P2[2] = {A2, B2};
    u64 sh[2] = {E2, Z2};
    for (int k = 0; k < 2; k++) {
      for (size_t i = 0; i <= h; i++) {
        X[k][i] ^= P2[k][i];
        X[k][i + h] ^= P2[k][i];
      }
      u64 *d = X[k];
      size_t qq = sh[k] >> 6;
      int b = sh[k] & 63;
      for (size_t i = 0; i <= h && i + qq <= w; i++) d[i + qq] ^= P1[k][i] << b;
      if (b)
        for (size_t i = 0; i <= h && i + qq + 1 <= w; i++) d[i + qq + 1] ^= P1[k][i] >> (64 - b);
    }
  }
}
struct Chain {
  V P;
  u64 n = 0;
};
// one block of 64w letters
static thread_local V tmpv, Av, Bv, fo, nu;
static void block(Chain &g, const u64 *in, u64 *out, size_t w) {
  fo.assign(w, 0);
  for (size_t i = 0; i < g.P.size(); i++) fo[i & (w - 1)] ^= g.P[i];
  tmpv.resize(16 * w + 1024);
  Av.resize(w + 1);
  Bv.resize(w + 1);
  u64 E, Zc;
  rec(fo.data(), g.n, in, out, w, Av.data(), Bv.data(), E, Zc, tmpv.data());
  u64 n2 = g.n + E - Zc;
  size_t L = (n2 >> 6) + w + 4 + g.P.size();
  nu.assign(L + 2, 0);
  if (g.P.size()) shx(nu.data(), g.P.data(), g.P.size(), E);
  for (size_t i = 0; i <= w; i++) nu[i] ^= Av[i];
  shx(nu.data(), Bv.data(), w + 1, n2);
  for (size_t i = w; i < L; i++) nu[i] ^= nu[i - w];
  size_t k = (n2 + 63) >> 6;
  for (size_t i = k; i < L; i++) bugs |= nu[i];
  if (n2 & 63) bugs |= nu[k - 1] >> (n2 & 63);
  if (bugs) {
    printf("BUG in block\n");
    exit(9);
  }
  g.P.assign(nu.begin(), nu.begin() + k);
  g.n = n2;
}
struct Seg {
  bool reg;
  string raw;
  std::shared_ptr<V> L;
  u64 off = 0, len = 0;
};  // raw bits, or len letters from bit off of L
typedef std::vector<Seg> Word;
struct Out {
  Word w;
  string raw;
  std::shared_ptr<V> L;
  u64 len = 0;
};
static inline void getbits(const V &L, u64 off, u64 *dst, size_t w) {
  size_t q = off >> 6;
  int b = off & 63;
  for (size_t i = 0; i < w; i++) {
    u64 a = q + i < L.size() ? L[q + i] : 0, c = q + i + 1 < L.size() ? L[q + i + 1] : 0;
    dst[i] = b ? a >> b | c << (64 - b) : a;
  }
}
// sizes that must not change the result
#ifndef MINSEG
#define MINSEG 64
#define LETTERS 3
#define WIDE 2
#define SMALL 64
#define PIECES 128
#endif
static const u64 MIN = MINSEG;
static void pushRaw(Word &w, const string &r) {
  if (r.empty()) return;
  if (w.size() && !w.back().reg)
    w.back().raw += r;
  else {
    Seg s;
    s.reg = false;
    s.raw = r;
    w.push_back(s);
  }
}
// raw stretches with many letters become letter segments
static void flat(u32 n, std::vector<u32> &v) {
  if (n == ID) return;
  if (A[n].kind == COMP) {
    flat(A[n].b, v);
    flat(A[n].a, v);
  } else
    v.push_back(n);
}
static thread_local std::vector<u32> ch, nwc, p1, p2;
static bool feedFlat(const string &in, string &o) {  // whole chain reads the bits
  string s = in, t, x, y;
  nwc.clear();
  for (size_t k = 0; k < ch.size(); k++) {
    if (s.empty()) {
      nwc.insert(nwc.end(), ch.begin() + k, ch.end());
      break;
    }
    t.clear();
    u32 n = ch[k];
    p1.assign(1, n);
    for (char b : s) {
      if (p1.size() == 1) {
        u32 z = p1[0];
        if (A[z].kind == ID) {
          t += b;
          continue;
        }
        feed(z, b, t);
        if (dead(z)) {
          o += t;
          return false;
        }
        if (A[z].kind == COMP) {
          p1.clear();
          flat(z, p1);
        } else
          p1[0] = z;
        continue;
      }
      if (p1.empty()) {
        t += b;
        continue;
      }
      p2.clear();
      x.assign(1, b);
      for (u32 e : p1) {
        y.clear();
        u32 z = e;
        feeds(z, x, y);
        if (dead(z)) {
          o += y;
          return false;
        }
        flat(z, p2);
        x = y;
      }
      p1.swap(p2);
      t += x;
    }
    for (u32 e : p1)
      if (e != ID) nwc.push_back(e);
    s.swap(t);
  }
  ch.swap(nwc);
  o += s;
  return true;
}
static inline bool canon1(u32 e) {
  const Node &x = A[e];
  return x.kind == F && !x.alone && x.pl == 1 && x.p == 1 && x.a % 3 == 0 && x.d == -2 - 2 * (int)(x.a / 3);
}
static bool feedV(std::vector<u32> &v, const string &in, string &o) {
  ch.swap(v);
  bool r = feedFlat(in, o);
  ch.swap(v);
  return r;
}
// elements to lamps; first element = highest lamp
static Chain grp(const u32 *b, const u32 *e) {
  Chain g;
  for (const u32 *i = b; i < e; i++) g.n += A[*i].a / 3 + 1;
  g.P.assign((g.n + 63) / 64, 0);
  u64 pos = 0;
  for (const u32 *i = e; i-- > b;) {
    g.P[pos >> 6] |= 1ull << (pos & 63);
    pos += A[*i].a / 3 + 1;
  }
  return g;
}
static void ungrp(const Chain &g, std::vector<u32> &v) {
  u64 last = g.n;
  for (size_t i = g.P.size(); i-- > 0;) {
    u64 b = g.P[i];
    while (b) {
      int t = 63 - __builtin_clzll(b);
      b ^= 1ull << t;
      u64 pos = i * 64 + t;
      int k = last - pos - 1;
      last = pos;
      v.push_back(leaf(F, 3 * k, -2 - 2 * k, false, 1, 1));
    }
  }
  if (last) {
    printf("BUG lamp 0\n");
    exit(9);
  }
}
static Chain cat(const Chain &a, const Chain &b) {
  if (!a.n) return b;
  if (!b.n) return a;
  Chain g;
  g.n = a.n + b.n;
  g.P.assign((g.n + 63) / 64 + 2, 0);
  memcpy(g.P.data(), b.P.data(), 8 * b.P.size());
  shx(g.P.data(), a.P.data(), a.P.size(), b.n);
  g.P.resize((g.n + 63) / 64);
  return g;
}  // a reads first
// front part with at least want bits (if there are that many): front, rest
static void cut(const Chain &g, u64 want, Chain &f, Chain &r) {
  if (g.n <= want + 64) {
    f = g;
    r = Chain();
    return;
  }
  u64 s = g.n - want;
  size_t i = s >> 6;
  u64 b = g.P[i] & ((s & 63) == 63 ? ~0ull : ((2ull << (s & 63)) - 1));
  while (!b) b = g.P[--i];
  s = i * 64 + 63 - __builtin_clzll(b);
  if (!s) {
    f = g;
    r = Chain();
    return;
  }
  r.n = s;
  r.P.assign(g.P.begin(), g.P.begin() + (s + 63) / 64);
  if (s & 63) r.P.back() &= (1ull << (s & 63)) - 1;
  f.n = g.n - s;
  f.P.assign((f.n + 63) / 64, 0);
  getbits(g.P, s, f.P.data(), f.P.size());
}
struct Fail {};
struct Dead {
  string s;
};
struct Bits {
  V v;
  u64 len = 0;
  void add(const u64 *p, u64 n) {
    if (!n) return;
    size_t w = (n + 63) / 64;
    if (len & 63) {
      size_t q = len >> 6;
      int b = len & 63;
      v.resize((len + n + 63) / 64 + 1, 0);
      for (size_t i = 0; i < w; i++) {
        u64 x = p[i];
        if (i == w - 1 && (n & 63)) x &= (1ull << (n & 63)) - 1;
        v[q + i] |= x << b;
        v[q + i + 1] |= x >> (64 - b);
      }
    } else {
      v.resize(len / 64);
      v.insert(v.end(), p, p + w);
      if (n & 63) v.back() &= (1ull << (n & 63)) - 1;
    }
    len += n;
    v.resize((len + 63) / 64);
  }
  void push(int l) {
    if (!(len & 63)) v.push_back(0);
    if (l) v.back() |= 1ull << (len & 63);
    len++;
  }
  int at(u64 i) const { return v[i >> 6] >> (i & 63) & 1; }
};
static const char *LB[2] = {"0000", "10101011"};
// c < 64 letters
static u64 small(Chain &g, u64 l, int c0) {
  u64 f = 0;
  for (u64 p : g.P) f ^= p;
  u64 c = tay(f), n = g.n, o = 0, e = 0, z = 0;
  unsigned __int128 a = 0, b = 0;
  for (int j = 0; j < c0; j++) {
    u64 li = l >> j & 1, oi = li ^ (c & 1);
    o |= oi << j;
    if (!oi) {
      c ^= c << 1;
      c ^= 1;
      e++;
    }
    z += !li;
    if (!li) c ^= XP[(n + e - z) & 63];
    bugs |= c & 1;
    c >>= 1;
    unsigned __int128 y = (unsigned __int128)1 << j;
    if (!oi) a ^= (a << 1) ^ y;
    if (!li) b ^= (b << 1) ^ y;
  }
  u64 A_ = tay((u64)a), B_ = tay((u64)b);
  u64 n2 = n + e - z;
  size_t L = (n2 >> 6) + 3;
  if (L < g.P.size() + 2) L = g.P.size() + 2;
  nu.assign(L + 2, 0);
  if (g.P.size()) shx(nu.data(), g.P.data(), g.P.size(), e);
  nu[0] ^= A_;
  shx(nu.data(), &B_, 1, n2);
  for (int i = 0; i < 6; i++)
    if (c0 >> i & 1) {
      u64 car = 0;
      int s = 1 << i;
      for (size_t k = 0; k < L; k++) {
        u64 t = nu[k];
        for (int q = s; q < 64; q *= 2) t ^= t << q; /* add the last s bits of the word before, repeated */
        u64 r = car;
        for (int q = s; q < 64; q *= 2) r |= r << q;
        t ^= r;
        nu[k] = t;
        car = t >> (64 - s);
      }
    }
  size_t k = (n2 + 63) >> 6;
  for (size_t i = k; i < L; i++) bugs |= nu[i];
  if (n2 & 63) bugs |= nu[k - 1] >> (n2 & 63);
  if (bugs) {
    printf("BUG in small\n");
    exit(9);
  }
  g.P.assign(nu.begin(), nu.begin() + k);
  g.n = n2;
  return o;
}
static void apply(Chain &g, Bits &x) {
  if (!g.n) return;
  u64 i = 0;
  while (x.len - i >= 64) {
    size_t w = 1;
    while (w * 2 * 64 <= x.len - i && w * 64 < g.n) w *= 2;
    block(g, x.v.data() + i / 64, x.v.data() + i / 64, w);
    i += 64 * w;
    if (!g.n) return;
  }
  if (i < x.len) x.v[i / 64] = small(g, x.v[i / 64], x.len - i);
}
static bool parse(const string &so, Bits &L) {
  L = Bits();
  size_t n = so.size(), p = 0;
  while (p < n) {
    if (so[p] == '1') {
      if (so.compare(p, 8, LB[1])) return false;
      L.push(1);
      p += 8;
    } else {
      if (so.compare(p, 4, LB[0])) return false;
      L.push(0);
      p += 4;
    }
  }
  return true;
}
static string text(const Bits &L) {
  string t;
  for (u64 i = 0; i < L.len; i++) t += LB[L.at(i)];
  return t;
}
static void split(std::vector<u32> &v, Chain &X, std::vector<u32> &d, Chain &Y) {
  size_t a = 0, b = v.size();
  while (a < b && canon1(v[a])) a++;
  while (b > a && canon1(v[b - 1])) b--;
  X = grp(v.data(), v.data() + a);
  Y = grp(v.data() + b, v.data() + v.size());
  d.assign(v.begin() + a, v.begin() + b);
}
// memo: a short row of elements (by number) reads up to CH letters
static const int CH = LETTERS;
struct Res {
  int st;
  u64 L;
  int len;
  Chain X, Y;
  u32 d;
};  // st 0 fine, 1 more elements needed
static thread_local std::vector<std::vector<u32>> DT;
static thread_local std::map<std::vector<u32>, u32> DI;
static thread_local std::unordered_map<u64, Res> memo;
static thread_local std::unordered_map<u64, u32> app;
static u32 did(const std::vector<u32> &v) {
  auto it = DI.find(v);
  if (it != DI.end()) return it->second;
  DT.push_back(v);
  return DI[v] = DT.size() - 1;
}
static const Res &ask(u32 d, u64 l, int c) {
  u64 key = (u64)d << 16 | l << 4 | c;
  auto it = memo.find(key);
  if (it != memo.end()) return it->second;
  if (memo.size() > 3000000) memo.clear();
  std::vector<u32> v = DT[d];
  string in, so;
  for (int j = 0; j < c; j++) in += LB[l >> j & 1];
  if (!feedV(v, in, so)) throw Dead{so};
  Bits L;
  Res r;
  r.L = 0;
  r.len = 0;
  r.d = 0;
  if (!parse(so, L))
    r.st = 1;
  else {
    r.st = 0;
    r.len = L.len;
    r.L = L.len ? L.v[0] : 0;
    std::vector<u32> dd;
    split(v, r.X, dd, r.Y);
    r.d = did(dd);
  }
  return memo[key] = r;
}
// take the first element of Y
static int pop1(Chain &Y) {
  u64 s = Y.n - 1;
  if (!(Y.P[s >> 6] >> (s & 63) & 1) || 1) {
    size_t i = s >> 6;
    u64 b = Y.P[i] & ((s & 63) == 63 ? ~0ull : ((2ull << (s & 63)) - 1));
    while (!b) b = Y.P[--i];
    s = i * 64 + 63 - __builtin_clzll(b);
  }
  int k = Y.n - 1 - s;
  if (s & 63) {
    Y.P.resize((s >> 6) + 1);
    Y.P.back() &= (1ull << (s & 63)) - 1;
  } else
    Y.P.resize(s >> 6);
  Y.n = s;
  return k;
}
static inline void ap8(Chain &g, u64 &l, int c) {
  if (g.n && c) l = small(g, l, c);
}
static void appendLow(Chain &a, const Chain &b) {
  if (!b.n) return;
  if (!a.n) {
    a = b;
    return;
  }
  a = cat(a, b);
}
static void push0(Chain &Y, const Chain &f) {
  if (!f.n) return;
  Y.P.resize((Y.n + f.n + 63) / 64 + 1, 0);
  shx(Y.P.data(), f.P.data(), f.P.size(), Y.n);
  Y.n += f.n;
  Y.P.resize((Y.n + 63) / 64);
}  // f in front of Y
static const u64 WF = WIDE, BASE = SMALL;
// defect d followed by Y reads letters: afterwards X, d, Y; x becomes what leaves Y. Fail: what leaves is not a row of letters
static void defect(Chain &X, u32 &d, Chain &Y, Bits &x) {
  if (!d) {
    apply(Y, x);
    X = Y;
    Y = Chain();
    return;
  }
  if (x.len <= 2 * BASE - 1) {
    Bits o;
    X = Chain();
    for (u64 i = 0, c0; i < x.len; i += c0) {
      int c = std::min<u64>(std::min<u64>(CH, x.len - i), 64 - (i & 63));
      c0 = c;
      u64 l = x.v[i >> 6] >> (i & 63) & ((1ull << c) - 1);
      ap8(X, l, c);
      if (!d) {
        ap8(Y, l, c);
        o.add(&l, c);
        continue;
      }
      const Res *r;
      for (;;) {
        r = &ask(d, l, c);
        if (!r->st) break;
        if (!Y.n) throw Fail{};
        int k = pop1(Y);
        u64 key = (u64)d << 32 | (u32)k;
        auto it = app.find(key);
        if (it != app.end())
          d = it->second;
        else {
          std::vector<u32> v = DT[d];
          v.push_back(leaf(F, 3 * k, -2 - 2 * k, false, 1, 1));
          d = app[key] = did(v);
        }
      }
      l = r->L;
      int m = r->len;
      d = r->d;
      appendLow(X, r->X);
      ap8(Y, l, m);
      push0(Y, r->Y);
      o.add(&l, m);
    }
    if (!d) {
      X = cat(X, Y);
      Y = Chain();
    }
    x = o;
    return;
  }
  Chain f, r;
  cut(Y, WF * x.len + 64, f, r);
  u64 h = ((x.len / 2 + 32) / 64) * 64;
  Bits a, b;
  a.add(x.v.data(), h);
  b.add(x.v.data() + h / 64, x.len - h);
  Chain X1, X2;
  defect(X1, d, f, a);
  if (!d) {
    apply(r, a);
    X = cat(X1, cat(f, r));
    Y = Chain();
    apply(X, b);
    a.add(b.v.data(), b.len);
    x = a;
    return;
  }
  apply(X1, b);
  defect(X2, d, f, b);
  X = cat(X1, X2);
  a.add(b.v.data(), b.len);
  if (!d) {
    apply(r, a);
    X = cat(X, cat(f, r));
    Y = Chain();
  } else {
    apply(r, a);
    Y = cat(f, r);
  }
  x = a;
}
struct Item {
  std::vector<u32> d;
  Chain g;
};  // defect (may be empty for the first), then lamps
typedef std::vector<Item> St;
static void norm(St &s) {
  St o;
  for (auto &i : s) {
    if (i.d.empty() && !o.empty()) {
      o.back().g = cat(o.back().g, i.g);
      continue;
    }
    o.push_back(std::move(i));
  }
  s.swap(o);
}
static void toSt(const std::vector<u32> &v, St &s) {
  size_t i = 0, n = v.size();
  s.clear();
  Item it;
  while (i < n) {
    size_t j = i;
    while (j < n && canon1(v[j])) j++;
    if (j - i >= 16 || j == n || i == 0) {
      it.g = cat(it.g, grp(v.data() + i, v.data() + j));
      s.push_back(it);
      it = Item();
      i = j;
      if (i < n) {
        while (i < n && !canon1(v[i])) it.d.push_back(v[i++]);
        if (i == n) {
          s.push_back(it);
          it = Item();
        }
      }
    } else {
      it.d.insert(it.d.end(), v.begin() + i, v.begin() + j);
      i = j;
      while (i < n && !canon1(v[i])) it.d.push_back(v[i++]);
      if (i == n) {
        s.push_back(it);
        it = Item();
      }
    }
  }
  if (it.d.size()) s.push_back(it);
}
static bool none(const St &s) {
  for (auto &i : s)
    if (i.d.size() || i.g.n) return false;
  return true;
}
static u64 total(const St &s) {
  u64 n = 0;
  for (auto &i : s) n += i.g.n + i.d.size();
  return n;
}
// whole chain reads letters; throws Fail (state unchanged) if something else than letters leaves it
static void chainRun(St &s, Bits &x) {
  St o;
  for (auto &it0 : s) {
    Item it = it0;
    Chain X;
    u32 dn = did(it.d);
    defect(X, dn, it.g, x);
    it.d = DT[dn];
    if (o.empty()) o.push_back(Item());
    o.back().g = cat(o.back().g, X);
    o.push_back(std::move(it));
  }
  norm(o);
  St p;
  for (auto &i : o)
    if (i.d.size() || i.g.n) p.push_back(std::move(i));
  s.swap(p);
}
// one letter, any chain
static int law1(Chain &g, int in) {
  u64 x = 0;
  for (u64 p : g.P) x ^= p;
  int out = in ^ (__builtin_popcountll(x) & 1);
  int e = !out;
  u64 n2 = g.n + e - !in;
  size_t k = g.P.size() + 1;
  if (k < n2 / 64 + 2) k = n2 / 64 + 2;
  g.P.resize(k, 0);
  u64 c = e, par = 0;
  if (!in) {
    if (n2 == 0 && 0) {
    }
  }
  for (size_t i = 0; i < k; i++) {
    u64 p = g.P[i], t = p;
    if (e) {
      t = p << 1 | c;
      c = p >> 63;
    }
    if (!in && (n2 >> 6) == i) t ^= 1ull << (n2 & 63);
    t ^= t << 1;
    t ^= t << 2;
    t ^= t << 4;
    t ^= t << 8;
    t ^= t << 16;
    t ^= t << 32;
    t ^= par;
    par = -(t >> 63);
    g.P[i] = t;
  }
  if (par) {
    printf("BUG law1\n");
    exit(9);
  }
  g.n = n2;
  k = (n2 + 63) / 64;
  for (size_t i = k; i < g.P.size(); i++) bugs |= g.P[i];
  if (n2 & 63) bugs |= g.P[k - 1] >> (n2 & 63);
  if (bugs) {
    printf("BUG law1b\n");
    exit(9);
  }
  g.P.resize(k);
  return out;
}
static bool parse0(const string &so, std::vector<char> &L) {
  L.clear();
  size_t n = so.size(), p = 0;
  while (p < n) {
    int l = so.compare(p, 8, LB[1]) == 0 ? 1 : so.compare(p, 4, LB[0]) == 0 ? 0 : -1;
    if (l < 0) return false;
    L.push_back(l);
    p += l ? 8 : 4;
  }
  return true;
}
// raw bits, item by item: defects and what follows them are read by a flat window, widened until only letters leave it
static void rawRun(St &s, const string &bits, string &raw) {
  norm(s);
  string cur = bits;
  St o;
  std::vector<char> L;
  for (size_t i = 0; i < s.size() && cur.size(); i++) {
    Item it = s[i];
    s[i] = Item();
    if (it.d.empty() && parse0(cur, L) && L.size() <= 200) {
      string t;
      for (char c : L) t += LB[it.g.n ? law1(it.g, c) : c];
      cur = t;
      o.push_back(it);
      continue;
    }
    for (u64 want = 8 * cur.size() + 200;; want *= 4) {
      Chain f, r;
      cut(it.g, want, f, r);
      std::vector<u32> v = it.d;
      ungrp(f, v);
      string so;
      if (!feedV(v, cur, so)) throw Dead{so};
      bool ok = parse0(so, L) && (v.empty() || canon1(v.back()));
      if (!ok && r.n) continue;
      St fr;
      toSt(v, fr);
      if (r.n) {
        string t;
        for (char c : L) t += LB[law1(r, c)];
        so = t;
        Item q;
        q.g = r;
        fr.push_back(q);
      }
      for (auto &x : fr) o.push_back(x);
      cur = so;
      break;
    }
  }
  for (auto &x : s)
    if (x.g.n || x.d.size()) o.push_back(x);
  norm(o);
  s.swap(o);
  raw += cur;
}
// a stream of pieces of a word from one round to the next
struct Chan {
  std::mutex m;
  std::condition_variable cv;
  std::deque<Seg> q;
  u64 load = 0;
  bool done = false, dead = false;
  u64 cap = 1ull << 27;
  void put(Seg &&x) {
    std::unique_lock<std::mutex> l(m);
    u64 n = x.reg ? x.len : x.raw.size();
    cv.wait(l, [&] { return !load || load + n <= cap; });
    load += n;
    q.push_back(std::move(x));
    cv.notify_all();
  }
  void end(bool d) {
    std::unique_lock<std::mutex> l(m);
    done = true;
    dead = dead || d;
    cv.notify_all();
  }
  bool get(Seg &x) {
    std::unique_lock<std::mutex> l(m);
    cv.wait(l, [&] { return q.size() || done; });
    if (q.empty()) return false;
    x = std::move(q.front());
    q.pop_front();
    load -= x.reg ? x.len : x.raw.size();
    cv.notify_all();
    return true;
  }
};
static u64 PIECE = 1 << 16;
struct Emit {
  Chan &c;
  Bits acc;
  string r;
  u64 piece = PIECE;
  Emit(Chan &c) : c(c) {}
  void sendAcc(bool all) {
    u64 n = all ? acc.len : acc.len / 64 * 64;
    if (!n) return;
    if (all && n < MIN) {
      Seg x;
      x.reg = false;
      x.raw = text(acc);
      acc = Bits();
      c.put(std::move(x));
      return;
    }
    Seg x;
    x.reg = true;
    x.len = n;
    x.L = std::make_shared<V>(acc.v.begin(), acc.v.begin() + (n + 63) / 64);
    Bits rest;
    if (!all && acc.len > n) rest.add(acc.v.data() + n / 64, acc.len - n);
    acc = std::move(rest);
    c.put(std::move(x));
  }
  void sendRaw(const string &t) {
    if (t.empty()) return;
    sendAcc(true);
    Seg x;
    x.reg = false;
    x.raw = t;
    c.put(std::move(x));
  }
  // letters in the raw bits: long rows, and rows at the end when letters follow
  void settle(bool follow) {
    if (r.empty()) return;
    string t;
    t.swap(r);
    size_t n = t.size(), i = 0, st = 0, ls = 0;
    Bits L;
    auto fl = [&](size_t e, bool force) {
      if (L.len >= MIN || (force && L.len)) {
        sendRaw(t.substr(st, ls - st));
        acc.add(L.v.data(), L.len);
        st = e;
      }
      L = Bits();
    };
    while (i < n) {
      int l = t.compare(i, 8, "10101011") == 0 ? 1 : t.compare(i, 4, "0000") == 0 ? 0 : -1;
      if (l < 0) {
        fl(i, false);
        i++;
        ls = i;
        continue;
      }
      if (!L.len) ls = i;
      L.push(l);
      i += l ? 8 : 4;
    }
    fl(n, follow);
    sendRaw(t.substr(st));
  }
  void raw(const string &t) {
    r += t;
    if (r.size() > 100000) settle(false);
  }
  void reg(const u64 *p, u64 n) {
    if (!n) return;
    settle(true);
    acc.add(p, n);
    if (acc.len >= piece) sendAcc(false);
  }
  void seg(const Seg &x, u64 off) {
    if (!x.reg) {
      raw(x.raw.substr(off));
      return;
    }
    settle(true);
    u64 n = x.len - off;
    if (!n) return;
    sendAcc(false);
    if (!acc.len) {
      Seg y = x;
      y.off += off;
      y.len = n;
      if (n >= MIN) {
        c.put(std::move(y));
        return;
      }
    }
    V t((n + 63) / 64);
    getbits(*x.L, x.off + off, t.data(), t.size());
    reg(t.data(), n);
  }
  void end() {
    settle(false);
    sendAcc(true);
  }
};
static void segRun(St &s, Emit &o, const V *src, u64 off, u64 len,
                   u64 &i) {  // letters; src null: blank tape, until the chain is empty
  int calm = 0;
  static thread_local u64 cap = 1;
  cap = std::max<u64>(1, cap / 4);
  while ((!src || i < len) && !none(s)) {
    if (src && len - i < 64) {
      string r, b;
      for (; i < len; i++) b += LB[(*src)[(off + i) >> 6] >> ((off + i) & 63) & 1];
      rawRun(s, b, r);
      o.raw(r);
      break;
    }
    u64 n = total(s);
    size_t w = 1;
    while ((!src || w * 2 * 64 <= len - i) && w * 64 < n && w < cap) w *= 2;
    for (;;) {
      Bits x;
      x.v.assign(w, 0);
      x.len = 64 * w;
      if (src) getbits(*src, off + i, x.v.data(), w);
      try {
        chainRun(s, x);
        o.reg(x.v.data(), x.len);
        i += 64 * w;
        if (w >= cap && ++calm >= 2) {
          cap *= 2;
          calm = 0;
        }
        break;
      } catch (Fail &) {
        if (w > 1) {
          w /= 2;
          cap = w;
          calm = 0;
          continue;
        }
        string r, b;
        Bits y;
        y.v.assign(1, 0);
        y.len = 64;
        if (src) getbits(*src, off + i, y.v.data(), 1);
        b = text(y);
        rawRun(s, b, r);
        o.raw(r);
        i += 64;
        cap = 1;
        calm = 0;
        break;
      }
    }
  }
}
// one round: 0 fine, 1 halt, 2 no rule
static int roundG(Chan &in, Chan &out) {
  Emit o(out);
  o.raw("0");
  St s(1);
  s[0].d.assign(1, leaf(F, 0, -2, true));
  Seg g;
  int k = 0;
  try {
    while (!none(s) && in.get(g)) {
      k++;
      if (!g.reg) {
        string r;
        size_t i = 0;
        for (; i < g.raw.size() && !none(s);) {
          size_t q = k < 4 ? 1 : g.raw.size() - i;
          rawRun(s, g.raw.substr(i, q), r);
          i += q;
        }
        o.raw(r);
        o.raw(g.raw.substr(i));
      } else {
        u64 i = 0;
        segRun(s, o, g.L.get(), g.off, g.len, i);
        if (i < g.len) o.seg(g, i);
      }
      
    }
    if (none(s)) {
      while (in.get(g)) o.seg(g, 0);
    } else {
      u64 i = 0;
      segRun(s, o, nullptr, 0, 0, i);
    }
  } catch (Dead &d) {
    while (in.get(g));
    out.end(true);
    return d.s.size() && d.s.back() == 'H' ? 1 : 2;
  }
  o.end();
  bool dead;
  {
    std::unique_lock<std::mutex> l(in.m);
    dead = in.dead;
  }
  out.end(dead);
  return 0;
}
static void collect(Chan &c, Word &W) {
  W.clear();
  Seg g;
  Bits acc;
  auto fl = [&] {
    if (acc.len) {
      Seg x;
      x.reg = true;
      x.len = acc.len;
      x.L = std::make_shared<V>(std::move(acc.v));
      W.push_back(x);
      acc = Bits();
    }
  };
  while (c.get(g)) {
    if (g.reg) {
      if (!acc.len && !acc.v.capacity()) acc.v.reserve(1 << 16);
      if (g.off & 63) {
        V t((g.len + 63) / 64);
        getbits(*g.L, g.off, t.data(), t.size());
        acc.add(t.data(), g.len);
      } else
        acc.add(g.L->data() + g.off / 64, g.len);
    } else {
      fl();
      pushRaw(W, g.raw);
    }
  }
  fl();
  while (W.size()) {
    Seg &x = W.back();
    if (x.reg) {
      u64 l = x.len;
      while (l && !((*x.L)[(l - 1) >> 6] >> ((l - 1) & 63) & 1)) l--;
      x.len = l;
      x.L->resize((l + 63) / 64);
      if (l) break;
    } else {
      size_t e = x.raw.find_last_not_of('0');
      x.raw.resize(e == string::npos ? 0 : e + 1);
      if (x.raw.size()) break;
    }
    W.pop_back();
  }
}
// K rounds at once, each in its own thread
struct Pool {
  int K;
  std::vector<std::thread> t;
  std::mutex m;
  std::condition_variable cv;
  std::vector<Chan *> in, out;
  std::vector<int> res;
  u64 gen = 0;
  int left = 0;
  bool stop = false;
  Pool(int K) : K(K), in(K), out(K), res(K) {
    for (int k = 0; k < K; k++)
      t.emplace_back([this, k] {
        reset();
        did({});
        u64 seen = 0;
        for (;;) {
          {
            std::unique_lock<std::mutex> l(m);
            cv.wait(l, [&] { return stop || gen != seen; });
            if (stop) return;
            seen = gen;
          }
          int r = roundG(*in[k], *out[k]);
          std::unique_lock<std::mutex> l(m);
          res[k] = r;
          left--;
          cv.notify_all();
        }
      });
  }
  ~Pool() {
    {
      std::unique_lock<std::mutex> l(m);
      stop = true;
      cv.notify_all();
    }
    for (auto &x : t) x.join();
  }
  // returns 0, or the number (from 1) of the round that did not finish. mid: words wanted on the way, by the number of rounds done
  int go(Word &W, int &why, std::map<int, Word> &mid) {
    u64 tl = 0;
    for (auto &x : W) tl += x.len;
    PIECE = 1 << 16;
    while (PIECE < tl / PIECES) PIECE *= 2;
    std::deque<Chan> c(K + 1);
    c[0].cap = ~0ull >> 1;
    for (int k = 0; k < K; k++) in[k] = &c[k], out[k] = &c[k + 1];
    std::vector<std::thread> side;
    std::map<int, Chan> copy;
    for (auto &x : mid) {
      int k = x.first;  // what round k writes goes to the next round and into a copy
      Chan *a = &c[k], &b = copy[k];
      c.emplace_back();
      Chan *d = in[k] = &c.back();
      b.cap = ~0ull >> 1;
      side.emplace_back([a, d, &b] {
        Seg g;
        while (a->get(g)) {
          b.put(Seg(g));
          d->put(std::move(g));
        }
        b.end(a->dead);
        d->end(a->dead);
      });
    }
    {
      std::unique_lock<std::mutex> l(m);
      left = K;
      gen++;
      cv.notify_all();
    }
    side.emplace_back([&] {
      for (auto &x : W)
        for (u64 i = 0; i < (x.reg ? x.len : 1); i += PIECE) {
          Seg y = x;
          if (x.reg) {
            y.off += i;
            y.len = std::min(PIECE, x.len - i);
          }
          c[0].put(std::move(y));
        }
      c[0].end(false);
    });
    Word N;
    collect(c[K], N);
    for (auto &x : side) x.join();
    {
      std::unique_lock<std::mutex> l(m);
      cv.wait(l, [&] { return !left; });
    }
    for (auto &x : mid) collect(copy[x.first], x.second);
    for (int k = 0; k < K; k++)
      if (res[k]) {
        why = res[k];
        return k + 1;
      }
    W.swap(N);
    return 0;
  }
};
static u64 bitsOf(const Word &w) {
  u64 c = 0;
  for (auto &s : w) {
    if (!s.reg)
      c += s.raw.size();
    else {
      u64 g = 0;
      V t((s.len + 63) / 64);
      getbits(*s.L, s.off, t.data(), t.size());
      if (s.len & 63) t.back() &= (1ull << (s.len & 63)) - 1;
      for (u64 x : t) g += __builtin_popcountll(x);
      c += 4 * s.len + 4 * g;
    }
  }
  return c;
}
// a tape is a file: magic number, round, pieces; each piece: 1, letters, the letters as bits, or 0, length, characters 0 and 1
static const u64 MAGIC = 0x4f4d45474131ull;
static bool save(const string &name, const Word &W, u64 r) {
  FILE *f = fopen((name + ".tmp").c_str(), "wb");
  if (!f) return false;
  u64 h[3] = {MAGIC, r, W.size()};
  fwrite(h, 8, 3, f);
  for (auto &s : W) {
    u64 k[2] = {s.reg, s.reg ? s.len : s.raw.size()};
    fwrite(k, 8, 2, f);
    if (s.reg) {
      V t((s.len + 63) / 64);
      getbits(*s.L, s.off, t.data(), t.size());
      if (s.len & 63) t.back() &= (1ull << (s.len & 63)) - 1;
      fwrite(t.data(), 8, t.size(), f);
    } else
      fwrite(s.raw.data(), 1, s.raw.size(), f);
  }
  bool bad = ferror(f);
  return !(fclose(f) | bad) && !rename((name + ".tmp").c_str(), name.c_str());
}
static bool load(const string &name, Word &W, u64 &r) {
  FILE *f = fopen(name.c_str(), "rb");
  u64 h[3], k[2];
  if (!f || fread(h, 8, 3, f) != 3 || h[0] != MAGIC) return false;
  r = h[1];
  W.clear();
  for (u64 i = 0; i < h[2]; i++) {
    if (fread(k, 8, 2, f) != 2) return false;
    Seg s;
    s.reg = k[0];
    if (s.reg) {
      s.len = k[1];
      s.L = std::make_shared<V>((k[1] + 63) / 64);
      if (fread(s.L->data(), 8, s.L->size(), f) != s.L->size()) return false;
    } else {
      s.raw.resize(k[1]);
      if (fread(&s.raw[0], 1, k[1], f) != k[1]) return false;
    }
    W.push_back(s);
  }
  fclose(f);
  return true;
}
// strings of 6 letters a character, at most 96 million letters a file
static bool coq(const Word &W, const string &name) {
  const u64 BIG = 96000000;
  string list, req;
  int files = 0;
  for (auto &s : W) {
    if (!s.reg) {
      list += (list.size() ? ";PR \"" : " PR \"") + s.raw + "\" " + std::to_string(s.raw.size()) + "\n";
      continue;
    }
    for (u64 at = 0; at < s.len; at += BIG) {
      u64 n = std::min(BIG, s.len - at);
      string t((n + 5) / 6, '0');
      for (u64 i = 0; i < n; i++) t[i / 6] += ((*s.L)[(s.off + at + i) >> 6] >> ((s.off + at + i) & 63) & 1) << (i % 6);
      string q = "\"" + t + "\"";
      if (t.size() >= 10000) {
        string part = name + "_" + std::to_string(files++);
        std::ofstream o(part + ".v");
        o << "From Coq Require Import PrimString.\nDefinition s : string := " << q << "%pstring.\n";
        o.close();
        if (!o) return false;
        part = part.substr(part.rfind('/') + 1);
        req += "Require " + part + ".\n";
        q = part + ".s";
      }
      list += (list.size() ? ";PL " : " PL ") + q + " " + std::to_string(n) + "\n";
    }
  }
  std::ofstream o(name + ".v");
  o << "From Coq Require Import Uint63 PrimString List. Import ListNotations. From Halt1RB1LE Require Import Tape.\n"
    << req << "Definition t : list Pc := [" << list << "]%pstring%uint63.\n";
  o.close();
  return !!o;
}
int main(int c, char **v) {
  string m = c > 1 ? v[1] : "";
  Word W;
  u64 r = 0;
  int why = 0;
  if (m == "coq" && c == 4) return load(v[2], W, r) && coq(W, v[3]) ? 0 : 1;
  if (m != "run" || c < 4) return 2;
  for (int i = 0; i < 64; i++) XP[i] = tay(1ull << i);
  string dir = string(v[2]) + "/";
  u64 K = atoi(v[3]);
  std::set<u64> want;
  for (int i = 4; i < c; i++) want.insert(strtoull(v[i], 0, 10));
  for (auto i = want.rbegin(); i != want.rend(); i++)
    if (load(dir + std::to_string(*i) + ".bin", W, r)) break;
  auto now = [] { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); };
  double t0 = now();
  auto keep = [&](const Word &W, u64 r) {
    printf("tape %llu: %llu cells, %.0f s\n", r, bitsOf(W), now() - t0);
    fflush(stdout);
    return save(dir + std::to_string(r) + ".bin", W, r);
  };
  if (!r && want.count(0) && !keep(W, 0)) return 1;
  for (;;) {
    std::map<int, Word> mid;
    for (u64 k = 1; k < K; k++)
      if (want.count(r + k)) mid[k];
    int e = Pool(K).go(W, why, mid);
    for (auto &x : mid)
      if ((!e || x.first < e) && !keep(x.second, r + x.first)) return 1;
    if (!e) {
      r += K;
      if (want.count(r) && !keep(W, r)) return 1;
      if (want.empty() || r >= *want.rbegin()) return 0;
      continue;
    }
    printf("%s in round %llu\n", why == 1 ? "halt" : "no rule", r + e);
    mid.clear();
    int w = why;
    if (e > 1 && Pool(e - 1).go(W, why, mid)) return 1;
    return w == 1 && keep(W, r + e - 1) ? 0 : 1;
  }
}
