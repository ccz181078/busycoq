"""parts.py full|short : write the parts, their rules for make, and the goals for words.cpp.
full: P1.v .. P16b.v, Halt.v and count.bin (the number of returns from returns.txt).
short: Q1.v .. Q3.v, the same for the first 10^300 returns."""
import sys
sys.set_int_max_str_digits(0)
full = sys.argv[1] == 'full'
P = 'P' if full else 'Q'
if full:
    # The words S1 .. S15 are after 10^e returns; S12m .. S15m are four more in between.
    E = {'S%d' % (i + 1): e for i, e in enumerate(
        [4640, 6562, 8037, 9280, 10375, 11366, 12276, 13124, 13920, 14673, 15389, 16073, 16730, 17361, 17971])}
    E.update(S12m=16410, S13m=17055, S14m=17675, S15m=18270)
else:
    E = {'V1': 100, 'V2': 200, 'V3': 300}
FILE = '''Require Import PArith. From BusyCoq Require Import Individual62 Return436 BigUint. From Big Require Import ReturnBig Late %s. Import TM436 TM436Big.
Theorem p : %s.
Proof. apply (%s). native_cast_no_check (@eq_refl bool true). Time Qed.
'''
def ten(w): return '(ten %d%%positive)' % E[w]
def write(k, words, claim, lemma):
    open(P + k + '.v', 'w').write(FILE % (words, claim, lemma))
    names.append(P + k)
    rules.append('%s%s.vo: ReturnBig.vo Late.vo %s\n' % (P, k, ' '.join(w + '.vo' for w in words.split())))
names, rules = [], []
words = sorted(E, key=E.get)
write('1', words[0], 'leads (bseed (b1 bNil)) (%s tt)' % words[0], 'late_ok ' + ten(words[0]))
for a, b in zip(words, words[1:]):
    n = int(a[1:].rstrip('m')) + 1
    k = str(n) + ('' if n < 13 else 'b' if a.endswith('m') else 'a')
    write(k, a + ' ' + b, 'leads (%s tt) (%s tt)' % (a, b), 'late_ok (BigUint.sub %s %s)' % (ten(b), ten(a)))
if full:
    a = words[-1]
    # S16 is the word after the last return, 'returns.txt' returns in all.
    write('16b', a + ' S16 Count', 'leads (%s tt) (S16 tt)' % a,
          'late_ok (BigUint.sub (match Count tt with bX n _ => n | _ => ten 1%%positive end) %s)' % ten(a))
    open('Halt.v', 'w').write('''From BusyCoq Require Import Individual62 Return436. From Big Require Import ReturnBig Twin.
From Big Require %s P17.
Import TM436 TM436Big.
Theorem halt : halts tm' c0.
Proof.
  apply twin_halts.
%s  exact P17.p.
Qed.
Print Assumptions halt.
''' % (' '.join(names), ''.join('  eapply halts_evstep; [|exact %s.p].\n' % n for n in names)))
    rules.append('P17.vo: End.vo S16.vo\nHalt.vo: Twin.vo P17.vo %s\n' % ' '.join(n + '.vo' for n in names))
    # The count as a word with one token, which the decoder of Word.v can read.
    n = int(open('returns.txt').read())
    f = lambda v: len(v).to_bytes(4, 'big') + v
    open('count.bin', 'wb').write(f(b'') + f(b'') + b'X' + f(n.to_bytes((n.bit_length() + 7) // 8, 'big')) + b'.')
else:
    rules.append('short: %s\n' % ' '.join(n + '.vo' for n in names))
bins = ' '.join(w + '.bin' for w in words)
rules.append('%s: %s.words ;\n%s.vo: Word.vo\n' % (bins, sys.argv[1], '.vo '.join(words)))
open(sys.argv[1] + '.goals', 'w').write(''.join('%d %s.bin\n' % (E[w], w) for w in words))
open(sys.argv[1] + '.mk', 'w').write(''.join(rules))
