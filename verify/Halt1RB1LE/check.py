#!/usr/bin/env python3
"""Proves that 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB--- halts: python3 check.py WORK [options]

WORK is a folder with 60 GB free (the tapes are large). The script compiles the framework and this folder, makes the saved tapes (tapes.cpp), lets Coq check every
stretch from one tape to the next (P*.v) and the halt (Last.v), and compiles the final theorem WORK/Halts.v. Started again, it goes on where it
stopped. It needs Coq 8.20 with native_compute (opam: coq-native, ocamlfind), g++ and 16 GB of memory; for the last file, 20 GB with swap.

  --mem GB      memory for the checks that run at once (default: 70% of it)
  --jobs N      at most N checks at once (default: one for each core but one)
  --part I/N    only every N-th stretch, from the I-th (0, 1, ...), and no final theorem: for N machines, with the repository and WORK at the same paths (Coq puts them in the .vo files). Then copy all P*.v, P*.vo into one WORK.
  --tapes DIR   take the tapes R.bin from DIR, do not make them
  --upto R      stop at the tape of round R (a test)

A file WORK/stop makes it end once the running checks are done. All in all about 25 core-hours, see README.md.
"""
import argparse, atexit, glob, os, resource, shutil, subprocess, sys, time

# the last is the round that halts; the cuts only share out the work
ROUNDS = [*range(0, 1792, 32), *range(1792, 2048, 64)] + [int(r) for r in '''2048 2123 2167 2219 2263 2299 2357 2387 2435 2463 2487 2511 2531 2543 2575 2591 2597 2615 2629 2639 2647 2667 2671 2687 2697 2711 2727 2731 2735
2741 2751 2757 2759 2760 2773'''.split()]
LIBS = 'El Mach Words RowPoly RowTree RowTreeOk RowStep RowRead RowOk Rows Prog Rep Small Small2 Letters Table Loop Chain Tape Blank TapeOk HaltEl HaltTape'
HERE = os.path.dirname(os.path.abspath(__file__)); VERIFY = os.path.dirname(HERE)
ram = os.sysconf('SC_PAGE_SIZE') * os.sysconf('SC_PHYS_PAGES') / 1e9
p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
p.add_argument('work'); p.add_argument('--mem', type=float, default=0.7 * ram); p.add_argument('--jobs', type=int, default=max(1, os.cpu_count() - 1))
p.add_argument('--part', default='0/1'); p.add_argument('--tapes'); p.add_argument('--upto', type=int, default=ROUNDS[-1])
o = p.parse_args()
WORK = os.path.abspath(o.work); os.makedirs(WORK + '/bin', exist_ok=True); BIN = os.path.abspath(o.tapes) if o.tapes else WORK + '/bin'
rounds = [r for r in ROUNDS if r <= o.upto]; I, N = map(int, o.part.split('/'))
parts = list(zip(rounds, rounds[1:]))[I::N]; whole = N == 1 and o.upto >= ROUNDS[-1]
resource.setrlimit(resource.RLIMIT_STACK, (resource.getrlimit(resource.RLIMIT_STACK)[1],) * 2)

def say(s): print(time.strftime('%H:%M:%S ') + s, flush=True)
def die(s): say(s); sys.exit(1)
def coqc(f, native=False, **kw):
    kw.setdefault('stderr', open(WORK + '/coq.log', 'a'))  # Coq warns each time that this folder is inside the framework's
    return subprocess.Popen(['coqc', '-w', '-all', '-noglob', '-native-compiler', 'ondemand' if native else 'no', '-Q', VERIFY, 'BusyCoq',
                             '-Q', HERE, 'Halt1RB1LE', '-R', WORK, '', f], cwd=os.path.dirname(f), **kw)
def compile(f, **kw):
    """f.v to f.vo, unless it is there; a file that fails leaves nothing behind."""
    if os.path.exists(f + '.vo'): return
    if coqc(f + '.v', **kw).wait():
        if os.path.exists(f + '.vo'): os.remove(f + '.vo')
        die(f + '.v FAILED, see coq.log')
def write(f, s):
    with open(f, 'w') as h: h.write(s)

# without the opam package coq-native, Coq quietly uses vm_compute, which is much slower
write(WORK + '/Test.v', 'Lemma a : 1 + 1 = 2. Proof. native_cast_no_check (eq_refl 2). Qed.\n')
if b'Evaluation done' not in subprocess.run(['coqc', '-d', 'native-compiler', '-native-compiler', 'ondemand', WORK + '/Test.v'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout:
    die('this Coq has no native_compute: opam install coq-native')
# the framework, this folder, the tape program
if subprocess.call('make Makefile.coq >/dev/null && make -f Makefile.coq Individual62.vo >/dev/null 2>&1', shell=True, cwd=VERIFY): die('framework FAILED')
for x in LIBS.split(): compile(HERE + '/' + x)
if subprocess.call(['g++', '-O3', '-march=native', '-pthread', '-o', WORK + '/tapes', HERE + '/tapes.cpp']): die('tapes.cpp FAILED')
say('compiled')
missing = [r for r in rounds if not os.path.exists('%s/W%d.vo' % (WORK, r)) and not os.path.exists('%s/%d.bin' % (BIN, r))]
maker = None
if missing and not o.tapes:
    maker = subprocess.Popen([WORK + '/tapes', 'run', WORK + '/bin', '32'] + [str(r) for r in rounds], stdout=open(WORK + '/tapes.log', 'a'))
    atexit.register(maker.kill)

def tape(r):
    """W<r>.vo, and W<r>_<i>.vo with the long strings; each string is compiled alone to save memory"""
    w = '%s/W%d' % (WORK, r)
    if os.path.exists(w + '.vo'): return
    if subprocess.call([WORK + '/tapes', 'coq', '%s/%d.bin' % (BIN, r), w]): die('tape %d FAILED' % r)
    names = sorted(x[:-2] for x in glob.glob(w + '_*.v'))
    for i in range(0, len(names), 4):
        for x, q in [(x, coqc(x + '.v')) for x in names[i:i + 4]]:
            if q.wait(): die(x + '.v FAILED')
            os.remove(x + '.v')
    compile(w)

def ready(r): return os.path.exists('%s/W%d.vo' % (WORK, r)) or os.path.exists('%s/%d.bin' % (BIN, r))
def need(r):
    """memory (GB) for a stretch that ends at the tape of round r: 2.5 GB and 10 times the file, most of it for ocamlopt"""
    b = '%s/%d.bin' % (BIN, r)
    return 2.5 + 1e-8 * os.path.getsize(b)

running = {}; failed = []; loaded = set()
def done(a): return os.path.exists('%s/P%d.vo' % (WORK, a))
def tidy(a, q, tmp):
    """Once the compiled code is loaded, the rest of what the native compiler wrote (several GB) can go."""
    if a in loaded: return
    try: maps = open('/proc/%d/maps' % q.pid).read()
    except OSError: return
    if tmp not in maps: return
    loaded.add(a)
    for d, _, fs in os.walk(tmp):
        for f in fs:
            if not f.endswith('.cmxs'): os.remove(d + '/' + f)
while True:
    for a, (q, b, t, tmp, m) in list(running.items()):
        if q.poll() is None: tidy(a, q, tmp); continue
        del running[a]; shutil.rmtree(tmp, ignore_errors=True)
        if q.returncode or not done(a):
            failed.append(a); say('rounds %d to %d FAILED, see P%d.log' % (a, b, a))
            if done(a): os.remove('%s/P%d.vo' % (WORK, a))
        else: say('rounds %d to %d: true, %d s (%d of %d)' % (a, b, time.time() - t, sum(done(x) for x, _ in parts), len(parts)))
    todo = [x for x in parts if not done(x[0]) and x[0] not in running and x[0] not in failed]
    if os.path.exists(WORK + '/stop'): todo = []
    if not todo and not running: break
    started = False
    # ocamlopt needs several GB for a large stretch: no new one before the last is compiled
    if len(running) < o.jobs and all(a in loaded or x[4] < 3 for a, x in running.items()):
        used = sum(x[4] for x in running.values())
        for a, b in reversed(todo):
            if not (ready(a) and ready(b)) or running and (used + need(b) > o.mem or shutil.disk_usage(WORK).free < 8e9): continue
            m = need(b); tape(a); tape(b); tmp = '%s/tmp%d' % (WORK, a); shutil.rmtree(tmp, ignore_errors=True); os.makedirs(tmp)
            write('%s/P%d.v' % (WORK, a), 'From Halt1RB1LE Require Import Tape. Require W%d W%d.\nLemma r : run %d W%d.t W%d.t = true. Proof. native_cast_no_check (eq_refl true). Qed.\n' % (a, b, b - a, a, b))
            running[a] = coqc('%s/P%d.v' % (WORK, a), True, env=dict(os.environ, TMPDIR=tmp), stdout=open('%s/P%d.log' % (WORK, a), 'w'), stderr=subprocess.STDOUT), b, time.time(), tmp, m
            started = True; break
    if maker and maker.poll() and not any(ready(a) and ready(b) for a, b in todo) and not running: die('tapes FAILED, see tapes.log')
    if not started: time.sleep(3)
if failed: die('FAILED: %s' % failed)
if os.path.exists(WORK + '/stop'): die('stopped')
if not whole: say('all stretches asked for are true'); sys.exit(0)

# the halt, and everything together
for r in rounds: tape(r)
write(WORK + '/Last.v', 'From Halt1RB1LE Require Import Tape HaltTape. Require W%d.\nLemma r : halt 1 W%d.t = true. Proof. native_cast_no_check (eq_refl true). Qed.\n' % (rounds[-1], rounds[-1]))
compile(WORK + '/Last', native=True); say('the halt: true')
write(WORK + '/Halts.v', '''From Coq Require Import String List. From BusyCoq Require Import Individual62. From Halt1RB1LE Require Import Tape TapeOk HaltEl HaltTape Blank Words Mach.
Require Last %s.
Lemma st n a b : run n a b = true -> HC (tape_of b) -> HC (tape_of a). Proof. intros h k. exact (Rch_h _ _ (run_ok n a b h) k). Qed.
Theorem halts_from_blank : halts (TM_from_str "1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---"%%string) TM.c0.
Proof.
  change (halts tm TM.c0). apply blank_halts. change (HC (tape_of W0.t)). pose proof (halt_tape _ _ Last.r) as h.
%s  exact h.
Qed.
Check halts_from_blank.
Print Assumptions halts_from_blank.
''' % (' '.join(['W%d' % r for r in rounds] + ['P%d' % a for a, _ in parts]), ''.join('  apply (st _ _ _ P%d.r) in h.\n' % a for a, _ in reversed(parts))))
compile(WORK + '/Halts'); say('Coq accepts halts_from_blank')
