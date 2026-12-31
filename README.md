# BusyCoq

BusyCoq formalizes reductions of the halting problem for [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)),
BB(2,5) and BB(3,3) to short lists of remaining cases, called *holdouts*.
We focus on whether each machine halts on the blank tape, not on its running time or sigma score.

Verified [deciders](https://wiki.bbchallenge.org/wiki/Decider) settle most machines.
We use individual proofs and equivalences to reduce the remaining lists.
Each [holdout theorem](#checking-the-holdout-lists) proves that deciding the listed cases
suffices to decide every machine of that size. It does not decide the holdouts themselves.

The correctness of [TNF enumeration](https://wiki.bbchallenge.org/wiki/Tree_Normal_Form) is proved in Rocq.
For BB(6), [the enumerator](verify/Enumerate62Fast.v) leaves exactly
[16,491 roots](verify/Enumerate62Data.v), **before** individual proofs and equivalences.
[TNF62Full.bb6_from_holdouts](verify/Enumerate62Full.v) reduces the halting
problem to these **subtrees**: each missing transition may be left undefined
or replaced with an ordinary transition. For 108 roots more than one
transition is missing, so deciding the root alone need not suffice.

[Stage 2](verify/BB6Stage2.v) reduces these roots to
[437 holdout subtrees](verify/BB6Holdouts.v) **assuming** that the halting
problem is decided for [six additional machines](verify/BB6Increment.v).
Its theorem is `bb6_from_stage2 : IncrementDecided -> FinalCorrect`.
[Stage 3](verify/BB6Stage3.v) discharges that premise using
[six long halting proofs](verify/BB6Paid.v). The resulting theorem
`bb6_from_stage3 : FinalCorrect` requires only the 437 holdout subtrees.

Including individual proofs, the formal reductions for [BB(2,5)](verify/Enumerate25Holdouts.v)
and [BB(3,3)](verify/Enumerate33Holdouts.v) leave 35 and 4 machines, respectively.

This project is based on [meithecatte/busycoq: Busy Beaver deciders backed by Coq proof](https://github.com/meithecatte/busycoq), a framework of TM definition, simulation and deciders.

## Deciders

### Inductive deciders

- [translated cycler](https://discord.com/channels/960643023006490684/1028753852238925834/1329879463751847946), O(tape size) memory and near-linear time in practice

  implemented in `TC.v`

- Inductive (see some sections of [Inductive_Proof_System](https://wiki.bbchallenge.org/wiki/Inductive_Proof_System))

  use "Tape Compression" method "Nested Repeater" by default

  also support "Fixed Length Repeater" and "Others" (requires some hints from human)

  use "Find New Rule by Specializing Known Rules" to find rules for acceleration (rules can be nested)

  this method decided "Finned", "helix", some of [bell eats counters](https://wiki.bbchallenge.org/wiki/Bell_eats_counter) and some of [sync bouncer counters](https://wiki.bbchallenge.org/wiki/Sync_bouncer_counter)

  implemented in `Inductive.v`

  it can be extracted to native executable `./decider` by `make && make decider`

- [RWLAcc](https://discord.com/channels/960643023006490684/1239205785913790465/1333106708117196941)

  see also some sections of [Inductive_Proof_System](https://wiki.bbchallenge.org/wiki/Inductive_Proof_System):

  use "Tape Compression" method "Macro Machine"

  use "Find New Rule by Generalizing Known Rules" to find rules for acceleration (hardcoded two layers, for shift rule and bouncer rule)

  it has a low overhead when no acceleration is found

  implemented in `RWLAcc.v`

- Recursive record-breaking analysis (RRBA)

  see also section "Recursive Record-Breaking Analysis" of [Inductive_Proof_System](https://wiki.bbchallenge.org/wiki/Inductive_Proof_System):

  use "Find New Rule by Generalizing Known Rules" to find rules for acceleration (hardcoded two layers)

  this method decided "shift-recursive" (including "counter balanced", "counter inverting" that were decided by MITMWFAR), and [sync bi-counter](https://wiki.bbchallenge.org/wiki/Sync_bi-counter) (like Skelet10)

  implemented in `RRBA.v`

- UBRRBA

  similar to RRBA, but work on “Macro Machine”, only track record-breaking in one direction, and doesn't use any acceleration except shift rule and memoization

  only for halting

  implemented in `Inductive.v`

- LongAcc

  implemented in `LongAcc.v`

- LongLoop

  implemented in `LongLoop.v`

### CTL deciders: 

see also [CTL](https://wiki.bbchallenge.org/wiki/Closed_Tape_Language_(CTL)) section "regular CTL"

- n-gram cps with fixed length or k-LRU history
- RWL_mod
- CPS_LRU
- RNGS_mod
- constructed dfa from other sources

implemented in `CTL.v`

there're two variants of CTL:

- `MitM_CTL`: use dfa generator for two sides
- `FAR`: use dfa generator for one side, and derive an nfa from the dfa for the other side

## Individual proofs

See [`Example.v`](verify/Example.v) for short proofs using shift rules and induction.
Other approaches include [parameterized proof templates](https://www.ams.org/journals/mcom/1983-40-162/S0025-5718-1983-0689479-6/)
and [generalized longitudinal analysis](https://discord.com/channels/960643023006490684/1344693543788347482/1344703755815485480).

### Cheat Sheet

| Tactic         | Usage                                    |
| -------------- | ---------------------------------------- |
| `es`           | run using shift rule when possible, stop after last used shift rule or solved |
| `es'` from [`ES_v3`](verify/ES_v3.v) | solve BB(6) goals such as `sideRLs` by symbolic execution; e.g. `es' a b & r` for natural numbers `a`, `b` and tape side `r` |
| [`flia`](verify/Helper.v) | repeatedly try `lia`, falling back to `f_equal` to expose arithmetic subgoals |
| [`native_check_eq`](verify/Helper.v) | prove a computational equality by native conversion at `Qed`, without evaluating it twice |
| `follow`       | use given rule to run                    |
| `follow10`     | use given rule to run                    |
| `finish`       | close a zero-step `-->*` or a one-step `-->+` goal |
| `step1`        | run one step                             |
| `er`           | run multiple steps                       |
| `sr`           | use shift rule                           |
| `ind`          | prove rule by induction                  |
| `simpl_rotate` | move repeaters towards the edge of the tape |
| `simpl_tape`   | simplify tape                            |
| `solve_init`   | solve `c0 -->* a` in 1000000 steps       |
| `mid`          | run to specific configuration            |
| `mid10`        | run to specific configuration            |

| Lemma                           | Usage                         |
| ------------------------------- | ----------------------------- |
| `progress_nonhalt_simple`       | prove nonhalt                 |
| `progress_nonhalt_cond`         | prove nonhalt by invariant    |
| `sigma_score_unbounded_nonhalt` | prove nonhalt by score        |
| `multistep_nonhalt`             | run before nonhalt            |
| `halted_halts`                  | prove halt                    |
| `halts_evstep`                  | run before halt               |
| `sideRLs_trans`                 | [<br />[                      |
| `segRLs_trans`                  | □<br />□                      |
| `segRLs_sideRLs_concat`         | □[                            |
| `segRLs_concat`                 | □□                            |
| `sideRLs_concat`                | ][                            |
| `lpow_add`                      | `a^^(b+c) = a^^b ++ a^^c`     |
| `Str_app_assoc`                 | `(a ++ b) *> c = a *> b *> c` |
| `lpow_mul`                      | `a^^(b*c) = (a^^c)^^b`        |

## Equivalence classes

An equivalence proof lets us transfer a halting or non-halting result between
two machines. For BB(6), a holdout represents a [whole subtree](verify/Enumerate62Proof.v).
To replace one subtree by another, we must show that deciding every machine
in the retained subtree suffices to decide every machine in the omitted one.
Equivalence of the two roots alone need not suffice.

## Compile

Run `make` in [`verify/`](verify/) to build the framework (tested with Coq 8.20).
The default target does not check the holdout lists.

### Checking the holdout lists

From the repository root, run `cd verify` and `ulimit -s unlimited` in the same
shell. Then choose a target below, replacing `N` with the number of parallel jobs.
Each target builds its prerequisites and reuses existing compiled files.

| Size | Command | Theorem | Remaining cases |
| --- | --- | --- | --- |
| BB(6) | `make -jN bb6-stage3` | [`bb6_from_stage3`](verify/BB6Stage3.v) | [437 subtrees](verify/BB6Holdouts.v) |
| BB(2,5) | `make -jN bb25-holdouts` | [`bb25_from_34_holdouts`](verify/Enumerate25Holdouts.v) | 34 machines |
| BB(3,3) | `make -jN bb33-holdouts` | [`bb33_from_four_holdouts`](verify/Enumerate33Holdouts.v) | 4 machines |

For BB(6), you can also stop at either intermediate stage:

- `make -jN bb6-holdouts` checks the TNF enumeration only (16,491 roots).
  Its 128 independent slices took about 224 CPU hours on Coq 8.20.1
  (8 h 36 min elapsed with 28 workers).
- `make -jN bb6-stage2` adds individual proofs and equivalences but leaves
  six expensive halting proofs as a premise. Allow about 82 additional
  CPU hours. A single job can use over 15 GiB of RAM.

Stage 3 added about 447 CPU hours in our tests, including one job of about
16 hours. With OCaml Flambda the 16 slices of
[#163](verify/M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC/Halt.v) took about
36 CPU hours. The two proofs from #60 added about 388 CPU hours:
132 slices for [Lopsided Camper](verify/LopsidedCamper/Final.v) and
313 for [the other machine](verify/Halt_1RB0LF_1RC1RA/Final.v).
The main batch for #60 took about 18 hours with 22 workers. Other builds may take longer.

## Contributing

Please simplify proofs before submitting them. Reuse existing lemmas and
tactics, and share the common argument when several machines follow the same
rules. For large computations, prefer a small verified checker or generator
to a long execution trace. Include the command you used to check the proof
and, for expensive builds, the approximate time and peak memory.

