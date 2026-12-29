# BusyCoq

This project contains partial proof of [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), BB(2,5) and BB(3,3).

We focus on proving whether each TM of given size halt or not, and we don't care about the step count or sigma score for simplicity.

First, there are some proven correct [deciders](https://wiki.bbchallenge.org/wiki/Decider), that can decide whether a TM halts (or fail to decide). We run deciders to solve most of the TMs.

Then, for the rest of the TMs, we can write individual proof for them. If a TM (up to equivalence) haven't been proven, it becomes a holdout.

The correctness of [TNF enumeration](https://wiki.bbchallenge.org/wiki/Tree_Normal_Form) is proved in Rocq.
For BB(6), [the enumerator](verify/Enumerate62Fast.v) leaves exactly
[16,491 roots](verify/Enumerate62Data.v), **before** individual proofs and equivalences.
[TNF62Full.bb6_from_holdouts](verify/Enumerate62Full.v) reduces the halting
problem to these **subtrees**: each missing transition may be left undefined
or replaced with an ordinary transition. For 108 roots more than one
transition is missing, so deciding the root alone need not suffice.

[Stage 2](verify/BB6Stage2.v) reduces these roots to
[448 holdout subtrees](verify/BB6Holdouts.v) **assuming** that the halting
problem is decided for [three additional machines](verify/BB6Increment.v).
Its theorem is `bb6_from_stage2 : IncrementDecided -> FinalCorrect`.
[Stage 3](verify/BB6Stage3.v) discharges that premise using
[three long halting proofs](verify/BB6Paid.v). The resulting theorem
`bb6_from_stage3 : FinalCorrect` requires only the 448 holdout subtrees.

Including individual proofs, the formal reductions for [BB(2,5)](verify/Enumerate25Holdouts.v)
and [BB(3,3)](verify/Enumerate33Holdouts.v) leave 35 and 4 machines, respectively.

This project is based on [meithecatte/busycoq: Busy Beaver deciders backed by Coq proof](https://github.com/meithecatte/busycoq), a framework of TM definition, simulation and deciders.

## Deciders

This part is relatively stable, and no new decider has been proposed recently.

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

## Individual proofs (about 3000 TMs):

This part is under active development, but the basic definitions are stable.

### Methods

- Proof template (had been used in [BB4](https://www.ams.org/journals/mcom/1983-40-162/S0025-5718-1983-0689479-6/)):

  find a proof of nonhalt with parameters (natural numbers or tape segment) and some verifiable properties of these parameters (rules involving these parameters), and then search for parameters to prove TMs

- Copy and modify existing proofs (lightweight version of proof template)

- Rocq tactics for acceleration:

  `es` for running TM using shift rule

  `ind` for proving linear rules by induction

  see `Example.v` for some examples

- [Rocq framework for generalized longitudinal analysis](https://discord.com/channels/960643023006490684/1344693543788347482/1344703755815485480)

### Cheat Sheet

| Tactic         | Usage                                    |
| -------------- | ---------------------------------------- |
| `es`           | run using shift rule when possible, stop after last used shift rule or solved |
| `follow`       | use given rule to run                    |
| `follow10`     | use given rule to run                    |
| `finish`       | solve `a -->* a`                         |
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

The basic method (`Eqv_v2.v`): two TMs are in the same equivalence class iff they (after state/direction permutation) reach the same configuration and have the same transition table.

A stronger method (mainly in `Eqv_v3.v`) is to do the back-symbol transform on TMs first, then simplify the transition table by removing unreachable transitions using CTL, and use the basic method to check equivalence.
There're also several individual proofs of equivalence.

If any TM in the equivalence class is decided, all TMs in this class are also decided.

If none of TMs in the equivalence class is decided, one TM in this class is selected to be in the holdout list and other TMs in this class are ignored.

## Compile

**All Rocq files are in the `verify` folder.**

Use `make` to compile the framework. (tested on Coq 8.20)

To replay the BB(6) enumeration in `verify`, run `make -jN bb6-holdouts`
with a suitable number of workers in place of `N`. This is an opt-in computation
with 128 independent slices. A run with Coq 8.20.1 and 28 workers took
about 224 CPU hours (8 h 36 min elapsed). The corresponding optional targets
for the other two reductions are `bb25-holdouts` and `bb33-holdouts`.

For BB(6) stage 2, use `ulimit -s unlimited` and `make -jN bb6-stage2` in
`verify`. This builds stage 1 if needed and reuses its compiled files otherwise.
Allow about 82 additional CPU hours; a single job can use over 15 GiB of RAM.
Choose the number of jobs accordingly. For stage 3, use `make -jN bb6-stage3`
with the same stack setting. This reuses stage 2 and adds about 23 CPU hours,
including one job of about 16 hours. None of the three stages runs under
the default `make` target.

