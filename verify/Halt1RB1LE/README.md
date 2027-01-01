# 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB--- halts

    python3 check.py WORK

proves `halts (TM_from_str "1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---") TM.c0` in `WORK/Halts.v`. `python3 check.py --help` lists the options.

**Idea.** The tape is a word read from left to right by a chain of counters. A round is one pass over the word, and it turns one word into the next.
The machine halts in round 2,773, when the word has billions of letters. `tapes.cpp` (not trusted) saves the tape at 95 of the rounds.
For each pair of neighbouring tapes `a`, `b`, Coq computes `run n a b = true`: the program makes `n` rounds from `a`, many letters at a time, and compares the result with `b`.
`run_ok` says that the machine then goes from `tape_of a` to `tape_of b`, and `halt_tape` does the same for the last round. A wrong tape only makes a check fail.

| files | |
|---|---|
| `El` `RowTree` `Prog` `Tape` | the program (`run`) |
| `Mach` `Words` | what the machine does on a single counter, block or run |
| `RowPoly` `RowTreeOk` `RowStep` `RowRead` `RowOk` `Rows` | a row of counters reads many letters at once |
| `Rep` `Small` `Small2` `Letters` `Table` `Loop` `Chain` `Blank` `TapeOk` | whole rounds: `run_ok` |
| `HaltEl` `HaltTape` | the round that halts: `halt_tape` |
| `check.py` `tapes.cpp` | make the tapes, run the checks, write the final theorem |

**Needs.** Coq 8.20 with the opam package `coq-native`, g++, 4 cores, 16 GB of memory (and 4 GB or more of swap for the last file), 60 GB of disk.
Without `coq-native`, Coq quietly uses `vm_compute`, which is about 5 times slower; `check.py` tests for it.

**Time.** The tapes take 1.5 hours (4 cores), the checks about 23 core-hours. Four machines with 16 GB did everything in about 5 hours (`--part I/N`);
one such machine should need 12 to 20 hours, because only one or two of the large checks fit in memory at once. `--upto 512` is a test of 2 minutes.

**Trust.** `Print Assumptions` lists only the Uint63, PArray and PrimString primitives and their specifications. The checks use `native_cast_no_check`, so the
OCaml compiler is trusted as well.

**AI assistance.** This proof, the programs and the checks were made with the help of Claude (Anthropic).
