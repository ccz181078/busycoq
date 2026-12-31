# 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB halts

This machine is the table of `Return436.v` started in state F, mirrored. Its run is much longer: the pass
that halts comes after a number of returns with 18,559 digits (`returns.txt`), where the machine of
`Return436.v` needs 380 digits. The rules are the ones of `Return436.v`; only the evaluation is new.

- `BigN.v`: comparisons, parity and division by small numbers for `BigUint.v`.
- `ReturnBig.v`: the evaluator of `Return436.v` on these numbers, proved equal to it step by step. A second set of
  plans does fewer passes over long numbers.
- `Late.v`: a part of the run, from one word to another. `End.v`: the last pass, 1,435,876 moves.
- `Twin.v`: from a halt of `Return436.v`'s table on this machine's seed to a halt of this machine.
- `Again.v`: the halt of `Return436.v` once more, as a quick test of the evaluator.
- `parts.py`: writes the 20 parts `P1.v` to `P16b.v` and the final `Halt.v`. `P17.v` is the last pass.
- `words.cpp`: finds the words between the parts (`S1` to `S16`). `enc.py` and `Word.v` load them into Coq.

The words and the numbers of returns are not trusted: every part checks its last word, and the final
theorem mentions neither. The axioms are the specifications of the primitive integers and strings.

## Running it

This needs Coq 8.20 with its native compiler, g++ with GMP, and Python 3 with NumPy.
Without the native compiler (`coqc -config` must not say `COQ_NATIVE_COMPILER_DEFAULT=no`) the parts are far too slow. In this directory:

| Command | What it checks | Time |
| --- | --- | --- |
| `make -jN quick` | `Again.v`: the halt of `Return436.v` | 10 seconds |
| `make -jN short` | search, words and parts for the first 10^300 returns | 10 seconds |
| `make -jN` | everything: `halt : halts tm' c0` in `Halt.v` | see below |

The first command also compiles what is needed of BusyCoq, about 5 minutes, nearly all for the halt in `Return436.v`.
The full proof first searches for the words (one core, about 12 hours; `make words` does only this), then
checks the parts: 25.7 core-hours, 35 to 113 minutes and 3 to 5 GB of memory each, more while a part starts.
With 16 GB, use `-j3`. All files together take about 25 GB of disk. After an interruption, `make` goes on from
the last finished part, and the search from its last saved state.
