# make quick       the halt of Return436.v by this evaluator (seconds, after the library)
# make short       words and parts for the first 10^300 returns (seconds)
# make -jN words   all words (about 12 hours of one core)
# make -jN         the whole proof (about 26 core-hours more, up to 5 GB for each job)
# Every target continues where an earlier run was stopped.
SHELL := /bin/bash
COQC ?= coqc
FLAGS := -w -deprecated-native-compiler-option -Q .. BusyCoq -Q . Big
LIB := $(addprefix ../,$(addsuffix .v,LibTactics Helper Pigeonhole TM Compute Flip Permute Enumerate Eqb \
	HashTable FastRev Individual BB62 Individual62 Longitudinal RWLAcc RWLAcc62 BigUint ES_v3 Return436))
OWN := BigN.v ReturnBig.v Late.v End.v Word.v Twin.v Again.v

.PHONY: all quick short words
.SECONDARY:
.DELETE_ON_ERROR:
all: Halt.vo
quick: Again.vo
words: full.words

%.vo: %.v
	ulimit -s unlimited && $(COQC) $(FLAGS) -native-compiler ondemand $<
%.v: %.bin enc.py
	python3 enc.py $< $*
Count.v: count.bin enc.py
	python3 enc.py $< Count
Count.vo S16.vo: Word.vo

search: words.cpp
	g++ -O3 -march=native -o $@ $< -lgmp -lpthread
# The search saves its state every ten minutes and starts again from there.
full.words: search full.mk
	GOALS=full.goals ./search twin full.ck 1000000
	touch $@
short.words: search short.mk
	GOALS=short.goals ./search twin short.ck 1000 302
	touch $@
S16.bin: full.words
	cp full.ck.final $@

%.mk: parts.py returns.txt
	python3 parts.py $*
count.bin Halt.v: full.mk ;
deps.d: $(LIB) $(OWN)
	coqdep $(FLAGS) $^ > $@
include deps.d full.mk short.mk
