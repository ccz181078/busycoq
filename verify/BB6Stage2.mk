# Compile only the dependency closure of the requested BB(6) stage.
COQC ?= coqc
COQDEP ?= coqdep
SOURCES := $(wildcard [A-Za-z_]*.v CounterClass1/*.v BigInt/*.v Enumerate62Parts/Slice*.v)
SOURCES += $(wildcard M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC/*.v)
SOURCES += $(wildcard Halt_1RB0LF_1RC1RA/*.v LopsidedCamper/*.v)
.DEFAULT_GOAL := BB6Stage2.vo
.DELETE_ON_ERROR:

.bb6-stage2.d: BB6Stage2.mk $(SOURCES)
	$(COQDEP) -R . BusyCoq -Q BigInt BigInt $(SOURCES) > $@
include .bb6-stage2.d

# Stage 1 uses short imports. Only the non-computational joins omit native code.
MAP := -Q . BusyCoq
Enumerate62Fast.vo Enumerate62Data.vo Enumerate62Full.vo: private MAP := -R . BusyCoq
Enumerate62Parts/%.vo: private MAP := -R . BusyCoq
NATIVE := yes
BB6Increment.vo BB6Holdouts.vo S2Expanded.vo BB6Stage2.vo BB6Paid.vo BB6Stage3.vo: private NATIVE := no
BB6Part%.vo: private NATIVE := no

%.vo: %.v
	$(COQC) -q $(MAP) -Q BigInt BigInt -w -deprecated-native-compiler-option -native-compiler $(NATIVE) $<
