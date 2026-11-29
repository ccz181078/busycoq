COQMFFLAGS := -Q . BusyCoq

ALLVFILES := LibTactics.v Helper.v Pigeonhole.v TM.v Compute.v Flip.v Permute.v DirectedCompute.v Subtape.v Enumerate.v \
	Cyclers.v TranslatedCyclers.v BackwardsReasoning.v Bouncers.v Individual.v \
	Eqb.v HashTable.v DHTM.v CTL.v Inductive.v \
	BinaryCounterFull.v BinaryCounter.v UnaryCounter.v Ternary.v BinaryCounter_v2.v \
	BB62.v Individual62.v CTL62.v Inductive62.v TC62.v RWLAcc62.v \
	BB25.v Individual25.v CTL25.v Inductive25.v TC25.v RWLAcc25.v BinaryCounter25.v BinaryCounter25_v2.v \
	BB33.v Individual33.v CTL33.v Inductive33.v TC33.v RWLAcc33.v \
	RWLAcc.v TC.v RRBA.v Enumerate62.v Enumerate25.v Enumerate33.v \
	EnumerateCorrectness.v EnumerateInstance.v EnumerateQueue.v EnumerateTNF.v Enumerate62Proof.v Enumerate25Proof.v Enumerate33Proof.v \
	Longitudinal.v QSymMap.v TMLR.v TMAddOneSymbol.v TMLocalHistory.v SimplTape.v NatMod.v ES_v2.v SeqTape.v UintArith.v SimplPow2.v LongitudinalEx.v BBinf.v BigUint.v RWLAcc_BigUint.v RWLAcc62_BigUint.v ES_v3.v NatMod_v2.v NatMod_v3.v DivModCases.v LongAcc.v LongLoop.v Inductive_inf.v LongN.v InfiniteRect.v LongitudinalHalt.v FastRev.v LongitudinalHalt25.v
	#BB52.v Individual52.v FixedBin.v ShiftOverflow.v ShiftOverflowBins.v Skelet15.v Skelet26.v Skelet33.v Skelet34.v Skelet35.v \
	Skelet10.v Skelet17.v Skelet1.v Finned.v Finned1.v Finned2.v Finned3.v Finned4.v Finned5.v Extraction.v \
	BB33.v Individual33.v BB33_494.v \

BB33_HOLDOUT_VFILES := BB33_400.v BB33_494.v BB33_543.v CTL3x3v1.v CTLCert3x3.v \
	Ind3x3v1.v Ind3x3v2.v LongLoop3x3v1.v Loop4_3x3.v RRBA3x3v1.v RRBA3x3v2.v \
	RWLAcc_3x3.v RWLAcc3x3Haltv1.v Enumerate33Reduction.v Enumerate33Certificates.v \
	BB33HoldoutPairs.v Enumerate33Holdouts.v

all: check #verify skelet1

Makefile.coq: Makefile $(ALLVFILES)
	coq_makefile $(COQMFFLAGS) -o Makefile.coq $(ALLVFILES)

check: Makefile.coq
	$(MAKE) -f Makefile.coq

# Replaying the BB(3,3) enumerator is an opt-in check.
Makefile.bb33: Makefile $(ALLVFILES) $(BB33_HOLDOUT_VFILES)
	coq_makefile $(COQMFFLAGS) -o $@ $(ALLVFILES) $(BB33_HOLDOUT_VFILES)

bb33-holdouts: Makefile.bb33
	$(MAKE) -f Makefile.bb33 Enumerate33Holdouts.vo

%.vo: %.v Makefile.coq

clean::
	if [ -e Makefile.bb33 ]; then $(MAKE) -f Makefile.bb33 cleanall; \
	elif [ -e Makefile.coq ]; then $(MAKE) -f Makefile.coq cleanall; fi
	$(RM) $(wildcard Makefile.coq Makefile.coq.conf Makefile.bb33 Makefile.bb33.conf) extraction.ml extraction.mli skelet1.mli skelet1.ml *.cmi *.cmx *.o verify skelet1 decider Inductive.mli Inductive.ml

#verify: extraction.mli extraction.ml main.ml
#	ocamlopt.opt -o $@ $^

#skelet1: skelet1.mli skelet1.ml skelet1_main.ml
#	ocamlopt -o $@ $^

#extraction.mli extraction.ml: Extraction.vo
#skelet1.mli skelet1.ml: Skelet1.vo

decider:
	ocamlfind ocamlopt -O2 -package coq-core.kernel -linkpkg Inductive.mli Inductive.ml decider.ml -o decider

-include Makefile.coq

.PHONY: build clean decider bb33-holdouts
