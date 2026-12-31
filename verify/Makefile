COQMFFLAGS := -Q . BusyCoq

ALLVFILES := LibTactics.v Helper.v Pigeonhole.v TM.v Compute.v Flip.v Permute.v DirectedCompute.v Subtape.v Enumerate.v \
	Cyclers.v TranslatedCyclers.v BackwardsReasoning.v Bouncers.v Individual.v \
	Eqb.v HashTable.v DHTM.v CTL.v Inductive.v \
	BinaryCounterFull.v BinaryCounter.v UnaryCounter.v Ternary.v BinaryCounter_v2.v \
	BB62.v Individual62.v CTL62.v Inductive62.v TC62.v RWLAcc62.v \
	BB72.v Individual72.v CTL72.v TC72.v \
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

BB25_HOLDOUT_VFILES := BC_2x5.v BEC_2x5.v BMO3.v BTC_2x5.v Bouncer2x5v1.v CEC_2x5.v \
	CTL2x5v1.v CTLCert2x5.v FAR2x5v1.v Fractal2x5v3.v Fractal_2x5.v Fractalv2_2x5.v \
	Ind2x5v1.v Ind2x5v2.v LA2x5Halts.v LA2x5Haltsv2.v LA2x5_4.v LongAcc2x5v1.v \
	Loop4ExpList_2x5.v Loop4Mono_2x5.v Loop4_2x5.v RRBA2x5Haltv1.v RRBA2x5v1.v \
	RRBA2x5v2.v RWLAcc2x5.v RWLAcc2x5Haltv1.v SOBC_2x5.v SOC2x5v1.v SOC2x5v2.v \
	SOCSS_2x5.v SOMDC2x5v1.v SOMDC2x5v2.v SRec_2x5.v Sk17_2x5.v TC2x5v1.v \
	UBRRBA2x5Haltv1.v _1RB0LB2LA4LB3LA_2LAHHH3RA4RB2RB.v BB25FAR.v BB25Line36.v BB25TrinaryFast.v \
	Enumerate25Reduction.v Enumerate25Certificates.v Enumerate25Holdouts.v

BB6_HOLDOUT_VFILES := Enumerate62Fast.v Enumerate62Data.v \
	$(sort $(wildcard Enumerate62Parts/Slice*.v)) Enumerate62Full.v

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

# Likewise for BB(2,5), which also replays long halting computations.
Makefile.bb25: Makefile $(ALLVFILES) $(BB25_HOLDOUT_VFILES)
	coq_makefile $(COQMFFLAGS) -o $@ $(ALLVFILES) $(BB25_HOLDOUT_VFILES)

bb25-holdouts: Makefile.bb25
	$(MAKE) -f Makefile.bb25 Enumerate25Holdouts.vo

# The 128 independent BB(6) slices use short imports within BusyCoq.
Makefile.bb6: Makefile $(ALLVFILES) $(BB6_HOLDOUT_VFILES)
	coq_makefile -R . BusyCoq -o $@ $(ALLVFILES) $(BB6_HOLDOUT_VFILES)

bb6-holdouts: Makefile.bb6
	$(MAKE) -f Makefile.bb6 Enumerate62Full.vo

# Opt-in: individual proofs and equivalences on top of the enumeration.
bb6-stage2:
	$(MAKE) -f BB6Stage2.mk BB6Stage2.vo

# Also discharge the expensive assumptions of stage 2.
bb6-stage3:
	$(MAKE) -f BB6Stage2.mk BB6Stage3.vo

%.vo: %.v Makefile.coq

clean::
	for f in $(wildcard Makefile.coq Makefile.bb33 Makefile.bb25 Makefile.bb6); do $(MAKE) -f $$f cleanall || exit; done
	$(RM) $(wildcard Makefile.coq Makefile.coq.conf Makefile.bb33 Makefile.bb33.conf Makefile.bb25 Makefile.bb25.conf Makefile.bb6 Makefile.bb6.conf) extraction.ml extraction.mli skelet1.mli skelet1.ml *.cmi *.cmx *.o verify skelet1 decider Inductive.mli Inductive.ml

#verify: extraction.mli extraction.ml main.ml
#	ocamlopt.opt -o $@ $^

#skelet1: skelet1.mli skelet1.ml skelet1_main.ml
#	ocamlopt -o $@ $^

#extraction.mli extraction.ml: Extraction.vo
#skelet1.mli skelet1.ml: Skelet1.vo

decider:
	ocamlfind ocamlopt -O2 -package coq-core.kernel -linkpkg Inductive.mli Inductive.ml decider.ml -o decider

-include Makefile.coq

.PHONY: build clean decider bb33-holdouts bb25-holdouts bb6-holdouts bb6-stage2 bb6-stage3
