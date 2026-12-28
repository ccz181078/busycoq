From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import S2Expanded BB6Increment.
From BusyCoq Require BECv1_6x2_solved BECv8 BGASv2 BLECv1 BLECv3 BLECv4.
From BusyCoq Require Bouncer_v3 CPS_LRU_v2 CPS_LRU_v3 CPS_LRU_v4 CSv1 CTLCertv1.
From BusyCoq Require CTLv1 CTLv2_Part01 CTLv2_Part02 CTLv2_Part03 CTLv2_Part08 CTLv2_Part09.
From BusyCoq Require CTLv2_Part10_nonhalt585 CTLv2_Tail CounterClass1.CounterClass1 CounterClass2v4 CubicCupHalt_halt1 CubicMachines_TM1.
From BusyCoq Require Eqv EqvJoin01 EqvJoin02 EqvJoin03 EqvJoin04 Eqv_CSv1.
From BusyCoq Require Eqv_DoublingShort Eqv_Misc Eqv_Misc_v2 Eqv_RegularPairs Eqv_WordPairs Eqv_v2.
From BusyCoq Require Eqv_v3 FARv1_Part01 FARv2 FARv3 FARv4 FIB.
From BusyCoq Require FIBv5 Fast14 Fast28 FractalBEC FractalType1v1_6x2_solved FractalType1v2.
From BusyCoq Require FractalType1v3 FractalType1v5 FractalType5v1 HLv2_Part01 HLv2_Part02 IndBECv1.
From BusyCoq Require IndBGAS_Part01 IndBGAS_Part02 IndSBCv1 Indv1 Indv3_Part01 Indv3_Part02.
From BusyCoq Require Indv3_Part03 Indv3_Part04 Indv3_Part05 Indv5_Only_nonhalt45 Indv5_Only_nonhalt46 Indv5_Part01.
From BusyCoq Require Indv5_Part02 Indv6 Indv7 LongAccHaltv1_Part01_tm12_tm13 LongAccv1_Part01_tm1 LongAccv1_Part02_tm28_tm28.
From BusyCoq Require LongAccv1_Part02_tm30 LongLoopv1 LongLoopv2 LongLoopv3_Short Loop3v2 Loop4Mono.
From BusyCoq Require Loop4Mono_v6 Loop4v1 M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH M_1RB1LA_1LA1RC_1RD0RB_1LE1LD_HHH1LF_1RA0LF M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA.
From BusyCoq Require M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF NG_v1_Part01 NG_v1_Part02 NG_v1_Part03 NG_v1_Part04 PR96_104Shared.
From BusyCoq Require PR_ChaoticBell4 PR_LongTranslatedCycler_2 PR_SOBC RRBAHaltv1_Short RRBAv10 RRBAv1_Part01.
From BusyCoq Require RRBAv3 RRBAv4 RRBAv5 RRBAv9 RWLAccHaltv1 RWLAccHaltv2_First.
From BusyCoq Require RWLAccHaltv3_Part01 RWLAccHaltv3_Part02 RWLAccHaltv3_Part03 RWLAccHaltv3_Part04 RWLAccHaltv4_Part01 RWLAccHaltv5.
From BusyCoq Require RWLAccHaltv6 RWLAccHaltv7_Part01_tm29 RWLAccHaltv7_Part01_tm3 RWLAccHaltv7_Part01_tm43 RWLAccHaltv7_Part02_tm32 RWLAccHaltv8_Part01_tm2.
From BusyCoq Require RWLAcc_v1 RWLAcc_v2_Part01 RWL_mod_v2 RWL_mod_v3 RWL_mod_v4 RWL_mod_v5_First.
From BusyCoq Require RWL_mod_v5_Part03 RWL_mod_v5_Part04 SBCv1_6x2_solved SBCv2 SBCv2_6x2_solved SBCv3.
From BusyCoq Require SBCv4 SBCv5 SBCv6 SBCv7 SBCv8 SOBCv12.
From BusyCoq Require SOBCv2 SOBCv3 SOBCv4 SOBCv8 SOBLv1 SOCMisc.
From BusyCoq Require SOCSS SOCSSv3 SOC_2_3_v1 SOC_2_3_v2 SOC_2_3_v4 SOC_2_4_v4.
From BusyCoq Require SOC_2_5_v2 SOC_3_3_v1 SOC_3_6_v1 SOCv1_6x2_solved SOCv2_6x2_solved SOMDC_Class1.
From BusyCoq Require Sk17 Sk1Machines_TM94 Sk1Machines_v2 Stack15 TCv1_Part01 UBRRBAHaltv1.
From BusyCoq Require UBRRBAHaltv2.

Local Infix ":::" := S2Core.add (at level 60, right associativity).

Lemma part127
    (k8541 : Known (TM_from_str (List.nth 15 block047 ""))) : Covers (List.map TM_from_str block127).
Proof.
  exact (
    (forever (neg RRBAv5.tm1733)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77135)) :::
    (forever (neg Indv3_Part01.nonhalt113)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt26)) :::
    (forever (neg NG_v1_Part01.nonhalt9199)) :::
    (forever (pass_no EqvJoin04.TM4635.eqv (neg NG_v1_Part01.nonhalt9199))) :::
    (forever (neg CTLv2_Part02.nonhalt98)) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv.TM40.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1326.eqv) (pass Eqv_Misc.TM25.eqv (root k8541)))) eq_refl) :::
    (forever (neg SOCv2_6x2_solved.nonhalt13)) :::
    (forever (neg SOC_2_3_v1.TM47.nonhalt)) :::
    (forever (neg SOC_3_3_v1.tm20)) :::
    (forever (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM586.eqv (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))))) :::
    (forever (neg TCv1_Part01.tm166)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76794)) :::
    (forever (neg SOC_3_3_v1.tm21)) :::
    (forever (pass_no Eqv_v2.TM896.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2535.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3637.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))))))))))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt32)) :::
    (forever (neg BLECv4.TM3.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm107)) eq_refl) :::
    (forever (neg RRBAv5.tm987)) :::
    (forever (neg RRBAv5.tm806)) ::: nilC).
Qed.

Lemma part126
    (k55 : Known (TM_from_str (List.nth 3 block125 ""))) : Covers (List.map TM_from_str block126).
Proof.
  exact (
    (forever (neg Loop4v1.TM31.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1708)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11501)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3703.eqv) (neg IndSBCv1.nonhalt5))) :::
    (forever (neg CTLv1.nonhalt21798)) :::
    (forever (neg Indv3_Part03.nonhalt745)) :::
    (forever (neg SBCv2.nonhalt2)) :::
    (one (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55))) eq_refl) :::
    (forever (neg Indv6.tm366)) :::
    (forever (neg RWL_mod_v3.nonhalt45671)) :::
    (forever (pass_no Eqv_v2.TM51.eqv (neg SBCv2.nonhalt0))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt7)) :::
    (forever (neg FractalType1v3.TM4.nonhalt)) :::
    (one (pass Eqv_v2.TM2043.eqv (at_slot (slot RRBAHaltv1_Short.tm37))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM831.eqv (neg FractalType1v1_6x2_solved.nonhalt25))) :::
    (forever (neg FractalType1v2.nonhalt6)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2528)) eq_refl) :::
    (forever (neg SOC_2_3_v2.TM95.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12557)) :::
    (forever (neg CTLv2_Tail.nonhalt648)) :::
    (forever (neg SOC_2_4_v4.TM199.nonhalt)) :::
    (forever (neg FIB.TM8.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt61232)) :::
    (forever (pass_no EqvJoin02.TM1959.eqv (neg CTLv1.nonhalt21798))) :::
    (forever (neg NG_v1_Part02.nonhalt12707)) :::
    (forever (neg NG_v1_Part01.nonhalt8632)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76105)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3014.eqv) (neg NG_v1_Part02.nonhalt13003))) ::: nilC).
Qed.

Lemma part125
    (k55 : Known (TM_from_str (List.nth 3 block125 "")))
    (k11209 : Known (TM_from_str (List.nth 159 block034 ""))) : Covers (List.map TM_from_str block125).
Proof.
  exact (
    (forever (neg Indv3_Part04.nonhalt1112)) :::
    (forever (neg CTLv1.nonhalt11648)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76764)) :::
    k55 :::
    (forever (pass_no Eqv_v2.TM1288.eqv (neg LongLoopv3_Short.TM9.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2124)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm147)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23288)) :::
    (forever (neg LongAccv1_Part02_tm30.tm31)) :::
    (forever (pass_no Eqv_v2.TM1603.eqv (neg SOC_3_3_v1.tm29))) :::
    (forever (pass_no Eqv_v2.TM1357.eqv (neg SOCMisc.TM5.nonhalt))) :::
    (forever (neg HLv2_Part01.nonhalt41)) :::
    (forever (pass_no EqvJoin02.TM1963.eqv (neg HLv2_Part01.nonhalt41))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM474.eqv) (pass_no Eqv_v3.TM598.eqv (pass_no Eqv_WordPairs.TM81.eqv (neg Sk1Machines_v2.TM25.nonhalt))))) :::
    (forever (neg Indv3_Part03.nonhalt768)) :::
    (forever (pass_no Eqv_v2.TM1712.eqv (neg SBCv2_6x2_solved.nonhalt72))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5101.eqv) (pass_no Eqv_v2.TM1020.eqv (neg CTLv2_Part08.nonhalt503)))) :::
    (forever (pass_no Eqv_v2.TM1020.eqv (neg CTLv2_Part08.nonhalt503))) :::
    (one (pass Eqv_v2.TM1694.eqv (root k11209)) eq_refl) :::
    (forever (neg M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.nonhalt)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt51)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM761.eqv) (pass_no EqvJoin02.TM2203.eqv (pass_no Eqv_v2.TM496.eqv (neg SBCv2_6x2_solved.nonhalt51))))) :::
    (forever (pass_no Eqv_v2.TM581.eqv (neg SBCv2_6x2_solved.nonhalt0))) :::
    (forever (neg CTLv1.nonhalt23841)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM480.eqv) (pass_no EqvJoin03.TM2803.eqv (pass_no EqvJoin01.TM479.eqv (neg CTLv1.nonhalt23841))))) :::
    (forever (neg Indv3_Part05.nonhalt1591)) :::
    (forever (neg RRBAv5.tm904)) :::
    (forever (pass_no EqvJoin02.TM1964.eqv (neg RRBAv5.tm904))) :::
    (forever (pass_no Eqv_v2.TM2022.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4658.eqv) (neg SBCv3.TM103.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv5.tm366)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt76)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77273)) :::
    (forever (pass_no Eqv_v2.TM654.eqv (pass_no EqvJoin02.TM2382.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8)))))) ::: nilC).
Qed.

Lemma part124
    (k12203 : Known (TM_from_str (List.nth 84 block026 "")))
    (k2761 : Known (TM_from_str (List.nth 2 block086 "")))
    (k5854 : Known (TM_from_str (List.nth 5 block069 "")))
    (k15659 : Known (TM_from_str (List.nth 49 block005 ""))) : Covers (List.map TM_from_str block124).
Proof.
  exact (
    (forever (neg FractalType5v1.nonhalt8)) :::
    (forever (pass_no Eqv_v2.TM806.eqv (neg FractalType1v3.TM9.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM348.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3513.eqv) (pass_no Eqv_v2.TM2240.eqv (neg HLv2_Part02.nonhalt65))))) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM543.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2575.eqv) (pass Eqv_v3.TM621.eqv (pass Eqv.TM70.eqv (root k12203))))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt63951)) :::
    (one (pass Eqv_v2.TM2533.eqv (root k2761)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2105.eqv (neg SBCv1_6x2_solved.nonhalt58))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt103)) :::
    (forever (pass_no Eqv_v2.TM602.eqv (neg BGASv2.TM27.nonhalt))) :::
    (forever (neg Bouncer_v3.TM1.nonhalt)) :::
    (one (pass Eqv_v2.TM34.eqv (root k5854)) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm101)) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt55848)) :::
    (forever (pass_no EqvJoin03.TM3623.eqv (neg RWL_mod_v3.nonhalt55848))) :::
    (forever (pass_no EqvJoin02.TM1417.eqv (pass_no EqvJoin03.TM3623.eqv (neg RWL_mod_v3.nonhalt55848)))) :::
    (one (pass Eqv_v2.TM2547.eqv (at_slot (slot RWLAccHaltv2_First.tm31))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11130)) :::
    (forever (neg NG_v1_Part01.nonhalt10582)) :::
    (forever (pass_no EqvJoin02.TM1965.eqv (neg NG_v1_Part01.nonhalt11130))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM556.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2633.eqv) (pass_no EqvJoin01.TM557.eqv (neg NG_v1_Part01.nonhalt10582))))) :::
    (one (pass Eqv_v2.TM1539.eqv (root k15659)) eq_refl) :::
    (one (pass Eqv_v2.TM1654.eqv (pass Eqv_v3.TM163.eqv (root k15659))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12988)) ::: nilC).
Qed.

Lemma part123
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k8514 : Known (TM_from_str (List.nth 204 block048 ""))) : Covers (List.map TM_from_str block123).
Proof.
  exact (
    (forever (neg SOCv1_6x2_solved.nonhalt162)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2335)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM947.eqv (neg RRBAv3.tm258))) :::
    (one (pass Eqv_v3.TM449.eqv (pass Eqv_v3.TM450.eqv (root k9151))) eq_refl) :::
    (forever (neg CTLv1.nonhalt19269)) :::
    (forever (neg Loop4Mono.TM8.nonhalt)) :::
    (forever (neg RRBAv10.tm91)) :::
    (forever (neg RRBAv10.tm132)) :::
    (forever (neg CTLv1.nonhalt17907)) :::
    (subtree117 tree15676) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm673)) eq_refl) :::
    (forever (neg CTLv1.nonhalt16744)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76465)) :::
    (forever (pass_no Eqv_v2.TM1548.eqv (neg SBCv7.TM32.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt8902)) :::
    (one (pass Eqv_v2.TM1287.eqv (at_slot (slot RWLAccHaltv3_Part03.tm685))) eq_refl) :::
    (one (pos Loop4Mono_v6.TM1.halt) eq_refl) :::
    (one (pass Eqv_v3.TM306.eqv (root k8514)) eq_refl) :::
    (forever (neg CounterClass2v4.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5012.eqv (neg CounterClass2v4.nonhalt))) :::
    (forever (neg CTLv1.nonhalt21945)) ::: nilC).
Qed.

Lemma part122
    (k230 : Known (TM_from_str (List.nth 13 block121 "")))
    (k139 : Known (TM_from_str (List.nth 10 block122 "")))
    (k165 : Known (TM_from_str (List.nth 36 block122 "")))
    (k176 : Known (TM_from_str (List.nth 47 block122 "")))
    (k187 : Known (TM_from_str (List.nth 58 block122 "")))
    (k213 : Known (TM_from_str (List.nth 84 block122 ""))) : Covers (List.map TM_from_str block122).
Proof.
  exact (
    (forever (neg CPS_LRU_v4.nonhalt67100)) :::
    (forever (pass_no Eqv_v3.TM184.eqv (neg LongLoopv2.TM3.nonhalt))) :::
    (one (pass Eqv_v3.TM182.eqv (pass Eqv.TM48.eqv (root k230))) eq_refl) :::
    (one (pass Eqv.TM48.eqv (root k230)) eq_refl) :::
    (one (pos SOBCv4.TM5.halt) eq_refl) :::
    (one (pass Eqv_v3.TM237.eqv (root k230)) eq_refl) :::
    (forever (neg LongLoopv2.TM3.nonhalt)) :::
    (one (pass Eqv_v3.TM181.eqv (pass Eqv_v3.TM182.eqv (pass Eqv.TM48.eqv (root k230)))) eq_refl) :::
    (one (pass Eqv_v3.TM180.eqv (pass Eqv_v3.TM181.eqv (pass Eqv_v3.TM182.eqv (pass Eqv.TM48.eqv (root k230))))) eq_refl) :::
    (one (pass EqvJoin04.TM4637.eqv (pos SOBCv4.TM5.halt)) eq_refl) :::
    k139 :::
    (one (pass EqvJoin02.TM1418.eqv (pass EqvJoin04.TM4637.eqv (pos SOBCv4.TM5.halt))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM183.eqv (pass_no Eqv_v3.TM184.eqv (neg LongLoopv2.TM3.nonhalt)))) :::
    (forever (neg CTLv1.nonhalt33921)) :::
    (forever (neg NG_v1_Part01.nonhalt9018)) :::
    (forever (pass_no Eqv_v2.TM345.eqv (neg Indv5_Only_nonhalt45.nonhalt45))) :::
    (forever (neg Indv5_Part02.nonhalt44)) :::
    (forever (pass_no Eqv_v2.TM1279.eqv (neg Indv5_Only_nonhalt46.nonhalt46))) :::
    (forever (neg M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm171)) eq_refl) :::
    (one (pass EqvJoin02.TM1966.eqv (at_slot (slot RWLAccHaltv2_First.tm171))) eq_refl) :::
    (one (pass EqvJoin04.TM4638.eqv (pos SOBCv4.TM5.halt)) eq_refl) :::
    (forever (neg SBCv8.TM13.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1986.eqv (neg Loop4v1.TM27.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm22)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt8186)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3626.eqv) (neg FARv4.nonhalt44))) :::
    (forever (neg IndSBCv1.nonhalt50)) :::
    (forever (pass_no EqvJoin02.TM1967.eqv (neg IndSBCv1.nonhalt50))) :::
    (forever (neg IndSBCv1.nonhalt32)) :::
    (forever (neg IndBECv1.Others.nonhalt28)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm3)) eq_refl) :::
    (one (pass EqvJoin02.TM1968.eqv (at_slot (slot UBRRBAHaltv1.tm3))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm70)) eq_refl) :::
    (one (pass Eqv_v2.TM2279.eqv (at_slot (slot RWLAccHaltv6.tm137))) eq_refl) :::
    (one (pass Eqv_v2.TM1993.eqv (pass Eqv_RegularPairs.TM104.eqv (root k165))) eq_refl) :::
    k165 :::
    (forever (neg FARv4.nonhalt97)) :::
    (forever (pass_no Eqv_v2.TM1874.eqv (neg FractalType1v5.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2360.eqv (neg LongAccv1_Part01_tm1.tm15))) :::
    (forever (neg NG_v1_Part03.nonhalt13545)) :::
    (forever (neg NG_v1_Part01.nonhalt331)) :::
    (forever (neg NG_v1_Part01.nonhalt9814)) :::
    (forever (neg SBCv7.TM33.nonhalt)) :::
    (one (pass Eqv_v2.TM256.eqv (at_slot (slot RWLAccHaltv3_Part03.tm673))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1919.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4806.eqv) (pass Eqv_v2.TM2572.eqv (at_slot (slot RWLAccHaltv3_Part03.tm673))))) eq_refl) :::
    (subtree175 tree15676) :::
    k176 :::
    (forever (neg RWL_mod_v5_First.nonhalt76014)) :::
    (forever (neg NG_v1_Part02.nonhalt13382)) :::
    (forever (neg CTLv2_Part02.nonhalt96)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4248.eqv) (neg IndBECv1._3ary.nonhalt6))) :::
    (forever (neg BLECv1.TM6.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM310.eqv) (neg CPS_LRU_v4.nonhalt68482))) :::
    (forever (pass_no EqvJoin02.TM1419.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM310.eqv) (neg CPS_LRU_v4.nonhalt68482)))) :::
    (forever (pass_no Eqv_v2.TM1147.eqv (neg FARv2.nonhalt14))) :::
    (forever (pass_no EqvJoin02.TM1969.eqv (pass_no Eqv_v2.TM1147.eqv (neg FARv2.nonhalt14)))) :::
    (forever (pass_no EqvJoin02.TM1420.eqv (pass_no EqvJoin02.TM1969.eqv (pass_no Eqv_v2.TM1147.eqv (neg FARv2.nonhalt14))))) :::
    k187 :::
    (forever (neg BLECv3.TM2.nonhalt)) :::
    (forever (neg RRBAv4.tm523)) :::
    (forever (neg RRBAv4.tm397)) :::
    (forever (pass_no EqvJoin03.TM3624.eqv (neg RRBAv4.tm523))) :::
    (forever (pass_no EqvJoin03.TM3625.eqv (neg RRBAv4.tm523))) :::
    (forever (pass_no Eqv_v2.TM327.eqv (neg BLECv3.TM2.nonhalt))) :::
    (forever (neg CPS_LRU_v4.nonhalt66487)) :::
    (forever (pass_no Eqv_v2.TM1075.eqv (neg FractalType1v2.nonhalt7))) :::
    (forever (neg FractalType1v3.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM11.eqv (pass_no Eqv_v3.TM8.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))))))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM4013.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2295.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2115.eqv) (pass Eqv_v2.TM2077.eqv (at_slot (slot RWLAccHaltv7_Part01_tm29.tm35)))))) eq_refl) :::
    (one (pass Eqv_v2.TM1545.eqv (pos Fast14.TM14.halt)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM10.eqv (pass_no Eqv.TM18.eqv (pass_no Eqv.TM19.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1971.eqv) (neg RWLAcc_v1.nonhalt5))) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1338.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2649.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))))) eq_refl) :::
    (one (pass EqvJoin02.TM1421.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1652.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2648.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))))) eq_refl) :::
    (one (pass Eqv_v2.TM1513.eqv (pass (@iff_sym _ _ EqvJoin02.TM2650.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))))) eq_refl) :::
    (one (pass EqvJoin02.TM1422.eqv (pass (@iff_sym _ _ EqvJoin02.TM1652.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2648.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))))) eq_refl) :::
    (forever (pass_no Eqv.TM18.eqv (pass_no Eqv.TM19.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))))))) :::
    (forever (pass_no Eqv_v2.TM2191.eqv (pass_no Eqv_v3.TM5.eqv (pass_no Eqv_v3.TM6.eqv (pass_no Eqv_v3.TM7.eqv (pass_no Eqv_v3.TM8.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))))))))))) :::
    (forever (pass_no EqvJoin02.TM1970.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1971.eqv) (neg RWLAcc_v1.nonhalt5)))) :::
    (forever (neg RWLAcc_v1.nonhalt5)) :::
    (forever (pass_no Eqv_v3.TM6.eqv (pass_no Eqv_v3.TM7.eqv (pass_no Eqv_v3.TM8.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))))))))) :::
    k213 :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77281)) :::
    (forever (neg CTLv1.nonhalt35172)) :::
    (forever (neg CTLv2_Part03.nonhalt329)) ::: nilC).
Qed.

Lemma part121
    (k230 : Known (TM_from_str (List.nth 13 block121 "")))
    (k235 : Known (TM_from_str (List.nth 18 block121 "")))
    (k252 : Known (TM_from_str (List.nth 35 block121 ""))) : Covers (List.map TM_from_str block121).
Proof.
  exact (
    (forever (neg FARv4.nonhalt19)) :::
    (forever (neg NG_v1_Part01.nonhalt12242)) :::
    (forever (neg CTLv1.nonhalt22779)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm359)) eq_refl) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt592)) :::
    (forever (neg FARv4.nonhalt44)) :::
    (forever (pass_no EqvJoin03.TM3627.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3626.eqv) (neg FARv4.nonhalt44)))) :::
    (forever (neg NG_v1_Part04.nonhalt13729)) :::
    (forever (pass_no EqvJoin03.TM3628.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3626.eqv) (neg FARv4.nonhalt44)))) :::
    (forever (neg PR96_104Shared.TM104.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM431.eqv (pass_no Eqv_v3.TM432.eqv (pass_no Eqv_v3.TM433.eqv (pass_no Eqv.TM42.eqv (pass_no Eqv.TM43.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt)))))))) :::
    (forever (neg CTLv1.nonhalt10310)) :::
    (one (pass EqvJoin02.TM1972.eqv (pass EqvJoin04.TM4637.eqv (pos SOBCv4.TM5.halt))) eq_refl) :::
    k230 :::
    (one (pass EqvJoin02.TM1973.eqv (pos SOBCv4.TM5.halt)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM430.eqv (pass_no Eqv_v3.TM431.eqv (pass_no Eqv_v3.TM432.eqv (pass_no Eqv_v3.TM433.eqv (pass_no Eqv.TM42.eqv (pass_no Eqv.TM43.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt))))))))) :::
    (forever (neg M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF.TM1.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt75591)) :::
    k235 :::
    (forever (neg SOBCv3.TM26.nonhalt)) :::
    (forever (neg CTLv1.nonhalt24495)) :::
    (forever (neg SOBCv3.TM23.nonhalt)) :::
    (forever (neg SOC_2_5_v2.TM92.nonhalt)) :::
    (forever (neg SOC_2_5_v2.TM96.nonhalt)) :::
    (forever (neg LongAccv1_Part01_tm1.tm13)) :::
    (forever (neg LongAccv1_Part01_tm1.tm6)) :::
    (forever (pass_no Eqv_v3.TM137.eqv (neg SOC_2_5_v2.TM92.nonhalt))) :::
    (forever (neg SOBCv12.TM1.nonhalt)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt16)) :::
    (forever (neg CTLv1.nonhalt6474)) :::
    (forever (neg SOBCv2.TM10.nonhalt)) :::
    (forever (neg LongAccv1_Part02_tm28_tm28.tm28)) :::
    (forever (neg CTLv1.nonhalt16523)) :::
    (forever (neg CTLv1.nonhalt21762)) :::
    (forever (neg Indv5_Part02.nonhalt43)) :::
    k252 :::
    (one (pass Eqv_v3.TM352.eqv (root k252)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm293)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1165.eqv (neg LongLoopv3_Short.TM9.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm46)) eq_refl) :::
    (one (pass EqvJoin02.TM1974.eqv (at_slot (slot RWLAccHaltv2_First.tm46))) eq_refl) :::
    (forever (neg SBCv2_6x2_solved.nonhalt18)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1423.eqv) (neg SBCv2_6x2_solved.nonhalt99))) :::
    (forever (pass_no EqvJoin02.TM1975.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1423.eqv) (neg SBCv2_6x2_solved.nonhalt99)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt99)) :::
    (forever (pass_no EqvJoin02.TM1424.eqv (pass_no EqvJoin02.TM1975.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1423.eqv) (neg SBCv2_6x2_solved.nonhalt99))))) :::
    (forever (pass_no Eqv_v2.TM1648.eqv (neg Indv5_Only_nonhalt46.nonhalt46))) :::
    (forever (neg RRBAv10.tm80)) :::
    (forever (neg RRBAv10.tm134)) :::
    (forever (pass_no EqvJoin02.TM1976.eqv (neg SOCv1_6x2_solved.nonhalt162))) :::
    (forever (neg TCv1_Part01.tm123)) :::
    (one (at_slot (slot RWLAccHaltv6.tm125)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76768)) :::
    (forever (neg CTLv1.nonhalt19869)) :::
    (forever (neg NG_v1_Part01.nonhalt10462)) :::
    (forever (neg NG_v1_Part03.nonhalt13509)) :::
    (forever (neg CTLv1.nonhalt9566)) :::
    (forever (neg SOC_3_6_v1.TM3.nonhalt)) :::
    (forever (neg SOBCv3.TM16.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1145.eqv (neg SOBCv3.TM14.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1425.eqv (neg SOBCv3.TM16.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt10779)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76122)) :::
    (forever (neg CTLv1.nonhalt14676)) :::
    (forever (neg CTLv2_Tail.nonhalt614)) ::: nilC).
Qed.

Lemma part120 : Covers (List.map TM_from_str block120).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv3_Part02.tm401)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76178)) :::
    (forever (pass_no EqvJoin02.TM1984.eqv (neg RWL_mod_v5_First.nonhalt76178))) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4813.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1977.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1978.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1979.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13065)) :::
    (forever (neg NG_v1_Part01.nonhalt11213)) :::
    (one (pass Eqv_v2.TM728.eqv (at_slot (slot UBRRBAHaltv1.tm23))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1047.eqv (neg SOMDC_Class1.TM47.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM88.eqv) (pass_no Eqv_v3.TM625.eqv (pass_no Eqv_v3.TM153.eqv (pass_no Eqv_v3.TM154.eqv (neg SOMDC_Class1.TM47.nonhalt)))))) :::
    (forever (neg NG_v1_Part02.nonhalt12809)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM749.eqv) (pass_no EqvJoin01.TM748.eqv (neg CTLv1.nonhalt21762)))) :::
    (forever (neg M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH.PR74Prefix.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1441)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt68822)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt36)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2109.eqv) (pass_no EqvJoin04.TM4619.eqv (pass_no Eqv_v2.TM1658.eqv (neg SBCv2_6x2_solved.nonhalt36))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76302)) :::
    (forever (neg RWL_mod_v4.nonhalt75144)) :::
    (forever (neg TCv1_Part01.tm217)) ::: nilC).
Qed.

Lemma part119
    (k327 : Known (TM_from_str (List.nth 23 block119 "")))
    (k354 : Known (TM_from_str (List.nth 50 block119 "")))
    (k367 : Known (TM_from_str (List.nth 63 block119 "")))
    (k379 : Known (TM_from_str (List.nth 75 block119 "")))
    (k392 : Known (TM_from_str (List.nth 88 block119 ""))) : Covers (List.map TM_from_str block119).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv3_Part01.tm216)) eq_refl) :::
    (one (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))) eq_refl) :::
    (one (pass EqvJoin02.TM1985.eqv (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216)))) eq_refl) :::
    (one (pass EqvJoin02.TM1986.eqv (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216)))) eq_refl) :::
    (one (pass EqvJoin04.TM4495.eqv (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (one (pass EqvJoin04.TM4496.eqv (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm395)) eq_refl) :::
    (one (pass EqvJoin04.TM4497.eqv (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (one (pass EqvJoin04.TM4498.eqv (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (one (pass EqvJoin04.TM4499.eqv (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (forever (neg SOCSSv3.TM2.nonhalt)) :::
    (forever (neg Indv3_Part04.nonhalt1326)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt33)) :::
    (forever (pass_no EqvJoin02.TM1987.eqv (neg SBCv2_6x2_solved.nonhalt33))) :::
    (forever (neg IndSBCv1.nonhalt61)) :::
    (forever (pass_no EqvJoin02.TM1426.eqv (neg SBCv2_6x2_solved.nonhalt33))) :::
    (forever (pass_no EqvJoin02.TM1427.eqv (pass_no EqvJoin02.TM1987.eqv (neg SBCv2_6x2_solved.nonhalt33)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm691)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM437.eqv (neg PR96_104Shared.TM104.nonhalt))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2579.eqv) (at_slot (slot RWLAccHaltv7_Part01_tm43.tm43))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM429.eqv (pass_no Eqv_v3.TM430.eqv (pass_no Eqv_v3.TM431.eqv (pass_no Eqv_v3.TM432.eqv (pass_no Eqv_v3.TM433.eqv (pass_no Eqv.TM42.eqv (pass_no Eqv.TM43.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt)))))))))) :::
    (one (pos Fast28.TM28.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm407)) eq_refl) :::
    k327 :::
    (forever (neg CTLv1.nonhalt36978)) :::
    (one (pass EqvJoin02.TM1988.eqv (at_slot (slot RWLAccHaltv3_Part03.tm691))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77122)) :::
    (forever (pass_no Eqv_v2.TM235.eqv (neg SBCv8.TM14.nonhalt))) :::
    (forever (neg SBCv4.TM10.nonhalt)) :::
    (forever (neg Indv3_Part04.nonhalt1142)) :::
    (forever (pass_no EqvJoin02.TM1428.eqv (neg SBCv4.TM10.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3629.eqv (neg SBCv4.TM10.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2535.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3637.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32)))))))))) :::
    (forever (pass_no Eqv_v2.TM340.eqv (neg SBCv2_6x2_solved.nonhalt32))) :::
    (forever (neg SBCv5.TM16.nonhalt)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt89)) :::
    (forever (pass_no EqvJoin02.TM1429.eqv (neg SBCv1_6x2_solved.nonhalt89))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))))))) :::
    (forever (pass_no EqvJoin04.TM4559.eqv (neg SBCv1_6x2_solved.nonhalt89))) :::
    (forever (pass_no EqvJoin02.TM1430.eqv (pass_no EqvJoin04.TM4559.eqv (neg SBCv1_6x2_solved.nonhalt89)))) :::
    (forever (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32)))))) :::
    (forever (neg RRBAv1_Part01.tm96)) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm2.tm2)) eq_refl) :::
    (forever (neg RRBAv1_Part01.tm97)) :::
    (forever (neg Indv1.nonhalt962)) :::
    (forever (pass_no EqvJoin03.TM3630.eqv (neg Indv1.nonhalt962))) :::
    (one (pass Eqv_v2.TM285.eqv (pos Stack15.TM15.halt)) eq_refl) :::
    (forever (neg Indv3_Part02.nonhalt376)) :::
    (forever (neg CTLv1.nonhalt2486)) :::
    (forever (neg NG_v1_Part01.nonhalt10391)) :::
    k354 :::
    (forever (neg RWL_mod_v4.nonhalt72252)) :::
    (forever (pass_no EqvJoin02.TM1989.eqv (neg CTLv1.nonhalt2486))) :::
    (forever (pass_no EqvJoin04.TM5013.eqv (neg CTLv1.nonhalt2486))) :::
    (forever (neg LongLoopv3_Short.TM10.nonhalt)) :::
    (forever (neg RWL_mod_v2.nonhalt32100)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1990.eqv) (neg FARv2.nonhalt18))) :::
    (forever (neg FARv2.nonhalt18)) :::
    (forever (pass_no EqvJoin02.TM1431.eqv (neg FARv2.nonhalt18))) :::
    (forever (neg NG_v1_Part01.nonhalt9506)) :::
    (forever (neg TCv1_Part01.tm350)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm24)) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt567)) :::
    k367 :::
    (forever (neg CTLv2_Part03.nonhalt278)) :::
    (forever (neg CTLv1.nonhalt21941)) :::
    (forever (neg IndBGAS_Part01.nonhalt41)) :::
    (forever (pass_no EqvJoin03.TM3631.eqv (neg IndBGAS_Part01.nonhalt41))) :::
    (forever (pass_no EqvJoin02.TM1432.eqv (pass_no EqvJoin03.TM3631.eqv (neg IndBGAS_Part01.nonhalt41)))) :::
    (forever (pass_no Eqv_v2.TM1032.eqv (neg FractalType1v5.TM5.nonhalt))) :::
    (forever (neg FractalType1v5.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3632.eqv (neg FractalType1v5.TM4.nonhalt))) :::
    (forever (neg IndBGAS_Part02.nonhalt37)) :::
    (forever (pass_no EqvJoin03.TM3633.eqv (neg IndBGAS_Part02.nonhalt37))) :::
    (forever (pass_no EqvJoin01.TM744.eqv (neg Indv3_Part04.nonhalt1326))) :::
    k379 :::
    (forever (neg Indv7.tm138)) :::
    (forever (neg TCv1_Part01.tm180)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4561.eqv) (pass_no Eqv_v2.TM1515.eqv (neg SBCv2_6x2_solved.nonhalt118)))) :::
    (forever (pass_no Eqv_v2.TM1515.eqv (neg SBCv2_6x2_solved.nonhalt118))) :::
    (forever (pass_no Eqv_v2.TM2341.eqv (neg SOCSSv3.TM4.nonhalt))) :::
    (forever (neg TCv1_Part01.tm105)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76281)) :::
    (one (pos CubicMachines_TM1.TM1.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12072)) :::
    (forever (neg NG_v1_Part01.nonhalt12210)) :::
    (forever (pass_no EqvJoin02.TM1991.eqv (neg CTLv1.nonhalt9566))) :::
    (forever (pass_no EqvJoin04.TM5014.eqv (neg CTLv1.nonhalt9566))) :::
    k392 :::
    (forever (neg NG_v1_Part02.nonhalt12621)) ::: nilC).
Qed.

Lemma part118
    (k405 : Known (TM_from_str (List.nth 11 block118 "")))
    (k424 : Known (TM_from_str (List.nth 30 block118 "")))
    (k428 : Known (TM_from_str (List.nth 34 block118 "")))
    (k4173 : Known (TM_from_str (List.nth 0 block080 ""))) : Covers (List.map TM_from_str block118).
Proof.
  exact (
    (forever (neg RWL_mod_v5_Part04.nonhalt77132)) :::
    (forever (neg CPS_LRU_v4.nonhalt68201)) :::
    (forever (neg SBCv6.TM1.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt66255)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1994.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM202.eqv) (neg NG_v1_Part03.nonhalt13589)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm700)) eq_refl) :::
    (forever (neg Indv3_Part05.nonhalt1463)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75850)) :::
    (forever (pass_no EqvJoin02.TM1992.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1994.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM202.eqv) (neg NG_v1_Part03.nonhalt13589))))) :::
    (forever (pass_no EqvJoin02.TM1993.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1994.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM202.eqv) (neg NG_v1_Part03.nonhalt13589))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM202.eqv) (neg NG_v1_Part03.nonhalt13589))) :::
    k405 :::
    (forever (neg TCv1_Part01.tm182)) :::
    (forever (neg Indv7.tm8)) :::
    (forever (neg CTLv2_Part01.nonhalt3)) :::
    (forever (pass_no EqvJoin03.TM3634.eqv (neg RWL_mod_v5_First.nonhalt76122))) :::
    (forever (pass_no EqvJoin03.TM3635.eqv (neg RWL_mod_v5_First.nonhalt76122))) :::
    (forever (neg BLECv4.TM1.nonhalt)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt123)) :::
    (forever (neg BLECv4.TM2.nonhalt)) :::
    (forever (neg CTLv1.nonhalt20211)) :::
    (forever (neg NG_v1_Part01.nonhalt12387)) :::
    (forever (neg CPS_LRU_v2.nonhalt39628)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75957)) :::
    (forever (pass_no Eqv_Misc.TM36.eqv (neg LongAccv1_Part02_tm28_tm28.tm28))) :::
    (forever (neg SBCv4.TM6.nonhalt)) :::
    (forever (neg SBCv4.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM889.eqv (neg NG_v1_Part02.nonhalt12809))) :::
    (forever (pass_no EqvJoin01.TM890.eqv (neg NG_v1_Part01.nonhalt11213))) :::
    (forever (neg CPS_LRU_v4.nonhalt64944)) :::
    k424 :::
    (one (pos SOBLv1.TM1.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1995.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1702.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM225.eqv) (neg CPS_LRU_v4.nonhalt67931))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1702.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM225.eqv) (neg CPS_LRU_v4.nonhalt67931)))) :::
    k428 :::
    (one (at_slot (slot RWLAccHaltv5.tm377)) eq_refl) :::
    (one (pass Eqv_v2.TM125.eqv (at_slot (slot UBRRBAHaltv2.tm44))) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt499)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76239)) :::
    (forever (neg Indv3_Part04.nonhalt1307)) :::
    (forever (neg NG_v1_Part02.nonhalt13011)) :::
    (one (pass Eqv_RegularPairs.TM99.eqv (root k424)) eq_refl) :::
    (forever (neg Loop4v1.TM49.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76467)) :::
    (forever (neg FARv1_Part01.nonhalt33)) :::
    (one (pass Eqv_v2.TM1504.eqv (at_slot (slot RWLAccHaltv4_Part01.tm239))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1226.eqv (neg Indv3_Part05.nonhalt1463))) :::
    (one (at_slot (slot RWLAccHaltv1.tm343)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76469)) :::
    (one (pass EqvJoin04.TM5040.eqv (at_slot (slot RWLAccHaltv1.tm343))) eq_refl) :::
    (forever (neg BLECv3.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1166.eqv) (neg RWL_mod_v4.nonhalt75469))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3637.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))))))))) :::
    (forever (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))) :::
    (forever (neg Loop4Mono.TM3.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75966)) :::
    (forever (neg SBCv2.nonhalt30)) :::
    (forever (neg SBCv4.TM3.nonhalt)) :::
    (forever (neg SBCv4.TM2.nonhalt)) :::
    (forever (neg SBCv4.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1433.eqv (neg SBCv4.TM8.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1996.eqv (neg SBCv4.TM8.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt13036)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75857)) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm721)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11588)) :::
    (forever (neg CPS_LRU_v4.nonhalt65865)) :::
    (forever (pass_no EqvJoin03.TM3636.eqv (neg RWL_mod_v5_First.nonhalt76122))) :::
    (one (at_slot (slot RWLAccHaltv6.tm136)) eq_refl) :::
    (forever (neg RRBAv3.tm419)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt196)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125)))) :::
    (forever (pass_no Eqv_v2.TM372.eqv (neg SBCv5.TM17.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32)))))))) :::
    (forever (pass_no EqvJoin02.TM1434.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1435.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1096.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3538.eqv) (neg RWL_mod_v4.nonhalt75469))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1096.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3538.eqv) (neg RWL_mod_v4.nonhalt75469)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125))) :::
    (forever (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt125)) :::
    (forever (neg NG_v1_Part02.nonhalt12578)) :::
    (forever (pass_no Eqv_v2.TM1285.eqv (neg PR_LongTranslatedCycler_2.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt68167)) :::
    (one (pos CubicCupHalt_halt1.halt1) eq_refl) :::
    (one (pos CubicCupHalt_halt1.halt2) eq_refl) :::
    (forever (pass_no Eqv_v2.TM471.eqv (neg HLv2_Part02.nonhalt66))) :::
    (forever (pass_no EqvJoin01.TM928.eqv (neg NG_v1_Part02.nonhalt13011))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2488)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2586)) eq_refl) :::
    (forever (neg SBCv2_6x2_solved.nonhalt98)) :::
    (forever (neg NG_v1_Part02.nonhalt12900)) :::
    (forever (neg NG_v1_Part02.nonhalt13027)) :::
    (forever (neg Indv5_Part02.nonhalt39)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76627)) :::
    (forever (neg CTLCertv1.tm273)) :::
    (forever (pass_no EqvJoin02.TM1997.eqv (neg CTLCertv1.tm273))) :::
    (forever (pass_no EqvJoin03.TM3639.eqv (neg SBCv2_6x2_solved.nonhalt98))) :::
    (forever (pass_no Eqv_v2.TM802.eqv (neg BLECv3.TM2.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1622)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1298.eqv (neg CTLv2_Part08.nonhalt495))) :::
    (forever (neg LongAccv1_Part01_tm1.tm16)) :::
    (forever (neg NG_v1_Part02.nonhalt12669)) :::
    (one (pass Eqv_v2.TM2579.eqv (root k4173)) eq_refl) ::: nilC).
Qed.

Lemma part117 : Covers (List.map TM_from_str block117).
Proof.
  exact (
    (forever (pass_no Eqv_v2.TM245.eqv (neg BGASv2.TM24.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt13088)) :::
    (one (pass Eqv_v2.TM2493.eqv (pass (@iff_sym _ _ EqvJoin03.TM3166.eqv) (pass Eqv_v2.TM160.eqv (pos CubicCupHalt_halt1.halt3)))) eq_refl) :::
    (one (pos CubicCupHalt_halt1.halt3) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13116)) :::
    (forever (neg NG_v1_Part01.nonhalt11778)) :::
    (forever (neg NG_v1_Part02.nonhalt12991)) :::
    (forever (pass_no EqvJoin02.TM1998.eqv (neg NG_v1_Part01.nonhalt11778))) :::
    (forever (pass_no EqvJoin02.TM1999.eqv (neg NG_v1_Part01.nonhalt11778))) :::
    (forever (pass_no Eqv_v2.TM106.eqv (neg Loop4v1.TM49.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm89)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv7_Part02_tm32.tm32)) eq_refl) :::
    (forever (neg Loop4Mono.TM43.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt68505)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm206)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm409)) eq_refl) :::
    (forever (neg Loop3v2.TM27.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt74408)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM270.eqv) (neg FARv3.nonhalt212))) :::
    (forever (pass_no Eqv_v2.TM862.eqv (neg HLv2_Part02.nonhalt66))) :::
    (forever (neg CTLCertv1.tm276)) :::
    (forever (pass_no EqvJoin02.TM2000.eqv (neg CTLCertv1.tm276))) :::
    (forever (pass_no Eqv_v2.TM465.eqv (neg BGASv2.TM26.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt75603)) ::: nilC).
Qed.

Lemma part116
    (k13176 : Known (TM_from_str (List.nth 191 block021 "")))
    (k573 : Known (TM_from_str (List.nth 52 block116 ""))) : Covers (List.map TM_from_str block116).
Proof.
  exact (
    (forever (pass_no EqvJoin04.TM4814.eqv (neg Indv3_Part02.nonhalt376))) :::
    (forever (pass_no EqvJoin03.TM3640.eqv (neg Indv3_Part02.nonhalt376))) :::
    (forever (pass_no EqvJoin01.TM1313.eqv (neg CTLv1.nonhalt16744))) :::
    (forever (neg CPS_LRU_v4.nonhalt67141)) :::
    (forever (neg FractalType1v3.TM16.nonhalt)) :::
    (forever (neg FractalType1v3.TM3.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt10197)) :::
    (forever (pass_no EqvJoin02.TM2001.eqv (neg NG_v1_Part01.nonhalt10197))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1980.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1981.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1982.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1983.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (forever (neg Loop4Mono.TM35.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm51)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_DoublingShort.Doubling.eqv) (root k13176)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1052)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76277)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM612.eqv) (neg CSv1.TM11.nonhalt))) :::
    (one (pass EqvJoin01.TM1001.eqv (at_slot (slot RWLAccHaltv1.tm1622))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm745)) eq_refl) :::
    (one (pass EqvJoin02.TM2002.eqv (at_slot (slot RWLAccHaltv1.tm745))) eq_refl) :::
    (forever (pass_no Eqv.TM111.eqv (neg CSv1.TM2.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2007.eqv) (pass_no Eqv_v2.TM1324.eqv (neg CSv1.TM3.nonhalt)))) :::
    (forever (pass_no Eqv_CSv1.Class2.TM18_8.eqv (pass_no EqvJoin03.TM3386.eqv (neg CSv1.TM4.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1850)) eq_refl) :::
    (one (pass EqvJoin03.TM3641.eqv (at_slot (slot RWLAccHaltv1.tm1850))) eq_refl) :::
    (forever (neg CSv1.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3642.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM612.eqv) (neg CSv1.TM11.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2439)) eq_refl) :::
    (one (pass EqvJoin03.TM3643.eqv (at_slot (slot RWLAccHaltv1.tm2439))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm389)) eq_refl) :::
    (one (pass EqvJoin03.TM3644.eqv (at_slot (slot RWLAccHaltv1.tm389))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3645.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM612.eqv) (neg CSv1.TM11.nonhalt)))) :::
    (forever (pass_no Eqv_CSv1.Class2.TM10_8.eqv (pass_no EqvJoin03.TM3386.eqv (neg CSv1.TM4.nonhalt)))) :::
    (forever (neg SOC_3_6_v1.TM2.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt13191)) :::
    (forever (neg NG_v1_Part01.nonhalt11941)) :::
    (one (at_slot (slot RWLAccHaltv1.tm361)) eq_refl) :::
    (one (pass EqvJoin02.TM1437.eqv (at_slot (slot RWLAccHaltv1.tm361))) eq_refl) :::
    (one (pass EqvJoin03.TM3646.eqv (at_slot (slot RWLAccHaltv1.tm361))) eq_refl) :::
    (one (pass EqvJoin04.TM4815.eqv (at_slot (slot RWLAccHaltv1.tm361))) eq_refl) :::
    (forever (neg M_1RB1LA_1LA1RC_1RD0RB_1LE1LD_HHH1LF_1RA0LF.TM1.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt52)) :::
    (forever (neg SOBCv12.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2003.eqv (neg NG_v1_Part01.nonhalt9199))) :::
    (forever (neg TCv1_Part01.tm218)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM995.eqv) (pass_no EqvJoin03.TM3526.eqv (pass_no EqvJoin01.TM994.eqv (neg TCv1_Part01.tm218))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM996.eqv) (pass_no EqvJoin03.TM3527.eqv (pass_no EqvJoin01.TM994.eqv (neg TCv1_Part01.tm218))))) :::
    (forever (neg NG_v1_Part01.nonhalt10586)) :::
    (forever (neg SOCSS.TM10.nonhalt)) :::
    (forever (neg CTLv2_Part02.nonhalt135)) :::
    (forever (pass_no Eqv_v2.TM848.eqv (neg BECv1_6x2_solved.nonhalt41))) :::
    k573 :::
    (forever (neg CPS_LRU_v4.nonhalt66424)) :::
    (forever (neg FIBv5.TM2.nonhalt)) ::: nilC).
Qed.

Lemma part115
    (k15766 : Known (TM_from_str (List.nth 45 block003 ""))) : Covers (List.map TM_from_str block115).
Proof.
  exact (
    (forever (pass_no Eqv_v3.TM545.eqv (neg Sk17.TM4.nonhalt))) :::
    (one (pass Eqv_v3.TM504.eqv (pass Eqv_v3.TM505.eqv (pass Eqv_v3.TM506.eqv (pos Sk1Machines_TM94.TM94.halt)))) eq_refl) :::
    (one (pass Eqv_v3.TM503.eqv (pass Eqv_v3.TM504.eqv (pass Eqv_v3.TM505.eqv (pass Eqv_v3.TM506.eqv (pos Sk1Machines_TM94.TM94.halt))))) eq_refl) :::
    (one (pass Eqv_v3.TM129.eqv (pass Eqv_WordPairs.TM98.eqv (pos PR_SOBC.TM2.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM1953.eqv (pass Eqv_v3.TM129.eqv (pass Eqv_WordPairs.TM98.eqv (pos PR_SOBC.TM2.halt)))) eq_refl) :::
    (one (pass Eqv.TM56.eqv (pass Eqv_WordPairs.TM98.eqv (pos PR_SOBC.TM2.halt))) eq_refl) :::
    (one (pass Eqv_v3.TM637.eqv (pos PR_SOBC.TM2.halt)) eq_refl) :::
    (forever (neg SOCv2_6x2_solved.nonhalt19)) :::
    (forever (pass_no Eqv_v3.TM22.eqv (neg SBCv8.TM30.nonhalt))) :::
    (forever (neg CTLv1.nonhalt18636)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3647.eqv) (neg CTLv2_Part02.nonhalt135))) :::
    (one (at_slot (slot RWLAccHaltv6.tm39)) eq_refl) :::
    (forever (neg Indv3_Part02.nonhalt380)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt113)) :::
    (forever (neg CTLv1.nonhalt21362)) :::
    (forever (neg CTLv2_Part09.nonhalt526)) :::
    (one (pass Eqv_v3.TM513.eqv (root k15766)) eq_refl) :::
    (forever (neg SBCv6.TM2.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77219)) :::
    (forever (pass_no EqvJoin02.TM1438.eqv (neg RWL_mod_v5_Part04.nonhalt77219))) :::
    (forever (pass_no Eqv_v2.TM811.eqv (neg BECv1_6x2_solved.nonhalt3))) :::
    (forever (pass_no Eqv_v2.TM1690.eqv (neg BECv8.nonhalt))) :::
    (forever (neg IndBECv1.Others.nonhalt34)) :::
    (forever (pass_no EqvJoin02.TM2006.eqv (neg IndBECv1.Others.nonhalt34))) ::: nilC).
Qed.

Lemma part114
    (k7512 : Known (TM_from_str (List.nth 124 block052 ""))) : Covers (List.map TM_from_str block114).
Proof.
  exact (
    (one (pos SOBCv8.TM20.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm411)) eq_refl) :::
    (forever (neg Indv5_Part01.nonhalt8)) :::
    (forever (neg SBCv8.TM18.nonhalt)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt195)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt142)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt61)) :::
    (forever (pass_no EqvJoin03.TM3648.eqv (neg SBCv2_6x2_solved.nonhalt61))) :::
    (forever (neg NG_v1_Part02.nonhalt12881)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76199)) :::
    (one (pos PR_ChaoticBell4.TM4.halt) eq_refl) :::
    (one (pass Eqv_v3.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM2040.eqv (pass Eqv_v3.TM420.eqv (pass Eqv.TM61.eqv (pass (@iff_sym _ _ Eqv_v2.TM2629.eqv) (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt)))))))) eq_refl) :::
    (forever (neg LongLoopv1.TM7.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt10899)) :::
    (forever (neg CPS_LRU_v4.nonhalt68028)) :::
    (forever (neg RWL_mod_v3.nonhalt56319)) :::
    (forever (neg CTLv1.nonhalt20931)) :::
    (forever (neg IndBGAS_Part01.nonhalt101)) :::
    (forever (neg TCv1_Part01.tm220)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm82)) eq_refl) :::
    (forever (neg CSv1.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1.eqv (neg RWL_mod_v3.nonhalt56319))) :::
    (forever (neg RWL_mod_v3.nonhalt56701)) :::
    (forever (pass_no Eqv_v2.TM1324.eqv (neg CSv1.TM3.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM942.eqv (neg Loop4Mono.TM36.nonhalt))) :::
    (forever (neg Loop4Mono.TM32.nonhalt)) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm12_tm13.tm13)) eq_refl) :::
    (forever (neg CTLCertv1.tm279)) :::
    (one (pass Eqv_v2.TM1956.eqv (pass Eqv_v3.TM595.eqv (pass Eqv_v2.TM1573.eqv (at_slot (slot LongAccHaltv1_Part01_tm12_tm13.tm13))))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1913.eqv (neg RWL_mod_v5_First.nonhalt76467))) :::
    (one (pass Eqv_v2.TM2003.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))) eq_refl) :::
    (one (pass Eqv_v2.TM1487.eqv (pass Eqv.TM32.eqv (pass Eqv.TM33.eqv (pass Eqv.TM88.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))))))) eq_refl) :::
    (forever (neg CTLv1.nonhalt20256)) ::: nilC).
Qed.

Lemma part113 : Covers (List.map TM_from_str block113).
Proof.
  exact (
    (forever (neg RRBAv4.tm75)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt23)) :::
    (forever (pass_no Eqv_v2.TM2396.eqv (neg SBCv2.nonhalt8))) :::
    (forever (neg RRBAv9.tm12)) :::
    (forever (pass_no EqvJoin03.TM3649.eqv (neg RRBAv9.tm12))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm195)) eq_refl) :::
    (forever (neg HLv2_Part01.nonhalt36)) :::
    (forever (neg HLv2_Part01.nonhalt35)) :::
    (forever (neg SOC_2_3_v4.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm695)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt56620)) ::: nilC).
Qed.

Lemma part112
    (k650 : Known (TM_from_str (List.nth 5 block112 "")))
    (k15914 : Known (TM_from_str (List.nth 63 block002 ""))) : Covers (List.map TM_from_str block112).
Proof.
  exact (
    (forever (neg NG_v1_Part01.nonhalt9420)) :::
    (one (at_slot (slot RWLAccHaltv1.tm659)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1286.eqv) (pass EqvJoin04.TM4860.eqv (at_slot (slot RWLAccHaltv2_First.tm46)))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (forever (neg FractalBEC.nonhalt3)) :::
    k650 :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm493)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm35)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm613)) eq_refl) :::
    (forever (neg CTLv1.nonhalt22003)) :::
    (forever (neg CTLv1.nonhalt24339)) :::
    (forever (neg FIB.TM10.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1903.eqv (pass_no EqvJoin02.TM1937.eqv (pass_no EqvJoin02.TM1932.eqv (neg CPS_LRU_v4.nonhalt67100))))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm54)) eq_refl) :::
    (one (pass EqvJoin02.TM2008.eqv (at_slot (slot UBRRBAHaltv1.tm54))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13561)) :::
    (one (pass Eqv_v3.TM483.eqv (root k15914)) eq_refl) ::: nilC).
Qed.
