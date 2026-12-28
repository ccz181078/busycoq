From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import BB6Increment.
From BusyCoq Require BECv10 BECv1_6x2_solved BECv6 BGASv2 BGSB BLECv3z.
From BusyCoq Require BLECv5 BMO7 BTCv3 Bouncer_v1 CGASv1 CPS_LRU_v3.
From BusyCoq Require CPS_LRU_v4 CSv1 CTLCertv1 CTLv1 CTLv2_Part01 CTLv2_Part02.
From BusyCoq Require CTLv2_Part03 CTLv2_Part07_nonhalt401 CTLv2_Part08 CTLv2_Part09 CTLv2_Part10_nonhalt570 CTLv2_Part10_nonhalt585.
From BusyCoq Require CTLv2_Tail ChaoticFractalOthers_v1_Fast_Shift CounterClass1.CounterClass1 CounterFinned CubicCapHalt_halt24 CubicCupHalt_halt1.
From BusyCoq Require Eqv EqvJoin01 EqvJoin02 EqvJoin03 EqvJoin04 Eqv_CarryWaveShort.
From BusyCoq Require Eqv_Misc Eqv_Misc_v2 Eqv_RegularPairs Eqv_TailWord Eqv_WordPairs Eqv_v2.
From BusyCoq Require Eqv_v3 Eqv_v4 FARv1_Part01 FARv1_Part02 FARv1_Part03_nonhalt139 FARv2.
From BusyCoq Require FARv3 FARv4 FIBv2 FractalBEC FractalInv_v2 FractalType0.
From BusyCoq Require FractalType1v1_6x2_solved FractalType1v2 FractalType1v3 FractalType1v5 FractalType5v1 FractalType5v2.
From BusyCoq Require FractalType6 FractalType7v2 HLv2_Part01 HLv2_Part02 IndBECv1 IndBGAS_Part01.
From BusyCoq Require IndHaltv1 IndSBCv1 Indv1 Indv3_Part01 Indv3_Part02 Indv3_Part03.
From BusyCoq Require Indv3_Part04 Indv3_Part05 Indv4_Part01 Indv4_Part02 Indv4_Part03 Indv5_Only_nonhalt45.
From BusyCoq Require Indv5_Part01 Indv6 Long56 LongAccHaltv1_Part01_tm10 LongAccHaltv1_Part01_tm12_tm13 LongAccv1_Part02_tm28_tm29.
From BusyCoq Require LongLoopv3_Short LongLoopv3_TM16_TM16 LongNv1 Loop3v2 Loop4Mono Loop4Mono_v3.
From BusyCoq Require Loop4Mono_v6 Loop4v1 M_1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LDHHH M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.
From BusyCoq Require M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD M_1RB1RB_0LC0LD_0LE1LD_1LB0RE_1RA0RF_1RDHHH M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC NG_v1_Part01 NG_v1_Part02.
From BusyCoq Require NG_v1_Part03 NG_v1_Part04 PR96_104Shared PR_BellLike PR_ChaoticBell4 PR_LongTranslatedCycler_Siblings.
From BusyCoq Require PR_SOC PR_SOMDC23Halt RGRv1 RRBAHaltv1_Part03_tm62 RRBAHaltv1_Short RRBAv10.
From BusyCoq Require RRBAv1_Part01 RRBAv1_Part02 RRBAv3 RRBAv4 RRBAv5 RRBAv9.
From BusyCoq Require RWLAccHaltv1 RWLAccHaltv2_First RWLAccHaltv2_Last RWLAccHaltv3_Only_tm769 RWLAccHaltv3_Part01 RWLAccHaltv3_Part02.
From BusyCoq Require RWLAccHaltv3_Part03 RWLAccHaltv3_Part05 RWLAccHaltv4_Part01 RWLAccHaltv5 RWLAccHaltv6 RWLAccHaltv7_Part01_tm29.
From BusyCoq Require RWLAccHaltv7_Part01_tm3 RWLAccHaltv9_Short RWLAcc_v1 RWLAcc_v2_Part01 RWLAcc_v2_Part02 RWL_mod_v1.
From BusyCoq Require RWL_mod_v2 RWL_mod_v3 RWL_mod_v4 RWL_mod_v5_First RWL_mod_v5_Part03 RWL_mod_v5_Part04.
From BusyCoq Require RWL_mod_v5_Part05 SBCv13 SBCv1_6x2_solved SBCv2 SBCv2_6x2_solved SBCv3.
From BusyCoq Require SBCv4 SBCv5 SBCv6 SBCv7 SBCv8 SOBCv3.
From BusyCoq Require SOBCv5 SOBCv6 SOC1827 SOC199 SOCSS SOCSSv3.
From BusyCoq Require SOC_2_3_v1 SOC_2_3_v2 SOC_2_3_v4 SOC_2_3_v5 SOC_2_4_v4 SOC_2_4_v6.
From BusyCoq Require SOC_2_4_v7 SOC_3_3_v1 SOCv1_6x2_solved SOCv2_6x2_solved SOMDC_Class1 SOMDCv1.
From BusyCoq Require SOMDCv2 SOMDCv7 Sk17 SqrBell SqrtSk17Like TCv1_Part01.
From BusyCoq Require TCv1_Part02 TCv2_Part02 TCv2_Part06 UBRRBAHaltv1 UBRRBAHaltv2.

Local Infix ":::" := S2Core.add (at level 60, right associativity).

Lemma part111 : Covers (List.map TM_from_str block111).
Proof.
  exact (
    (forever (neg RWL_mod_v4.nonhalt68038)) :::
    (forever (neg SBCv3.TM110.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3651.eqv) (neg FractalType5v2.nonhalt4))) :::
    (forever (neg NG_v1_Part02.nonhalt13042)) :::
    (forever (neg SOCSS.TM13.nonhalt)) :::
    (forever (neg RWL_mod_v2.nonhalt32851)) :::
    (forever (neg CTLv1.nonhalt21423)) :::
    (forever (neg CTLv1.nonhalt22665)) :::
    (forever (neg CTLv1.nonhalt4813)) :::
    (forever (neg CTLv1.nonhalt4079)) :::
    (forever (neg RRBAv4.tm1404)) :::
    (forever (pass_no EqvJoin03.TM3650.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3651.eqv) (neg FractalType5v2.nonhalt4)))) :::
    (forever (neg FractalType5v2.nonhalt4)) :::
    (forever (neg IndBECv1.BL.nonhalt15)) :::
    (forever (neg RWL_mod_v2.nonhalt31071)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1616)) eq_refl) :::
    (one (pass EqvJoin02.TM2009.eqv (at_slot (slot RWLAccHaltv1.tm1616))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1728.eqv) (pass_no Eqv_v2.TM380.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2581.eqv) (pass_no EqvJoin02.TM2580.eqv (neg SOCv2_6x2_solved.nonhalt13)))))) :::
    (forever (pass_no Eqv_v2.TM283.eqv (neg SOC_2_4_v4.TM227.nonhalt))) ::: nilC).
Qed.

Lemma part110
    (k682 : Known (TM_from_str (List.nth 1 block110 ""))) : Covers (List.map TM_from_str block110).
Proof.
  exact (
    (one (pass Eqv.TM62.eqv (root k682)) eq_refl) :::
    k682 :::
    (forever (neg CTLv1.nonhalt23112)) :::
    (forever (neg CTLv2_Part08.nonhalt488)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3938.eqv) (pass_no Eqv_v2.TM2159.eqv (neg SBCv2_6x2_solved.nonhalt182)))) :::
    (forever (neg NG_v1_Part02.nonhalt12531)) :::
    (one (pos CubicCupHalt_halt1.halt10) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3653.eqv) (pos CubicCupHalt_halt1.halt12)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2683)) eq_refl) :::
    (one (pass EqvJoin03.TM3652.eqv (pos CubicCupHalt_halt1.halt10)) eq_refl) :::
    (one (pos CubicCupHalt_halt1.halt12) eq_refl) :::
    (one (pass EqvJoin04.TM4502.eqv (at_slot (slot RWLAccHaltv1.tm2683))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1027)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm737)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2864)) eq_refl) :::
    (one (pass EqvJoin04.TM4644.eqv (at_slot (slot RWLAccHaltv1.tm737))) eq_refl) :::
    (forever (neg SBCv7.TM35.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM646.eqv) (pass_no EqvJoin01.TM647.eqv (pass_no EqvJoin02.TM2770.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2762.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))))))))) :::
    (forever (neg CTLv1.nonhalt24563)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2010.eqv) (neg RWL_mod_v4.nonhalt75667))) :::
    (forever (neg RWL_mod_v4.nonhalt75667)) :::
    (forever (neg Indv3_Part03.nonhalt741)) :::
    (forever (neg CPS_LRU_v4.nonhalt68635)) :::
    (forever (neg NG_v1_Part02.nonhalt13045)) :::
    (forever (pass_no EqvJoin02.TM2011.eqv (neg NG_v1_Part02.nonhalt13045))) :::
    (forever (neg CTLv2_Tail.nonhalt632)) :::
    (forever (pass_no EqvJoin03.TM3654.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125))))) :::
    (forever (neg Indv5_Only_nonhalt45.nonhalt45)) :::
    (forever (neg RWL_mod_v1.nonhalt12269)) :::
    (forever (neg NG_v1_Part01.nonhalt12307)) :::
    (forever (pass_no EqvJoin03.TM3655.eqv (neg NG_v1_Part01.nonhalt12307))) :::
    (forever (neg CPS_LRU_v4.nonhalt66844)) :::
    (forever (neg RWL_mod_v4.nonhalt72375)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm7)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10274)) :::
    (forever (pass_no EqvJoin04.TM4563.eqv (neg NG_v1_Part01.nonhalt10274))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm357)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm4)) eq_refl) :::
    (forever (neg CTLv1.nonhalt11188)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76905)) :::
    (forever (neg TCv2_Part02.tm16)) :::
    (forever (neg NG_v1_Part02.nonhalt13034)) ::: nilC).
Qed.

Lemma part109
    (k8350 : Known (TM_from_str (List.nth 40 block048 "")))
    (k764 : Known (TM_from_str (List.nth 41 block109 ""))) : Covers (List.map TM_from_str block109).
Proof.
  exact (
    (forever (neg Indv3_Part03.nonhalt912)) :::
    (forever (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77286)) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm761)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt67949)) :::
    (forever (pass_no EqvJoin02.TM2013.eqv (neg RWL_mod_v4.nonhalt67949))) :::
    (forever (pass_no EqvJoin02.TM2014.eqv (neg RWL_mod_v4.nonhalt67949))) :::
    (forever (pass_no EqvJoin02.TM2015.eqv (neg RWL_mod_v4.nonhalt67949))) :::
    (forever (neg CTLv1.nonhalt21133)) :::
    (forever (neg CTLv1.nonhalt22524)) :::
    (forever (neg CTLv1.nonhalt21930)) :::
    (forever (neg CTLv1.nonhalt21926)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76884)) :::
    (forever (neg CTLv1.nonhalt21861)) :::
    (forever (neg CTLv1.nonhalt21151)) :::
    (forever (neg CounterFinned.TM1.nonhalt)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt4)) :::
    (one (pass Eqv_v3.TM230.eqv (root k8350)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt41423)) :::
    (forever (neg CPS_LRU_v3.nonhalt48042)) :::
    (forever (neg IndSBCv1.nonhalt71)) :::
    (forever (pass_no EqvJoin03.TM3656.eqv (neg IndSBCv1.nonhalt71))) :::
    (forever (neg CPS_LRU_v4.nonhalt64783)) :::
    (forever (neg CTLv1.nonhalt7592)) :::
    (forever (pass_no EqvJoin02.TM2016.eqv (neg CTLv1.nonhalt7592))) :::
    (forever (neg NG_v1_Part01.nonhalt11278)) :::
    (forever (neg SOCSS.TM12.nonhalt)) :::
    (forever (neg CTLv1.nonhalt12391)) :::
    (forever (pass_no Eqv_v2.TM1061.eqv (neg CGASv1.nonhalt18))) :::
    (forever (neg FractalType1v2.nonhalt21)) :::
    (forever (neg CTLv1.nonhalt23681)) :::
    (forever (neg Bouncer_v1.TM4.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1704.eqv) (neg CPS_LRU_v4.nonhalt69092))) :::
    (forever (pass_no EqvJoin02.TM1439.eqv (neg Indv3_Part03.nonhalt912))) :::
    (forever (neg NG_v1_Part01.nonhalt11870)) :::
    (forever (neg CPS_LRU_v3.nonhalt46947)) :::
    (forever (neg CPS_LRU_v4.nonhalt68823)) :::
    (forever (neg CTLv2_Part01.nonhalt14)) :::
    (forever (neg CSv1.TM21.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM539.eqv (neg CSv1.TM21.nonhalt))) :::
    (one (pass Eqv_v3.TM495.eqv (root k764)) eq_refl) :::
    k764 :::
    (forever (pass_no EqvJoin04.TM4513.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1950.eqv) (neg SBCv1_6x2_solved.nonhalt26)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4855.eqv) (neg FractalType0.TM40.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4855.eqv) (neg FractalType0.TM40.nonhalt)))) :::
    (forever (neg FARv3.nonhalt129)) :::
    (forever (neg FARv3.nonhalt140)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76888)) :::
    (forever (pass_no EqvJoin04.TM5198.eqv (neg CTLv1.nonhalt21151))) :::
    (forever (neg CTLv2_Part09.nonhalt530)) :::
    (forever (neg CTLv2_Part09.nonhalt533)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1429)) eq_refl) ::: nilC).
Qed.

Lemma part108
    (k55 : Known (TM_from_str (List.nth 3 block125 ""))) : Covers (List.map TM_from_str block108).
Proof.
  exact (
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8)))) :::
    (forever (neg NG_v1_Part02.nonhalt13285)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm138)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8))) :::
    (forever (pass_no EqvJoin02.TM2019.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8))))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm34)) eq_refl) :::
    (one (pos CubicCapHalt_halt24.halt25) eq_refl) :::
    (forever (neg Loop4Mono.TM45.nonhalt)) :::
    (forever (neg RRBAv4.tm1131)) :::
    (forever (pass_no EqvJoin03.TM3657.eqv (neg RRBAv4.tm1131))) :::
    (forever (pass_no EqvJoin03.TM3658.eqv (neg RRBAv4.tm1131))) :::
    (forever (pass_no EqvJoin03.TM3659.eqv (neg RRBAv4.tm1131))) :::
    (forever (neg RRBAv4.tm786)) :::
    (forever (pass_no EqvJoin02.TM2020.eqv (neg RRBAv4.tm786))) :::
    (forever (neg RWL_mod_v4.nonhalt70940)) :::
    (forever (pass_no EqvJoin02.TM2021.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8))))) :::
    (forever (pass_no EqvJoin01.TM2.eqv (neg NG_v1_Part03.nonhalt13561))) :::
    (forever (neg NG_v1_Part01.nonhalt6354)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt42)) :::
    (forever (neg FractalType0.TM14.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4564.eqv (neg FractalType0.TM14.nonhalt))) :::
    (forever (neg FractalType0.TM49.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4816.eqv (neg FractalType0.TM14.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3660.eqv (pass_no EqvJoin04.TM4816.eqv (neg FractalType0.TM14.nonhalt)))) :::
    (forever (neg FractalType0.TM17.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1947.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3651.eqv) (neg FractalType5v2.nonhalt4)))) :::
    (forever (pass_no Eqv_v2.TM399.eqv (neg FARv1_Part01.nonhalt102))) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt33)) :::
    (forever (neg Indv3_Part02.nonhalt411)) :::
    (forever (neg RWL_mod_v3.nonhalt55836)) :::
    (forever (neg RWL_mod_v3.nonhalt56386)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm564)) eq_refl) :::
    (one (pass Eqv_v3.TM18.eqv (root k55)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12041)) :::
    (one (pass EqvJoin02.TM2022.eqv (at_slot (slot RWLAccHaltv3_Part02.tm359))) eq_refl) :::
    (forever (neg CTLv2_Part02.nonhalt107)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76318)) ::: nilC).
Qed.

Lemma part107
    (k863 : Known (TM_from_str (List.nth 51 block107 ""))) : Covers (List.map TM_from_str block107).
Proof.
  exact (
    (forever (pass_no Eqv_v3.TM565.eqv (neg SBCv5.TM17.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3661.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125))))) :::
    (forever (pass_no EqvJoin03.TM3662.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125))))) :::
    (forever (neg CPS_LRU_v3.nonhalt57474)) :::
    (forever (neg FARv4.nonhalt87)) :::
    (forever (pass_no EqvJoin02.TM1440.eqv (neg RWL_mod_v5_First.nonhalt76318))) :::
    (one (pass Eqv_v3.TM595.eqv (pass Eqv_v2.TM1573.eqv (at_slot (slot LongAccHaltv1_Part01_tm12_tm13.tm13)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2538.eqv (neg LongAccv1_Part02_tm28_tm29.tm29))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2500.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1689.eqv) (pass_no Eqv_v2.TM537.eqv (neg FARv4.nonhalt87))))) :::
    (forever (neg RRBAv1_Part01.tm99)) :::
    (forever (pass_no EqvJoin03.TM3663.eqv (neg Indv3_Part02.nonhalt376))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76494)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75750)) :::
    (forever (pass_no EqvJoin04.TM5109.eqv (neg CTLv2_Part02.nonhalt135))) :::
    (forever (neg CTLv2_Part02.nonhalt85)) :::
    (forever (pass_no Eqv_v2.TM2598.eqv (neg CTLCertv1.tm265))) :::
    (forever (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))) :::
    (forever (neg PR96_104Shared.TM96.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM798.eqv) (pass_no EqvJoin02.TM2651.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1971.eqv) (neg RWLAcc_v1.nonhalt5))))) :::
    (forever (neg CTLv2_Part02.nonhalt134)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm59)) eq_refl) :::
    (one (pass EqvJoin02.TM2023.eqv (at_slot (slot UBRRBAHaltv1.tm59))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5110.eqv (neg CTLv2_Part02.nonhalt135))) :::
    (forever (pass_no EqvJoin04.TM5111.eqv (neg CTLv2_Part02.nonhalt135))) :::
    (forever (pass_no EqvJoin04.TM5112.eqv (neg CTLv2_Part02.nonhalt135))) :::
    (forever (pass_no EqvJoin03.TM3664.eqv (neg CTLv2_Part02.nonhalt85))) :::
    (forever (pass_no EqvJoin03.TM3665.eqv (neg CTLv2_Part02.nonhalt85))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM847.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5104.eqv) (neg CTLv2_Part02.nonhalt135)))) :::
    (forever (neg FARv3.nonhalt194)) :::
    (forever (pass_no EqvJoin04.TM4908.eqv (pass_no EqvJoin04.TM5112.eqv (neg CTLv2_Part02.nonhalt135)))) :::
    (forever (neg SBCv2.nonhalt9)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM848.eqv) (neg RWL_mod_v4.nonhalt62024))) :::
    (one (at_slot (slot RWLAccHaltv5.tm349)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt75968)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt41)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt32)) :::
    (forever (pass_no Eqv_v3.TM238.eqv (neg SBCv8.TM29.nonhalt))) :::
    (forever (neg SBCv8.TM29.nonhalt)) :::
    (one (pass Eqv_v2.TM222.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm5))) eq_refl) :::
    (one (pass Eqv_v2.TM1208.eqv (at_slot (slot UBRRBAHaltv2.tm104))) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt59944)) :::
    (forever (neg CGASv1.nonhalt30)) :::
    (forever (neg NG_v1_Part02.nonhalt13166)) :::
    (forever (neg FractalType7v2.TM8.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1429.eqv (neg CGASv1.nonhalt30))) :::
    (forever (pass_no Eqv_v2.TM46.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3819.eqv) (pass_no Eqv_v2.TM855.eqv (neg SBCv2_6x2_solved.nonhalt96))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt328)) :::
    (forever (neg SBCv3.TM13.nonhalt)) :::
    (forever (neg Indv3_Part03.nonhalt819)) :::
    (forever (neg Indv3_Part04.nonhalt1093)) :::
    (forever (pass_no EqvJoin02.TM2025.eqv (neg Indv3_Part04.nonhalt1093))) :::
    k863 :::
    (forever (pass_no EqvJoin02.TM2026.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (forever (neg NG_v1_Part01.nonhalt11470)) :::
    (forever (pass_no Eqv_v3.TM544.eqv (pass_no Eqv_v3.TM545.eqv (neg Sk17.TM4.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3666.eqv (neg NG_v1_Part01.nonhalt11470))) :::
    (forever (neg NG_v1_Part01.nonhalt11656)) :::
    (forever (neg RRBAv1_Part01.tm134)) :::
    (forever (neg RRBAv4.tm1737)) :::
    (forever (pass_no EqvJoin03.TM3667.eqv (neg RRBAv4.tm1737))) :::
    (forever (pass_no EqvJoin03.TM3668.eqv (neg RRBAv4.tm1737))) :::
    (forever (pass_no EqvJoin03.TM3669.eqv (neg RRBAv4.tm1737))) ::: nilC).
Qed.

Lemma part106
    (D : IncrementDecided) : Covers (List.map TM_from_str block106).
Proof.
  exact (
    (forever (pass_no EqvJoin03.TM3670.eqv (neg NG_v1_Part01.nonhalt11588))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))) :::
    (forever (pass_no EqvJoin02.TM2027.eqv (neg FractalBEC.nonhalt3))) :::
    (one (decided_at 1 D eq_refl) eq_refl) :::
    (one (pos Loop4Mono_v6.TM2.halt) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))) :::
    (forever (pass_no EqvJoin02.TM2029.eqv (neg NG_v1_Part01.nonhalt9199))) :::
    (forever (neg NG_v1_Part01.nonhalt11952)) :::
    (forever (neg NG_v1_Part01.nonhalt9666)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm265)) eq_refl) :::
    (one (pass EqvJoin04.TM4646.eqv (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (forever (neg Indv3_Part04.nonhalt999)) :::
    (forever (pass_no EqvJoin02.TM2034.eqv (neg RWL_mod_v5_First.nonhalt75750))) :::
    (forever (neg CTLv2_Part02.nonhalt137)) :::
    (forever (pass_no EqvJoin01.TM3.eqv (pass_no EqvJoin02.TM2034.eqv (neg RWL_mod_v5_First.nonhalt75750)))) :::
    (forever (pass_no EqvJoin02.TM1919.eqv (pass_no EqvJoin02.TM1914.eqv (neg CPS_LRU_v4.nonhalt67100)))) :::
    (forever (pass_no Eqv_v3.TM309.eqv (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt)))) :::
    (forever (neg NG_v1_Part01.nonhalt12137)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2335.eqv) (pass_no Eqv_v2.TM347.eqv (neg SBCv2_6x2_solved.nonhalt87)))) :::
    (forever (neg CTLv1.nonhalt1637)) :::
    (forever (neg CTLv1.nonhalt3053)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt155)) ::: nilC).
Qed.

Lemma part105
    (k919 : Known (TM_from_str (List.nth 23 block105 "")))
    (k9995 : Known (TM_from_str (List.nth 306 block041 "")))
    (k9688 : Known (TM_from_str (List.nth 282 block042 "")))
    (k977 : Known (TM_from_str (List.nth 81 block105 ""))) : Covers (List.map TM_from_str block105).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv1.tm2630)) eq_refl) :::
    (one (pass EqvJoin02.TM2036.eqv (pass EqvJoin01.TM432.eqv (pass (@iff_sym _ _ EqvJoin04.TM4639.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))))) eq_refl) :::
    (one (pass EqvJoin01.TM745.eqv (pass EqvJoin04.TM4646.eqv (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm537)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2037.eqv) (pass EqvJoin01.TM745.eqv (pass EqvJoin04.TM4646.eqv (at_slot (slot RWLAccHaltv3_Part02.tm401))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2038.eqv) (pass EqvJoin01.TM745.eqv (pass EqvJoin04.TM4646.eqv (at_slot (slot RWLAccHaltv3_Part02.tm401))))) eq_refl) :::
    (one (pass EqvJoin02.TM2039.eqv (pass EqvJoin01.TM891.eqv (pass (@iff_sym _ _ EqvJoin02.TM1980.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))))) eq_refl) :::
    (one (pass EqvJoin02.TM1441.eqv (at_slot (slot RWLAccHaltv1.tm2630))) eq_refl) :::
    (forever (neg SqrtSk17Like.TM3.nonhalt)) :::
    (forever (neg Indv5_Part01.nonhalt6)) :::
    (forever (neg TCv2_Part06.tm49)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt130)) :::
    (forever (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130))) :::
    (forever (neg RRBAv3.tm318)) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2538.eqv) (at_slot (slot RWLAccHaltv4_Part01.tm242))) eq_refl) :::
    (forever (neg RRBAv4.tm1460)) :::
    (forever (pass_no EqvJoin03.TM3675.eqv (neg RRBAv4.tm1460))) :::
    (forever (pass_no EqvJoin03.TM3676.eqv (neg RRBAv4.tm1460))) :::
    (forever (pass_no EqvJoin03.TM3677.eqv (neg RRBAv4.tm1460))) :::
    (forever (pass_no EqvJoin03.TM3678.eqv (neg RRBAv4.tm1460))) :::
    (forever (pass_no EqvJoin03.TM3679.eqv (neg RRBAv4.tm1460))) :::
    (forever (neg CPS_LRU_v3.nonhalt40484)) :::
    (forever (neg CPS_LRU_v4.nonhalt68188)) :::
    k919 :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm270)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_TailWord.TailWord.eqv) (root k9995)) eq_refl) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt2)) :::
    (forever (neg SBCv3.TM127.nonhalt)) :::
    (forever (neg SBCv3.TM126.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75861)) :::
    (one (pass EqvJoin02.TM2043.eqv (pass EqvJoin02.TM2039.eqv (pass EqvJoin01.TM891.eqv (pass (@iff_sym _ _ EqvJoin02.TM1980.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))))) eq_refl) :::
    (forever (neg SOCv2_6x2_solved.nonhalt94)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1030.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1956.eqv) (neg SOCv2_6x2_solved.nonhalt13)))) :::
    (forever (pass_no Eqv_v2.TM2380.eqv (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (neg CTLv1.nonhalt11296)) :::
    (one (at_slot (slot RWLAccHaltv9_Short.tm5)) eq_refl) :::
    (one (pass EqvJoin03.TM3680.eqv (at_slot (slot RWLAccHaltv9_Short.tm5))) eq_refl) :::
    (forever (neg SOBCv3.TM21.nonhalt)) :::
    (one (pass Eqv_v3.TM54.eqv (pass Eqv_v3.TM55.eqv (root k9688))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12858)) :::
    (forever (neg Loop4v1.TM32.nonhalt)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt167)) :::
    (forever (pass_no EqvJoin02.TM2044.eqv (neg SBCv2_6x2_solved.nonhalt167))) :::
    (forever (pass_no EqvJoin02.TM1442.eqv (pass_no EqvJoin02.TM2044.eqv (neg SBCv2_6x2_solved.nonhalt167)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm563)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm223)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt66438)) :::
    (one (pass EqvJoin04.TM4819.eqv (at_slot (slot RWLAccHaltv3_Part01.tm223))) eq_refl) :::
    (one (pass EqvJoin03.TM3681.eqv (at_slot (slot RWLAccHaltv3_Part01.tm223))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11070)) :::
    (forever (neg NG_v1_Part01.nonhalt11009)) :::
    (forever (pass_no Eqv_v2.TM752.eqv (pass_no EqvJoin02.TM1442.eqv (pass_no EqvJoin02.TM2044.eqv (neg SBCv2_6x2_solved.nonhalt167))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1655.eqv) (pass_no EqvJoin02.TM2044.eqv (neg SBCv2_6x2_solved.nonhalt167)))) :::
    (forever (neg IndBECv1.Others.nonhalt27)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2832.eqv) (neg RWL_mod_v4.nonhalt65911))) :::
    (forever (pass_no EqvJoin02.TM2045.eqv (neg SBCv2_6x2_solved.nonhalt167))) :::
    (forever (neg BGASv2.TM9.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt66813)) :::
    (forever (neg BGASv2.TM7.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1909.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1936.eqv) (neg RWL_mod_v5_Part04.nonhalt77273)))) :::
    (forever (neg FractalType0.TM27.nonhalt)) :::
    (forever (neg CTLv2_Part10_nonhalt570.nonhalt572)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77289)) :::
    (forever (neg CTLv2_Part09.nonhalt553)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76131)) :::
    (forever (pass_no EqvJoin01.TM4.eqv (neg RWL_mod_v5_First.nonhalt75750))) :::
    (forever (pass_no EqvJoin02.TM2046.eqv (neg CTLv2_Part02.nonhalt137))) :::
    (forever (pass_no EqvJoin02.TM2047.eqv (neg NG_v1_Part01.nonhalt9199))) :::
    (forever (neg CTLv2_Part02.nonhalt131)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4817.eqv) (neg CTLv2_Part02.nonhalt107))) :::
    (forever (neg CTLv2_Part02.nonhalt104)) :::
    (forever (pass_no EqvJoin01.TM530.eqv (pass_no EqvJoin02.TM2003.eqv (neg NG_v1_Part01.nonhalt9199)))) :::
    (forever (pass_no EqvJoin02.TM2048.eqv (pass_no EqvJoin04.TM4635.eqv (neg NG_v1_Part01.nonhalt9199)))) :::
    (forever (pass_no EqvJoin02.TM2049.eqv (neg NG_v1_Part01.nonhalt9199))) :::
    (forever (pass_no EqvJoin01.TM531.eqv (pass_no EqvJoin04.TM4635.eqv (neg NG_v1_Part01.nonhalt9199)))) :::
    (forever (pass_no EqvJoin01.TM532.eqv (neg NG_v1_Part01.nonhalt9199))) :::
    (forever (neg CTLv2_Part02.nonhalt103)) :::
    (forever (neg NG_v1_Part01.nonhalt11477)) :::
    (forever (neg IndSBCv1.nonhalt31)) :::
    (forever (neg CTLv1.nonhalt3020)) :::
    (forever (neg CTLv1.nonhalt4936)) :::
    k977 :::
    (forever (neg CTLv2_Part08.nonhalt454)) :::
    (forever (pass_no EqvJoin01.TM5.eqv (neg TCv1_Part01.tm166))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm71)) eq_refl) :::
    (one (pass EqvJoin01.TM891.eqv (pass (@iff_sym _ _ EqvJoin02.TM1980.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (one (pass EqvJoin01.TM746.eqv (pass (@iff_sym _ _ EqvJoin02.TM1977.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12440)) :::
    (one (pass EqvJoin02.TM2050.eqv (at_slot (slot RWLAccHaltv2_First.tm71))) eq_refl) :::
    (forever (neg FARv3.nonhalt209)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt78)) :::
    (forever (neg NG_v1_Part01.nonhalt11333)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77232)) :::
    (forever (neg NG_v1_Part01.nonhalt12238)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76986)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm130)) eq_refl) ::: nilC).
Qed.

Lemma part104
    (k1024 : Known (TM_from_str (List.nth 32 block104 "")))
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k1043 : Known (TM_from_str (List.nth 51 block104 ""))) : Covers (List.map TM_from_str block104).
Proof.
  exact (
    (forever (neg SOC_2_3_v1.TM75.nonhalt)) :::
    (forever (neg SOC_2_3_v1.TM79.nonhalt)) :::
    (forever (neg Indv1.nonhalt2310)) :::
    (forever (neg Indv3_Part02.nonhalt375)) :::
    (forever (neg NG_v1_Part01.nonhalt11168)) :::
    (forever (neg CTLv2_Part03.nonhalt155)) :::
    (one (pass Eqv_v2.TM2196.eqv (pos SOBCv6.TM11.halt)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77024)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77034)) :::
    (forever (neg CTLv1.nonhalt22853)) :::
    (forever (neg CTLv1.nonhalt24348)) :::
    (forever (neg CTLv1.nonhalt24332)) :::
    (forever (pass_no EqvJoin03.TM3683.eqv (neg CTLv1.nonhalt24348))) :::
    (forever (pass_no EqvJoin03.TM3684.eqv (neg CTLv1.nonhalt24332))) :::
    (forever (pass_no EqvJoin03.TM3685.eqv (neg CTLv1.nonhalt24348))) :::
    (forever (neg CTLv1.nonhalt24140)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1650.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5163.eqv) (pass_no Eqv_v2.TM1175.eqv (neg FARv4.nonhalt93))))) :::
    (forever (pass_no Eqv_v2.TM982.eqv (neg FARv4.nonhalt93))) :::
    (one (pass EqvJoin04.TM4648.eqv (pass Eqv_v2.TM2196.eqv (pos SOBCv6.TM11.halt))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM315.eqv (neg FractalInv_v2.TM4.nonhalt))) :::
    (forever (neg RWL_mod_v3.nonhalt56726)) :::
    (forever (neg FARv4.nonhalt88)) :::
    (forever (pass_no EqvJoin03.TM3686.eqv (neg FARv4.nonhalt88))) :::
    (forever (neg IndBECv1.Others.nonhalt18)) :::
    (one (pass Eqv_v2.TM1440.eqv (at_slot (slot UBRRBAHaltv2.tm9))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10787)) :::
    (forever (neg RGRv1.nonhalt2)) :::
    (forever (pass_no Eqv_v2.TM1066.eqv (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))) :::
    (forever (pass_no Eqv_v2.TM1331.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2078.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM455.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2077.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2)))))) :::
    (forever (pass_no EqvJoin04.TM5051.eqv (neg Indv3_Part02.nonhalt375))) :::
    (forever (neg NG_v1_Part01.nonhalt11108)) :::
    k1024 :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt7)) :::
    (forever (pass_no EqvJoin03.TM3687.eqv (neg FARv4.nonhalt88))) :::
    (forever (pass_no EqvJoin03.TM3688.eqv (neg FARv4.nonhalt88))) :::
    (forever (neg NG_v1_Part01.nonhalt10365)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77109)) :::
    (forever (neg NG_v1_Part01.nonhalt11973)) :::
    (forever (pass_no EqvJoin03.TM3689.eqv (neg NG_v1_Part01.nonhalt11973))) :::
    (one (pass Eqv_v2.TM1052.eqv (pass Eqv_v3.TM537.eqv (pass Eqv_v3.TM538.eqv (pass Eqv_WordPairs.TM77.eqv (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151)))))) eq_refl) :::
    (forever (neg SOC_2_3_v1.TM202.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2051.eqv (neg SOC_2_3_v1.TM202.nonhalt))) :::
    (forever (neg SqrBell.TM3.nonhalt)) :::
    (forever (neg FARv1_Part02.nonhalt132)) :::
    (forever (neg NG_v1_Part01.nonhalt9545)) :::
    (forever (pass_no EqvJoin04.TM4514.eqv (neg NG_v1_Part02.nonhalt12858))) :::
    (forever (neg SBCv6.TM4.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt60382)) :::
    (forever (neg IndBGAS_Part01.nonhalt51)) :::
    (forever (neg IndBGAS_Part01.nonhalt50)) :::
    k1043 :::
    (forever (neg SOC199.TM132.nonhalt)) :::
    (forever (neg SOCSSv3.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3690.eqv (neg RRBAv10.tm91))) :::
    (forever (pass_no EqvJoin03.TM3691.eqv (neg RRBAv10.tm132))) :::
    (forever (neg NG_v1_Part02.nonhalt12872)) :::
    (forever (pass_no EqvJoin03.TM3692.eqv (neg NG_v1_Part01.nonhalt9666))) :::
    (forever (pass_no EqvJoin03.TM3693.eqv (neg NG_v1_Part01.nonhalt9666))) :::
    (forever (neg FIBv2.TM3.nonhalt)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt97)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM844.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2079.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1702.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2080.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2)))))) :::
    (forever (pass_no Eqv_v2.TM2501.eqv (neg SBCv2_6x2_solved.nonhalt5))) :::
    (forever (pass_no Eqv_v2.TM1918.eqv (neg SBCv2_6x2_solved.nonhalt177))) :::
    (forever (pass_no Eqv_v2.TM1524.eqv (neg SBCv2_6x2_solved.nonhalt70))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt93)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt19)) :::
    (forever (pass_no Eqv_v2.TM2185.eqv (pass_no EqvJoin04.TM4712.eqv (pass_no Eqv_v2.TM783.eqv (neg SBCv2_6x2_solved.nonhalt93))))) :::
    (forever (pass_no Eqv_v2.TM1617.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4713.eqv) (pass_no EqvJoin04.TM4922.eqv (pass_no Eqv_v2.TM2373.eqv (neg SBCv2_6x2_solved.nonhalt19)))))) :::
    (forever (pass_no Eqv_v2.TM1239.eqv (pass_no EqvJoin04.TM4922.eqv (pass_no Eqv_v2.TM2373.eqv (neg SBCv2_6x2_solved.nonhalt19))))) :::
    (forever (neg Sk17.Skelet17_v6.nonhalt)) :::
    (forever (neg BECv1_6x2_solved.nonhalt101)) :::
    (forever (neg BLECv3z.TM17.nonhalt)) :::
    (forever (neg RWL_mod_v2.nonhalt21545)) :::
    (forever (neg M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM502.eqv (neg M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.TM1.nonhalt))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt48)) ::: nilC).
Qed.

Lemma part103
    (k8819 : Known (TM_from_str (List.nth 293 block047 "")))
    (k1132 : Known (TM_from_str (List.nth 62 block103 "")))
    (k6890 : Known (TM_from_str (List.nth 126 block058 ""))) : Covers (List.map TM_from_str block103).
Proof.
  exact (
    (forever (neg BECv1_6x2_solved.nonhalt121)) :::
    (forever (pass_no Eqv_v2.TM1033.eqv (neg RRBAv3.tm445))) :::
    (forever (neg FARv1_Part01.nonhalt109)) :::
    (forever (neg Indv1.nonhalt2111)) :::
    (forever (neg SBCv8.TM33.nonhalt)) :::
    (one (pos PR_ChaoticBell4.TM1.halt) eq_refl) :::
    (one (pass Eqv_Misc_v2.TM76.eqv (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt)))) eq_refl) :::
    (one (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt))) eq_refl) :::
    (one (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM301.eqv (pass Eqv_v3.TM302.eqv (pass Eqv_Misc_v2.TM76.eqv (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt)))))) eq_refl) :::
    (one (pos PR_ChaoticBell4.TM3.halt) eq_refl) :::
    (one (pass Eqv_v3.TM300.eqv (pass Eqv_v3.TM301.eqv (pass Eqv_v3.TM302.eqv (pass Eqv_Misc_v2.TM76.eqv (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt))))))) eq_refl) :::
    (one (pass Eqv_v3.TM592.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt))) eq_refl) :::
    (one (pass Eqv_v3.TM297.eqv (pass Eqv_v3.TM298.eqv (pass Eqv_v3.TM299.eqv (pos PR_ChaoticBell4.TM2.halt)))) eq_refl) :::
    (one (pass Eqv_v3.TM299.eqv (pos PR_ChaoticBell4.TM2.halt)) eq_refl) :::
    (one (pos PR_ChaoticBell4.TM2.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1176.eqv (neg RRBAv1_Part01.tm87))) :::
    (forever (neg FractalInv_v2.TM1.nonhalt)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt60)) :::
    (forever (neg CTLv1.nonhalt24508)) :::
    (forever (pass_no Eqv_v2.TM1091.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1831.eqv) (pass_no EqvJoin03.TM3487.eqv (neg BECv1_6x2_solved.nonhalt84))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM533.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM529.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3619.eqv) (pass_no EqvJoin01.TM831.eqv (neg CTLv1.nonhalt24508)))))) :::
    (forever (pass_no EqvJoin01.TM6.eqv (neg CTLv1.nonhalt24508))) :::
    (forever (neg SOC_2_3_v1.TM74.nonhalt)) :::
    (forever (neg IndBECv1.Others.nonhalt14)) :::
    (one (at_slot (slot RWLAccHaltv1.tm258)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM970.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2530.eqv) (pass EqvJoin01.TM892.eqv (at_slot (slot RWLAccHaltv1.tm258))))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77129)) :::
    (forever (neg CPS_LRU_v4.nonhalt68820)) :::
    (forever (pass_no EqvJoin03.TM3694.eqv (neg SBCv1_6x2_solved.nonhalt78))) :::
    (forever (pass_no EqvJoin04.TM4649.eqv (neg SBCv1_6x2_solved.nonhalt78))) :::
    (forever (neg NG_v1_Part01.nonhalt9319)) :::
    (forever (neg SBCv3.TM117.nonhalt)) :::
    (forever (neg SBCv3.TM116.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm487)) eq_refl) :::
    (one (pass EqvJoin03.TM3695.eqv (at_slot (slot RWLAccHaltv3_Part02.tm487))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm283)) eq_refl) :::
    (one (pass Eqv_v2.TM26.eqv (root k8819)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1061.eqv (neg NG_v1_Part01.nonhalt8902))) :::
    (forever (pass_no Eqv_v2.TM1163.eqv (neg HLv2_Part01.nonhalt54))) :::
    (forever (pass_no EqvJoin02.TM2052.eqv (pass_no Eqv_v2.TM1163.eqv (neg HLv2_Part01.nonhalt54)))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt8)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt6)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt76)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt74)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt75)) :::
    (forever (pass_no EqvJoin04.TM4621.eqv (neg FractalType1v1_6x2_solved.nonhalt75))) :::
    (forever (neg CTLv1.nonhalt16584)) :::
    (forever (neg CPS_LRU_v4.nonhalt68051)) :::
    (forever (neg M_1RB1RB_0LC0LD_0LE1LD_1LB0RE_1RA0RF_1RDHHH.nonhalt)) :::
    (forever (neg CTLv1.nonhalt18651)) :::
    (forever (neg IndBGAS_Part01.nonhalt133)) :::
    (forever (neg CPS_LRU_v4.nonhalt67346)) :::
    (forever (neg TCv1_Part01.tm42)) :::
    (forever (neg NG_v1_Part04.nonhalt13714)) :::
    (forever (neg NG_v1_Part04.nonhalt13720)) :::
    (forever (neg NG_v1_Part04.nonhalt13718)) :::
    (forever (neg CTLv1.nonhalt16857)) :::
    (forever (pass_no EqvJoin04.TM4551.eqv (neg BECv1_6x2_solved.nonhalt121))) :::
    (forever (neg CTLv1.nonhalt11270)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76953)) :::
    (forever (neg RWL_mod_v5_Part05.nonhalt77293)) :::
    k1132 :::
    (forever (neg BECv6.TM2.nonhalt)) :::
    (one (pass Eqv_v2.TM1454.eqv (pass Eqv_v3.TM453.eqv (pos M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.halt))) eq_refl) :::
    (one (pass Eqv_v3.TM452.eqv (pass Eqv_v3.TM453.eqv (pos M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.halt))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM573.eqv (neg FractalType0.TM28.nonhalt))) :::
    (forever (neg FractalType0.TM46.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76000)) :::
    (forever (pass_no EqvJoin03.TM3696.eqv (neg RWL_mod_v5_First.nonhalt76000))) :::
    (forever (neg Indv3_Part01.nonhalt62)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM570.eqv) (pass_no EqvJoin02.TM2765.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000)))))) :::
    (forever (pass_no EqvJoin03.TM3697.eqv (neg RWL_mod_v5_First.nonhalt76000))) :::
    (forever (pass_no EqvJoin01.TM7.eqv (pass_no EqvJoin03.TM3696.eqv (neg RWL_mod_v5_First.nonhalt76000)))) :::
    (forever (neg Loop3v2.TM3.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1251.eqv (neg Loop3v2.TM2.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt))) :::
    (forever (neg SBCv4.TM17.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt10537)) :::
    (forever (pass_no EqvJoin02.TM1443.eqv (neg NG_v1_Part01.nonhalt10537))) :::
    (forever (pass_no Eqv_v2.TM2481.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1936.eqv) (neg RWL_mod_v5_Part04.nonhalt77273)))) :::
    (one (pass Eqv_v2.TM561.eqv (pos SOC_2_3_v5.TM68.halt)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12524)) :::
    (forever (neg BECv1_6x2_solved.nonhalt79)) :::
    (forever (neg FARv1_Part01.nonhalt118)) :::
    (forever (neg RWL_mod_v4.nonhalt68503)) :::
    (forever (neg BECv1_6x2_solved.nonhalt131)) :::
    (forever (neg BECv1_6x2_solved.nonhalt0)) :::
    (forever (pass_no EqvJoin03.TM3698.eqv (neg BECv1_6x2_solved.nonhalt0))) :::
    (forever (neg Indv3_Part04.nonhalt992)) :::
    (one (pass Eqv_v2.TM482.eqv (root k6890)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1072.eqv (pass_no Eqv_v3.TM153.eqv (pass_no Eqv_v3.TM154.eqv (neg SOMDC_Class1.TM47.nonhalt))))) :::
    (forever (neg Loop4Mono.TM46.nonhalt)) :::
    (one (pos SOC_2_3_v4.TM71.halt) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76349)) :::
    (forever (neg CTLv1.nonhalt18491)) :::
    (forever (neg NG_v1_Part02.nonhalt13142)) :::
    (forever (pass_no Eqv_v2.TM1683.eqv (neg CTLv2_Tail.nonhalt615))) :::
    (forever (neg Indv6.tm95)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm503)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM8.eqv (neg RWL_mod_v5_First.nonhalt76349))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm28)) eq_refl) :::
    (forever (neg CTLv2_Tail.nonhalt610)) :::
    (forever (pass_no EqvJoin04.TM4650.eqv (neg CTLv2_Tail.nonhalt610))) :::
    (forever (pass_no EqvJoin02.TM2054.eqv (pass_no EqvJoin04.TM4650.eqv (neg CTLv2_Tail.nonhalt610)))) :::
    (forever (neg NG_v1_Part01.nonhalt12253)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt37)) :::
    (forever (neg RWLAcc_v2_Part02.nonhalt46)) :::
    (forever (pass_no EqvJoin03.TM3699.eqv (neg RWLAcc_v2_Part01.nonhalt37))) :::
    (forever (neg Indv6.tm386)) ::: nilC).
Qed.

Lemma part102
    (k1186 : Known (TM_from_str (List.nth 6 block102 "")))
    (k1215 : Known (TM_from_str (List.nth 35 block102 "")))
    (k1226 : Known (TM_from_str (List.nth 46 block102 "")))
    (k1227 : Known (TM_from_str (List.nth 47 block102 "")))
    (k165 : Known (TM_from_str (List.nth 36 block122 ""))) : Covers (List.map TM_from_str block102).
Proof.
  exact (
    (forever (neg CPS_LRU_v4.nonhalt64051)) :::
    (forever (neg Indv3_Part04.nonhalt1299)) :::
    (forever (pass_no EqvJoin03.TM3700.eqv (neg Indv3_Part04.nonhalt1299))) :::
    (forever (neg RWL_mod_v4.nonhalt72475)) :::
    (forever (neg CTLv2_Tail.nonhalt615)) :::
    (forever (neg FractalType1v3.TM8.nonhalt)) :::
    k1186 :::
    (one (at_slot (slot UBRRBAHaltv2.tm83)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4820.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3703.eqv) (neg IndSBCv1.nonhalt5)))) :::
    (forever (pass_no EqvJoin01.TM968.eqv (neg FARv3.nonhalt194))) :::
    (forever (neg Indv3_Part03.nonhalt924)) :::
    (forever (neg Indv5_Part01.nonhalt10)) :::
    (forever (pass_no EqvJoin03.TM3701.eqv (neg Indv5_Part01.nonhalt10))) :::
    (forever (neg FractalType6.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4622.eqv (neg FractalType1v1_6x2_solved.nonhalt75))) :::
    (forever (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))) :::
    (forever (neg SBCv3.TM94.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))))) :::
    (forever (neg Long56.TM4.nonhalt)) :::
    (one (pass Eqv_v3.TM302.eqv (pass Eqv_Misc_v2.TM76.eqv (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt))))) eq_refl) :::
    (one (pass Eqv_v3.TM303.eqv (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1407.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3093.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no EqvJoin02.TM2055.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM332.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM549.eqv) (pass_no EqvJoin04.TM4440.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))) :::
    (forever (pass_no EqvJoin02.TM2056.eqv (neg SBCv3.TM94.nonhalt))) :::
    (one (pass Eqv_v2.TM1570.eqv (pass Eqv_v3.TM591.eqv (pass Eqv_v2.TM1661.eqv (pass Eqv_v3.TM300.eqv (pass Eqv_v3.TM301.eqv (pass Eqv_v3.TM302.eqv (pass Eqv_Misc_v2.TM76.eqv (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt)))))))))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt71574)) :::
    (forever (pass_no Eqv_v2.TM1199.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3091.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no EqvJoin02.TM2057.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM344.eqv) (pass_no EqvJoin04.TM4804.eqv (pass_no Eqv_v2.TM24.eqv (pass_no EqvJoin02.TM2062.eqv (neg FractalType6.TM8.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM633.eqv) (pass_no Eqv_v2.TM2667.eqv (neg Sk17.Skelet17.nonhalt)))) :::
    (one (pos M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.halt) eq_refl) :::
    (one (pass Eqv_v3.TM451.eqv (pass Eqv_v3.TM452.eqv (pass Eqv_v3.TM453.eqv (pos M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.halt)))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm22)) eq_refl) :::
    k1215 :::
    (forever (pass_no Eqv_v2.TM120.eqv (neg BGASv2.TM8.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM553.eqv) (neg CPS_LRU_v4.nonhalt66419))) :::
    (forever (neg RRBAv4.tm211)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt57)) :::
    (forever (neg CGASv1.nonhalt28)) :::
    (forever (pass_no EqvJoin04.TM5042.eqv (neg CGASv1.nonhalt28))) :::
    (forever (pass_no EqvJoin02.TM2058.eqv (neg CGASv1.nonhalt28))) :::
    (forever (neg SBCv2.nonhalt7)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1111)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2419.eqv (neg BMO7.nonhalt))) :::
    k1226 :::
    k1227 :::
    (one (pass EqvJoin02.TM1444.eqv (at_slot (slot RWLAccHaltv1.tm1111))) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt43036)) :::
    (forever (neg NG_v1_Part01.nonhalt11731)) :::
    (forever (neg Indv5_Part01.nonhalt33)) :::
    (forever (neg BGASv2.TM3.nonhalt)) :::
    (one (pass Eqv_v3.TM210.eqv (at_slot (slot LongAccHaltv1_Part01_tm10.tm10))) eq_refl) :::
    (forever (neg BGASv2.TM5.nonhalt)) :::
    (forever (neg HLv2_Part02.nonhalt65)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1353.eqv) (pass_no EqvJoin03.TM3512.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3513.eqv) (pass_no Eqv_v2.TM2240.eqv (neg HLv2_Part02.nonhalt65)))))) :::
    (forever (neg RRBAv1_Part01.tm89)) :::
    (forever (neg CPS_LRU_v4.nonhalt69098)) :::
    (forever (neg NG_v1_Part01.nonhalt11648)) :::
    (one (at_slot (slot RWLAccHaltv1.tm967)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt65804)) :::
    (one (at_slot (slot RWLAccHaltv6.tm94)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9652)) :::
    (forever (pass_no Eqv_v2.TM551.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3513.eqv) (pass_no Eqv_v2.TM2240.eqv (neg HLv2_Part02.nonhalt65))))) :::
    (forever (neg CPS_LRU_v4.nonhalt68985)) :::
    (forever (pass_no EqvJoin02.TM1445.eqv (neg FractalType1v1_6x2_solved.nonhalt57))) :::
    (forever (neg CTLv1.nonhalt11936)) :::
    (forever (pass_no EqvJoin03.TM3702.eqv (neg CTLv1.nonhalt11936))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm659)) eq_refl) :::
    (one (pass Eqv_RegularPairs.TM104.eqv (root k165)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM695.eqv (neg FractalType1v1_6x2_solved.nonhalt10))) :::
    (forever (neg Sk17.TM3.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt7)) :::
    (forever (neg TCv1_Part01.tm240)) :::
    (forever (pass_no Eqv_v2.TM960.eqv (neg IndSBCv1.nonhalt4))) :::
    (forever (pass_no Eqv_v2.TM2561.eqv (neg SBCv7.TM30.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv5.tm379)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2141.eqv (neg IndSBCv1.nonhalt78))) :::
    (forever (neg IndSBCv1.nonhalt5)) :::
    (forever (pass_no Eqv_v2.TM950.eqv (neg SBCv2_6x2_solved.nonhalt57))) :::
    (forever (pass_no EqvJoin03.TM3704.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3703.eqv) (neg IndSBCv1.nonhalt5)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt31)) :::
    (forever (neg BGASv2.TM2.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2059.eqv) (pass_no EqvJoin04.TM4565.eqv (neg Indv3_Part03.nonhalt745)))) ::: nilC).
Qed.

Lemma part101
    (k55 : Known (TM_from_str (List.nth 3 block125 "")))
    (k8350 : Known (TM_from_str (List.nth 40 block048 "")))
    (k1346 : Known (TM_from_str (List.nth 81 block101 "")))
    (k1387 : Known (TM_from_str (List.nth 122 block101 ""))) : Covers (List.map TM_from_str block101).
Proof.
  exact (
    (forever (neg RWL_mod_v4.nonhalt75452)) :::
    (forever (pass_no Eqv_v2.TM2671.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2667.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM543.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM55.eqv (neg RRBAv4.tm211))) :::
    (one (pass Eqv_v2.TM1850.eqv (at_slot (slot RWLAccHaltv6.tm129))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4821.eqv) (neg FARv2.nonhalt8))) :::
    (forever (neg FARv2.nonhalt8)) :::
    (forever (pass_no EqvJoin02.TM1446.eqv (neg Indv3_Part03.nonhalt745))) :::
    (forever (neg Loop3v2.TM12.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75884)) :::
    (forever (pass_no EqvJoin04.TM4565.eqv (neg Indv3_Part03.nonhalt745))) :::
    (forever (pass_no EqvJoin04.TM4654.eqv (neg Indv3_Part03.nonhalt745))) :::
    (forever (neg CTLv2_Part01.nonhalt12)) :::
    (forever (pass_no EqvJoin02.TM2060.eqv (neg CTLv2_Part01.nonhalt12))) :::
    (forever (pass_no EqvJoin02.TM2061.eqv (neg FractalType6.TM8.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2062.eqv (neg FractalType6.TM8.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt11016)) :::
    (one (pass EqvJoin01.TM9.eqv (at_slot (slot RWLAccHaltv1.tm1111))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM10.eqv (neg RWL_mod_v3.nonhalt45671))) :::
    (forever (neg SBCv2.nonhalt0)) :::
    (forever (pass_no Eqv_v2.TM2489.eqv (neg SBCv2.nonhalt7))) :::
    (forever (neg SBCv8.TM7.nonhalt)) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt3)) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt11)) :::
    (one (pass Eqv_v2.TM209.eqv (at_slot (slot RWLAccHaltv2_First.tm2))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm167)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2063.eqv (neg SBCv2.nonhalt2))) :::
    (forever (pass_no Eqv_v2.TM400.eqv (neg SBCv2.nonhalt2))) :::
    (forever (neg SBCv2.nonhalt6)) :::
    (one (pass Eqv_v2.TM999.eqv (at_slot (slot RWLAccHaltv6.tm145))) eq_refl) :::
    (one (pass Eqv_v2.TM594.eqv (pass EqvJoin03.TM3276.eqv (at_slot (slot RWLAccHaltv6.tm145)))) eq_refl) :::
    (one (pass Eqv_v3.TM14.eqv (pass Eqv_v3.TM15.eqv (pass Eqv_v3.TM16.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55)))))) eq_refl) :::
    (one (pass Eqv_v2.TM1164.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM11.eqv (neg Indv6.tm366))) :::
    (forever (neg NG_v1_Part02.nonhalt12884)) :::
    (forever (neg CTLv2_Part08.nonhalt504)) :::
    (forever (neg NG_v1_Part02.nonhalt13013)) :::
    (forever (pass_no Eqv_v2.TM2364.eqv (neg IndBGAS_Part01.nonhalt130))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt11)) :::
    (forever (neg FractalType1v2.nonhalt4)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt56)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt54)) :::
    (forever (neg CTLv1.nonhalt19257)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt68)) :::
    (forever (pass_no EqvJoin02.TM2064.eqv (neg CTLv1.nonhalt19257))) :::
    (forever (pass_no EqvJoin02.TM2065.eqv (neg CTLv1.nonhalt19257))) :::
    (one (pass Eqv_v2.TM1143.eqv (at_slot (slot RWLAccHaltv2_First.tm161))) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt52009)) :::
    (one (at_slot (slot RWLAccHaltv6.tm1)) eq_refl) :::
    (one (pos CubicCapHalt_halt24.halt3) eq_refl) :::
    (one (pass EqvJoin02.TM2066.eqv (at_slot (slot RWLAccHaltv6.tm1))) eq_refl) :::
    (one (pass EqvJoin02.TM2067.eqv (at_slot (slot RWLAccHaltv6.tm1))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2068.eqv (neg FractalType1v1_6x2_solved.nonhalt54))) :::
    (forever (pass_no EqvJoin02.TM2069.eqv (neg CTLv1.nonhalt1637))) :::
    (forever (pass_no EqvJoin02.TM2070.eqv (neg CTLv1.nonhalt3053))) :::
    (one (pass Eqv_v2.TM796.eqv (root k8350)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt103)) :::
    (one (pass EqvJoin03.TM3705.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283))) eq_refl) :::
    (one (pass EqvJoin03.TM3706.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283))) eq_refl) :::
    (one (pass EqvJoin03.TM3707.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2071.eqv (pass_no Eqv_v2.TM848.eqv (neg BECv1_6x2_solved.nonhalt41)))) :::
    (forever (neg NG_v1_Part01.nonhalt11852)) :::
    (forever (neg CTLv1.nonhalt24117)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm96)) eq_refl) :::
    (forever (neg CGASv1.nonhalt41)) :::
    (forever (neg IndBGAS_Part01.nonhalt105)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm182)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2072.eqv (neg NG_v1_Part01.nonhalt10537))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm550)) eq_refl) :::
    (forever (neg FARv3.nonhalt246)) :::
    (forever (pass_no EqvJoin03.TM3708.eqv (neg RRBAv1_Part01.tm89))) :::
    (forever (neg CTLv1.nonhalt10243)) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM740.eqv) (pass EqvJoin01.TM1359.eqv (pass EqvJoin02.TM2666.eqv (pass (@iff_sym _ _ EqvJoin01.TM1370.eqv) (pass EqvJoin03.TM3597.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94))))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM739.eqv) (pass EqvJoin03.TM3597.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94)))))) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm32)) eq_refl) :::
    (forever (neg CTLv2_Part07_nonhalt401.nonhalt402)) :::
    (forever (pass_no EqvJoin02.TM2073.eqv (neg CTLv1.nonhalt18491))) :::
    (forever (neg NG_v1_Part01.nonhalt10609)) :::
    (forever (neg SOC_2_4_v4.TM225.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm104)) eq_refl) :::
    k1346 :::
    (forever (neg CTLv1.nonhalt23388)) :::
    (forever (neg CTLv1.nonhalt22601)) :::
    (forever (pass_no EqvJoin04.TM4909.eqv (neg CTLv1.nonhalt23388))) :::
    (forever (neg NG_v1_Part04.nonhalt13738)) :::
    (one (pass Eqv_v3.TM494.eqv (root k1346)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM929.eqv (neg NG_v1_Part04.nonhalt13738))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt29)) :::
    (forever (neg CTLv2_Tail.nonhalt606)) :::
    (forever (pass_no EqvJoin04.TM4822.eqv (neg CTLv2_Tail.nonhalt606))) :::
    (one (pass EqvJoin03.TM3709.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283))) eq_refl) :::
    (one (pass EqvJoin03.TM3710.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283))) eq_refl) :::
    (one (pass EqvJoin02.TM1447.eqv (pass EqvJoin03.TM3709.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283)))) eq_refl) :::
    (forever (neg IndBECv1.BL.nonhalt25)) :::
    (forever (pass_no EqvJoin03.TM3711.eqv (neg IndBECv1.BL.nonhalt25))) :::
    (forever (neg RRBAv4.tm376)) :::
    (forever (neg RRBAv4.tm1638)) :::
    (forever (pass_no EqvJoin03.TM3712.eqv (neg RRBAv4.tm1638))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm391)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm112)) eq_refl) :::
    (one (pass EqvJoin02.TM2074.eqv (at_slot (slot RWLAccHaltv3_Part02.tm550))) eq_refl) :::
    (forever (neg BLECv5.TM5.nonhalt)) :::
    (forever (neg FractalInv_v2.TM2.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76886)) :::
    (forever (pass_no EqvJoin02.TM2075.eqv (neg RWL_mod_v5_Part03.nonhalt76886))) :::
    (forever (neg IndBECv1.BL.nonhalt12)) :::
    (forever (pass_no EqvJoin02.TM1448.eqv (pass_no EqvJoin04.TM4649.eqv (neg SBCv1_6x2_solved.nonhalt78)))) :::
    (forever (pass_no EqvJoin01.TM12.eqv (pass_no EqvJoin03.TM3684.eqv (neg CTLv1.nonhalt24332)))) :::
    (forever (pass_no EqvJoin01.TM13.eqv (pass_no EqvJoin03.TM3683.eqv (neg CTLv1.nonhalt24348)))) :::
    (one (pass Eqv_v2.TM2308.eqv (pos SOBCv6.TM11.halt)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM407.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM455.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2077.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))))) :::
    (forever (pass_no Eqv_v2.TM694.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2078.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2)))))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm9)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2)))) :::
    (forever (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2077.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2078.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))) :::
    (forever (pass_no Eqv_v3.TM515.eqv (neg Long56.TM4.nonhalt))) :::
    (forever (neg IndBECv1.Others.nonhalt31)) :::
    (forever (neg Long56.TM3.nonhalt)) :::
    (forever (neg SOC_2_4_v7.TM4.nonhalt)) :::
    k1387 :::
    (forever (pass_no Eqv_v2.TM1218.eqv (neg Loop3v2.TM10.nonhalt))) :::
    (forever (neg FARv1_Part01.nonhalt93)) :::
    (forever (neg Indv4_Part03.nonhalt54)) :::
    (forever (neg Indv3_Part03.nonhalt837)) :::
    (forever (neg SOC_2_3_v4.TM226.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5155.eqv (neg SBCv2_6x2_solved.nonhalt61))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt185)) :::
    (forever (pass_no EqvJoin04.TM4823.eqv (pass_no EqvJoin04.TM5155.eqv (neg SBCv2_6x2_solved.nonhalt61)))) :::
    (forever (neg RRBAv10.tm84)) :::
    (forever (neg CTLv1.nonhalt24177)) :::
    (forever (neg NG_v1_Part01.nonhalt9766)) :::
    (forever (neg NG_v1_Part02.nonhalt12729)) :::
    (forever (neg FARv1_Part01.nonhalt89)) :::
    (forever (neg FARv1_Part01.nonhalt90)) :::
    (forever (neg CTLv2_Part03.nonhalt307)) :::
    (forever (neg IndBECv1.Others.nonhalt3)) :::
    (forever (pass_no EqvJoin04.TM4655.eqv (neg IndBECv1.Others.nonhalt3))) ::: nilC).
Qed.

Lemma part100
    (k1409 : Known (TM_from_str (List.nth 4 block100 "")))
    (k1513 : Known (TM_from_str (List.nth 108 block100 ""))) : Covers (List.map TM_from_str block100).
Proof.
  exact (
    (forever (neg CTLv1.nonhalt2900)) :::
    (forever (neg CTLv1.nonhalt1675)) :::
    (forever (neg RWL_mod_v2.nonhalt30752)) :::
    (forever (neg RWL_mod_v3.nonhalt55563)) :::
    k1409 :::
    (one (pass Eqv_RegularPairs.TM102.eqv (root k1409)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77174)) :::
    (forever (neg NG_v1_Part01.nonhalt8462)) :::
    (forever (pass_no EqvJoin04.TM4910.eqv (neg NG_v1_Part01.nonhalt8462))) :::
    (forever (pass_no EqvJoin02.TM2083.eqv (neg SOC_2_3_v1.TM75.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1449.eqv (pass_no EqvJoin02.TM2083.eqv (neg SOC_2_3_v1.TM75.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM2084.eqv (neg SOC_2_3_v1.TM75.nonhalt))) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt585)) :::
    (forever (pass_no EqvJoin01.TM14.eqv (neg CTLv1.nonhalt22601))) :::
    (forever (neg Indv3_Part05.nonhalt1450)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76536)) :::
    (forever (neg CPS_LRU_v4.nonhalt69105)) :::
    (forever (pass_no EqvJoin01.TM832.eqv (pass_no EqvJoin03.TM3640.eqv (neg Indv3_Part02.nonhalt376)))) :::
    (forever (pass_no EqvJoin02.TM2085.eqv (pass_no Eqv_v2.TM849.eqv (neg SBCv3.TM103.nonhalt)))) :::
    (forever (neg CTLv1.nonhalt16486)) :::
    (forever (pass_no EqvJoin03.TM3713.eqv (neg IndBGAS_Part01.nonhalt105))) :::
    (forever (pass_no Eqv_v3.TM526.eqv (neg FARv1_Part01.nonhalt116))) :::
    (forever (pass_no Eqv_v3.TM527.eqv (pass_no Eqv.TM63.eqv (neg FARv1_Part01.nonhalt116)))) :::
    (forever (neg CTLv2_Part03.nonhalt370)) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM580.eqv) (pass EqvJoin03.TM2860.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94)))))) eq_refl) :::
    (one (pass EqvJoin01.TM1002.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1931.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1702.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2080.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2079.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2080.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))) :::
    (forever (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1009.eqv) (pass_no EqvJoin02.TM1684.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1013.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1961.eqv) (neg NG_v1_Part01.nonhalt8632)))) :::
    (forever (neg NG_v1_Part01.nonhalt9945)) :::
    (forever (pass_no Eqv_v2.TM1514.eqv (neg CTLv2_Part10_nonhalt585.nonhalt597))) :::
    (forever (pass_no Eqv_v2.TM2201.eqv (neg SOCSSv3.TM6.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt12459)) :::
    (forever (neg SBCv3.TM79.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3714.eqv (neg SBCv3.TM79.nonhalt))) :::
    (one (pos SOBCv3.TM7.halt) eq_refl) :::
    (forever (neg TCv1_Part02.tm354)) :::
    (forever (neg BGSB.TM4.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1859.eqv (neg PR_BellLike.TM2.nonhalt))) :::
    (forever (neg ChaoticFractalOthers_v1_Fast_Shift.TM2.nonhalt)) :::
    (forever (neg CTLv2_Part09.nonhalt511)) :::
    (forever (pass_no EqvJoin04.TM4824.eqv (neg CTLv2_Part09.nonhalt511))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM932.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2762.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))))))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm60)) eq_refl) :::
    (forever (pass_no Eqv.TM63.eqv (neg FARv1_Part01.nonhalt116))) :::
    (forever (neg FARv1_Part01.nonhalt116)) :::
    (forever (neg RRBAv9.tm8)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1006.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM935.eqv) (pass_no EqvJoin02.TM1685.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))))))) :::
    (forever (pass_no EqvJoin04.TM4945.eqv (neg NG_v1_Part01.nonhalt8632))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1008.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1960.eqv) (neg NG_v1_Part01.nonhalt8632)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4652.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))) :::
    (forever (pass_no EqvJoin02.TM1451.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4652.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM2224.eqv (pass_no EqvJoin02.TM1853.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4653.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))) :::
    (forever (neg SBCv3.TM103.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1185.eqv (pass_no EqvJoin02.TM1857.eqv (neg SBCv2.nonhalt21)))) :::
    (forever (pass_no Eqv_v2.TM2075.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1790.eqv) (pass_no Eqv_v2.TM849.eqv (neg SBCv3.TM103.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1247.eqv (neg SBCv2.nonhalt21))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4657.eqv) (neg SBCv3.TM103.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1672.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3089.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1193.eqv (pass_no EqvJoin04.TM4438.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))) :::
    (forever (pass_no EqvJoin02.TM2086.eqv (neg SBCv3.TM94.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2247.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (neg SBCv2.nonhalt24)) :::
    (forever (pass_no EqvJoin02.TM2087.eqv (neg SBCv3.TM94.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM941.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3094.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1906.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1572.eqv) (pass_no EqvJoin04.TM4442.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))) :::
    (forever (pass_no EqvJoin02.TM2088.eqv (neg SBCv3.TM94.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2089.eqv) (pass_no Eqv_v2.TM328.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM884.eqv) (pass_no EqvJoin04.TM4616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1870.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3092.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no EqvJoin02.TM1452.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4652.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM328.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM884.eqv) (pass_no EqvJoin04.TM4616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))))))) :::
    (forever (pass_no EqvJoin02.TM1453.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4652.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1846.eqv (pass_no EqvJoin02.TM1855.eqv (pass_no EqvJoin04.TM4616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))))))) :::
    (forever (pass_no EqvJoin04.TM4566.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4653.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no EqvJoin01.TM833.eqv (neg CTLv1.nonhalt7592))) :::
    (forever (pass_no EqvJoin01.TM834.eqv (pass_no EqvJoin02.TM2016.eqv (neg CTLv1.nonhalt7592)))) :::
    (one (at_slot (slot RWLAccHaltv5.tm362)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2230.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5086.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM2410.eqv) (pass_no EqvJoin02.TM2055.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM247.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5161.eqv) (pass_no EqvJoin02.TM2085.eqv (pass_no Eqv_v2.TM849.eqv (neg SBCv3.TM103.nonhalt)))))) :::
    (forever (pass_no EqvJoin02.TM2090.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))) :::
    (forever (pass_no EqvJoin02.TM2091.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))) :::
    (forever (pass_no EqvJoin02.TM2092.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1494.eqv) (pass_no EqvJoin02.TM1789.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5086.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM2410.eqv) (pass_no EqvJoin02.TM2055.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))))))) :::
    (forever (pass_no EqvJoin03.TM3715.eqv (neg IndBGAS_Part01.nonhalt103))) :::
    (forever (neg RWL_mod_v4.nonhalt60249)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt37)) :::
    (forever (pass_no EqvJoin02.TM2094.eqv (neg FractalType1v1_6x2_solved.nonhalt37))) :::
    (forever (neg FractalType1v2.nonhalt5)) :::
    (forever (neg CTLv1.nonhalt37276)) :::
    (forever (neg NG_v1_Part01.nonhalt9920)) :::
    (forever (neg CTLv1.nonhalt23374)) :::
    (forever (pass_no Eqv_v2.TM2132.eqv (pass_no EqvJoin04.TM4728.eqv (neg SOC_2_3_v1.TM74.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1608.eqv (pass_no EqvJoin02.TM2580.eqv (neg SOCv2_6x2_solved.nonhalt13)))) :::
    (forever (neg CTLv2_Part03.nonhalt281)) :::
    (forever (neg NG_v1_Part02.nonhalt12410)) :::
    (forever (neg BECv1_6x2_solved.nonhalt84)) :::
    (forever (neg NG_v1_Part03.nonhalt13594)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77187)) :::
    (forever (neg HLv2_Part01.nonhalt49)) :::
    (forever (neg HLv2_Part01.nonhalt55)) :::
    (forever (pass_no Eqv_v2.TM1806.eqv (neg SOMDCv1.TM3.nonhalt))) :::
    k1513 :::
    (forever (pass_no Eqv_v2.TM596.eqv (neg SOMDCv1.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4660.eqv (pass_no Eqv_v2.TM596.eqv (neg SOMDCv1.TM1.nonhalt)))) :::
    (forever (neg SBCv13.TM2.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76741)) :::
    (one (pass Eqv_v2.TM418.eqv (at_slot (slot UBRRBAHaltv1.tm19))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM797.eqv) (neg CPS_LRU_v4.nonhalt60081))) ::: nilC).
Qed.

Lemma part099
    (k7512 : Known (TM_from_str (List.nth 124 block052 "")))
    (k7508 : Known (TM_from_str (List.nth 120 block052 "")))
    (k7485 : Known (TM_from_str (List.nth 97 block052 "")))
    (k1535 : Known (TM_from_str (List.nth 15 block099 "")))
    (k8541 : Known (TM_from_str (List.nth 15 block047 "")))
    (k7482 : Known (TM_from_str (List.nth 94 block052 "")))
    (k7503 : Known (TM_from_str (List.nth 115 block052 "")))
    (k4266 : Known (TM_from_str (List.nth 93 block080 "")))
    (k7491 : Known (TM_from_str (List.nth 103 block052 "")))
    (k7492 : Known (TM_from_str (List.nth 104 block052 "")))
    (k1547 : Known (TM_from_str (List.nth 27 block099 "")))
    (k55 : Known (TM_from_str (List.nth 3 block125 ""))) : Covers (List.map TM_from_str block099).
Proof.
  exact (
    (forever (neg Loop4Mono.TM41.nonhalt)) :::
    (one (pass Eqv_v2.TM1955.eqv (pass Eqv.TM79.eqv (root k7512))) eq_refl) :::
    (one (pass Eqv.TM11.eqv (pass (@iff_sym _ _ Eqv_v2.TM2401.eqv) (pass Eqv_v3.TM577.eqv (root k7512)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1711.eqv (neg RRBAv1_Part02.tm152))) :::
    (forever (pass_no Eqv_v2.TM2097.eqv (neg SBCv2_6x2_solved.nonhalt145))) :::
    (forever (pass_no Eqv_v2.TM1013.eqv (neg SBCv1_6x2_solved.nonhalt14))) :::
    (forever (pass_no Eqv_v2.TM564.eqv (pass_no EqvJoin02.TM2715.eqv (pass_no EqvJoin02.TM2714.eqv (neg SBCv1_6x2_solved.nonhalt14))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm237)) eq_refl) :::
    (one (pass Eqv_v2.TM2432.eqv (pass (@iff_sym _ _ Eqv_Misc.TM22.eqv) (pass Eqv_Misc_v2.TM67.eqv (pass Eqv_Misc.TM10.eqv (root k7508))))) eq_refl) :::
    (one (pass Eqv_Misc.TM66.eqv (pos PR_SOMDC23Halt.TM1.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM1426.eqv (pass Eqv_v3.TM125.eqv (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1837.eqv (pass Eqv_v3.TM116.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM763.eqv) (pass EqvJoin04.TM4735.eqv (pass EqvJoin01.TM762.eqv (at_slot (slot RWLAccHaltv3_Part01.tm237))))) eq_refl) :::
    (one (pass Eqv_v2.TM906.eqv (pass Eqv_v3.TM124.eqv (pass Eqv_v3.TM125.eqv (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1455.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))))))) eq_refl) :::
    k1535 :::
    (one (pass Eqv_v2.TM2214.eqv (pass Eqv_v3.TM127.eqv (pass Eqv_v3.TM128.eqv (pass Eqv.TM9.eqv (root k8541))))) eq_refl) :::
    (one (pass Eqv_v2.TM1134.eqv (pass Eqv_v3.TM123.eqv (pass Eqv_v3.TM124.eqv (pass Eqv_v3.TM125.eqv (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1612.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535))))) eq_refl) :::
    (one (pass Eqv_v2.TM1146.eqv (root k7482)) eq_refl) :::
    (one (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM671.eqv (pass Eqv.TM82.eqv (root k7503))) eq_refl) :::
    (one (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266))) eq_refl) :::
    (one (pass Eqv_v2.TM1744.eqv (root k7491)) eq_refl) :::
    (one (pass Eqv_v2.TM1392.eqv (pass Eqv_v3.TM117.eqv (pass Eqv_v3.TM118.eqv (pass Eqv.TM5.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))))) eq_refl) :::
    (one (pass Eqv_v2.TM73.eqv (root k7492)) eq_refl) :::
    (one (pass Eqv_v2.TM1417.eqv (root k7485)) eq_refl) :::
    k1547 :::
    (one (pass Eqv_v2.TM329.eqv (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))))) eq_refl) :::
    (one (pass Eqv_v4.TM22.eqv (pass Eqv_v2.TM1087.eqv (root k7508))) eq_refl) :::
    (one (pass Eqv_v2.TM1703.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266)))))) eq_refl) :::
    (one (pass Eqv_v2.TM10.eqv (pass (@iff_sym _ _ Eqv_v2.TM1957.eqv) (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))) eq_refl) :::
    (one (pass Eqv.TM86.eqv (pass (@iff_sym _ _ Eqv_v2.TM1706.eqv) (pass Eqv_v3.TM578.eqv (pass Eqv_v2.TM2251.eqv (pos PR_SOMDC23Halt.TM4.halt))))) eq_refl) :::
    (one (pass Eqv_v2.TM2121.eqv (pass Eqv_v3.TM118.eqv (pass Eqv.TM5.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))))) eq_refl) :::
    (one (pass Eqv_v2.TM2288.eqv (pass Eqv.TM5.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM2182.eqv (pass Eqv.TM7.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266))))))) eq_refl) :::
    (one (pass Eqv_v2.TM408.eqv (pos PR_SOMDC23Halt.TM1.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM203.eqv (pass Eqv.TM12.eqv (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1245.eqv (root k7503)) eq_refl) :::
    (one (pass Eqv_Misc.TM62.eqv (root k4266)) eq_refl) :::
    (one (at_slot (slot SOC1827.TM18.halt)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2401.eqv) (pass Eqv_v3.TM577.eqv (root k7512))) eq_refl) :::
    (one (pass Eqv_v4.TM24.eqv (pass Eqv_v2.TM73.eqv (root k7492))) eq_refl) :::
    (one (pass Eqv_v2.TM1207.eqv (pass Eqv.TM83.eqv (root k7485))) eq_refl) :::
    (one (pass Eqv_v2.TM2567.eqv (pos PR_SOMDC23Halt.TM2.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM201.eqv (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1087.eqv (root k7508)) eq_refl) :::
    (one (pass Eqv_v2.TM338.eqv (pass Eqv.TM80.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM559.eqv) (pass (@iff_sym _ _ Eqv_v3.TM554.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2554.eqv) (pass Eqv_v3.TM579.eqv (pass Eqv_v4.TM3.eqv (pass Eqv.TM82.eqv (root k7503))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1706.eqv) (pass Eqv_v3.TM578.eqv (pass Eqv_v2.TM2251.eqv (pos PR_SOMDC23Halt.TM4.halt)))) eq_refl) :::
    (one (pass Eqv_v2.TM446.eqv (root k7512)) eq_refl) :::
    (one (pass Eqv_v3.TM200.eqv (pass (@iff_sym _ _ Eqv_v2.TM2401.eqv) (pass Eqv_v3.TM577.eqv (root k7512)))) eq_refl) :::
    (one (pass Eqv.TM12.eqv (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))) eq_refl) :::
    (one (pass Eqv_v3.TM202.eqv (pass Eqv_Misc.TM62.eqv (root k4266))) eq_refl) :::
    (one (pass Eqv_v4.TM23.eqv (pass Eqv_v2.TM408.eqv (pos PR_SOMDC23Halt.TM1.halt))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1892.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4661.eqv (pass_no EqvJoin02.TM1892.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt223)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4662.eqv) (neg SOCv1_6x2_solved.nonhalt223))) :::
    (forever (pass_no Eqv_v2.TM614.eqv (neg SOCv2_6x2_solved.nonhalt25))) :::
    (forever (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))) :::
    (forever (pass_no EqvJoin02.TM2096.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4662.eqv) (neg SOCv1_6x2_solved.nonhalt223)))) :::
    (forever (pass_no EqvJoin02.TM2097.eqv (pass_no Eqv_v2.TM614.eqv (neg SOCv2_6x2_solved.nonhalt25)))) :::
    (forever (pass_no EqvJoin02.TM1454.eqv (neg SOCv1_6x2_solved.nonhalt223))) :::
    (forever (pass_no Eqv_v2.TM2112.eqv (pass_no EqvJoin04.TM4830.eqv (neg BECv1_6x2_solved.nonhalt67)))) :::
    (forever (neg NG_v1_Part01.nonhalt12218)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1456.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2234.eqv) (pass_no EqvJoin01.TM436.eqv (neg NG_v1_Part01.nonhalt12218)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM438.eqv) (neg RWL_mod_v4.nonhalt72165))) :::
    (forever (neg RWL_mod_v4.nonhalt69349)) :::
    (forever (pass_no EqvJoin02.TM2098.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM438.eqv) (neg RWL_mod_v4.nonhalt72165)))) :::
    (forever (pass_no EqvJoin02.TM1455.eqv (pass_no EqvJoin02.TM2098.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM438.eqv) (neg RWL_mod_v4.nonhalt72165))))) :::
    (forever (neg NG_v1_Part01.nonhalt11798)) :::
    (forever (neg TCv1_Part01.tm113)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM426.eqv) (pass_no EqvJoin02.TM2205.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2234.eqv) (pass_no EqvJoin01.TM436.eqv (neg NG_v1_Part01.nonhalt12218)))))) :::
    (one (at_slot (slot RWLAccHaltv6.tm93)) eq_refl) :::
    (one (pass Eqv_v2.TM1097.eqv (at_slot (slot RWLAccHaltv6.tm148))) eq_refl) :::
    (one (pass Eqv_v2.TM1616.eqv (at_slot (slot RWLAccHaltv6.tm148))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9704)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2234.eqv) (pass_no EqvJoin01.TM436.eqv (neg NG_v1_Part01.nonhalt12218))))) :::
    (forever (neg Indv4_Part02.nonhalt23)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76800)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm682)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM15.eqv (pass_no EqvJoin02.TM1455.eqv (pass_no EqvJoin02.TM2098.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM438.eqv) (neg RWL_mod_v4.nonhalt72165)))))) :::
    (one (pass Eqv_v2.TM1939.eqv (at_slot (slot UBRRBAHaltv1.tm13))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2099.eqv (neg RWL_mod_v4.nonhalt69349))) :::
    (forever (neg CTLv2_Part09.nonhalt534)) :::
    (forever (neg RRBAv4.tm378)) :::
    (forever (neg PR_LongTranslatedCycler_Siblings.StartC.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm218)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11725)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm664)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM16.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2234.eqv) (pass_no EqvJoin01.TM436.eqv (neg NG_v1_Part01.nonhalt12218)))))) :::
    (one (pass Eqv_v2.TM2093.eqv (pass Eqv_v3.TM16.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm797)) eq_refl) :::
    (forever (neg Indv4_Part02.nonhalt29)) :::
    (forever (neg CTLv1.nonhalt37034)) :::
    (forever (neg NG_v1_Part02.nonhalt12967)) :::
    (forever (neg CTLv1.nonhalt23581)) :::
    (forever (pass_no EqvJoin01.TM17.eqv (neg CTLv1.nonhalt37034))) :::
    (one (pass EqvJoin01.TM406.eqv (pass (@iff_sym _ _ EqvJoin02.TM2038.eqv) (pass EqvJoin01.TM745.eqv (pass EqvJoin04.TM4646.eqv (at_slot (slot RWLAccHaltv3_Part02.tm401)))))) eq_refl) :::
    (one (pass EqvJoin01.TM407.eqv (pass (@iff_sym _ _ EqvJoin02.TM2037.eqv) (pass EqvJoin01.TM745.eqv (pass EqvJoin04.TM4646.eqv (at_slot (slot RWLAccHaltv3_Part02.tm401)))))) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt171)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM462.eqv) (pass_no EqvJoin01.TM156.eqv (neg CTLv2_Part03.nonhalt329)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM487.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2829.eqv) (neg CPS_LRU_v4.nonhalt66533)))) :::
    (forever (neg NG_v1_Part04.nonhalt13716)) :::
    (forever (neg CTLv2_Part02.nonhalt71)) :::
    (one (pos SOBCv5.TM17.halt) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1914.eqv (neg CPS_LRU_v4.nonhalt67100))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76822)) :::
    (forever (neg CTLv2_Part03.nonhalt323)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm221)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11336)) :::
    (one (pass EqvJoin01.TM408.eqv (at_slot (slot RWLAccHaltv1.tm1441))) eq_refl) :::
    (forever (pass_no Eqv.TM22.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM530.eqv) (pass_no EqvJoin02.TM1650.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1971.eqv) (neg RWLAcc_v1.nonhalt5))))) :::
    (forever (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))) :::
    (one (pass Eqv_v2.TM1748.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM335.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2648.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2115.eqv) (pass Eqv_v2.TM2077.eqv (at_slot (slot RWLAccHaltv7_Part01_tm29.tm35)))) eq_refl) :::
    (one (pass Eqv_v2.TM1788.eqv (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1141.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2646.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12173)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm256)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt65626)) :::
    (forever (neg RWL_mod_v4.nonhalt65627)) :::
    (forever (neg RWL_mod_v4.nonhalt65621)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76757)) :::
    (forever (pass_no EqvJoin02.TM1457.eqv (pass_no EqvJoin02.TM1914.eqv (neg CPS_LRU_v4.nonhalt67100)))) :::
    (forever (neg LongLoopv3_Short.TM9.nonhalt)) :::
    (one (pos SOBCv6.TM1.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10079)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM555.eqv) (neg CTLv1.nonhalt24516))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76982)) :::
    (forever (neg CTLv1.nonhalt21687)) :::
    (forever (neg TCv1_Part01.tm176)) ::: nilC).
Qed.

Lemma part098
    (k15835 : Known (TM_from_str (List.nth 114 block003 "")))
    (k7503 : Known (TM_from_str (List.nth 115 block052 "")))
    (k1535 : Known (TM_from_str (List.nth 15 block099 "")))
    (k8541 : Known (TM_from_str (List.nth 15 block047 "")))
    (k7485 : Known (TM_from_str (List.nth 97 block052 ""))) : Covers (List.map TM_from_str block098).
Proof.
  exact (
    (forever (neg RWL_mod_v4.nonhalt60306)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76563)) :::
    (one (pass Eqv_v2.TM198.eqv (root k15835)) eq_refl) :::
    (forever (neg CTLv1.nonhalt14365)) :::
    (forever (neg LongLoopv3_TM16_TM16.TM16.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1695.eqv (pass_no Eqv.TM65.eqv (neg SOC_2_3_v4.TM181.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM784.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2595.eqv (pass_no Eqv_v3.TM323.eqv (pass_no Eqv_v3.TM324.eqv (pass_no Eqv_v3.TM325.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM90.eqv (pass_no EqvJoin03.TM3595.eqv (neg SOC_2_3_v2.TM139.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1135.eqv (neg RRBAv1_Part02.tm157))) :::
    (forever (pass_no Eqv_v2.TM533.eqv (pass_no EqvJoin04.TM4801.eqv (pass_no Eqv_v2.TM1458.eqv (neg RRBAv1_Part02.tm157))))) :::
    (forever (neg BECv10.TM38.nonhalt)) :::
    (one (pass EqvJoin01.TM409.eqv (pass EqvJoin02.TM2036.eqv (pass EqvJoin01.TM432.eqv (pass (@iff_sym _ _ EqvJoin04.TM4639.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1925.eqv (neg RWL_mod_v5_Part04.nonhalt77185))) :::
    (one (pass EqvJoin02.TM2100.eqv (at_slot (slot RWLAccHaltv3_Part01.tm265))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2101.eqv) (pass EqvJoin02.TM2100.eqv (at_slot (slot RWLAccHaltv3_Part01.tm265)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM925.eqv (neg IndBECv1.BL.nonhalt2))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1458.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4639.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))) eq_refl) :::
    (one (pass EqvJoin01.TM18.eqv (pass (@iff_sym _ _ EqvJoin02.TM1458.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1202.eqv (pass_no EqvJoin02.TM2491.eqv (pass_no EqvJoin04.TM4711.eqv (neg FractalType6.TM7.nonhalt))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm451)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23723)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2114.eqv) (neg IndBGAS_Part01.nonhalt90))) :::
    (forever (neg FARv3.nonhalt214)) :::
    (one (at_slot (slot RWLAccHaltv6.tm129)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM410.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))) :::
    (forever (neg NG_v1_Part01.nonhalt10475)) :::
    (forever (neg CTLv2_Part08.nonhalt503)) :::
    (forever (pass_no EqvJoin04.TM4503.eqv (neg IndSBCv1.nonhalt31))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2591.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5033.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1041.eqv) (pass_no EqvJoin04.TM4503.eqv (neg IndSBCv1.nonhalt31)))))) :::
    (forever (neg TCv1_Part01.tm349)) :::
    (forever (neg CPS_LRU_v4.nonhalt61733)) :::
    (forever (neg CTLv1.nonhalt16360)) :::
    (forever (neg SOCSS.TM1.nonhalt)) :::
    (forever (neg SOMDCv1.TM6.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1001.eqv (neg SOC_3_3_v1.tm2))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2529.eqv) (pass_no EqvJoin04.TM4820.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3703.eqv) (neg IndSBCv1.nonhalt5))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM451.eqv) (pass_no EqvJoin03.TM3950.eqv (neg NG_v1_Part01.nonhalt11470)))) :::
    (forever (pass_no EqvJoin01.TM411.eqv (neg NG_v1_Part01.nonhalt11470))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75847)) :::
    (forever (pass_no EqvJoin02.TM2102.eqv (neg RWL_mod_v5_First.nonhalt75847))) :::
    (one (pass Eqv_Misc.TM46.eqv (pos M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF.TM1.halt)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM554.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2554.eqv) (pass Eqv_v3.TM579.eqv (pass Eqv_v4.TM3.eqv (pass Eqv.TM82.eqv (root k7503)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2554.eqv) (pass Eqv_v3.TM579.eqv (pass Eqv_v4.TM3.eqv (pass Eqv.TM82.eqv (root k7503))))) eq_refl) :::
    (one (pos PR_SOMDC23Halt.TM4.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM882.eqv (pass_no EqvJoin02.TM2714.eqv (neg SBCv1_6x2_solved.nonhalt14)))) :::
    (one (pass Eqv_v2.TM318.eqv (at_slot (slot RWLAccHaltv3_Part02.tm659))) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt4)) :::
    (forever (neg CTLv1.nonhalt17472)) :::
    (forever (neg FractalType1v5.TM10.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm48)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1042.eqv (pass_no Eqv_Misc.TM31.eqv (neg PR_SOC.TM6.nonhalt)))) :::
    (one (pass Eqv_Misc.TM8.eqv (pass Eqv.TM8.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535)))))) eq_refl) :::
    (one (pass Eqv_Misc.TM25.eqv (root k8541)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))))) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt9)) :::
    (forever (neg Indv1.nonhalt891)) :::
    (forever (pass_no Eqv_v2.TM527.eqv (neg IndSBCv1.nonhalt77))) :::
    (forever (neg NG_v1_Part02.nonhalt12966)) :::
    (forever (neg NG_v1_Part01.nonhalt9713)) :::
    (forever (neg SOC_2_4_v4.TM222.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1856.eqv (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1180.eqv (pass_no Eqv_v3.TM398.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (neg CounterClass1.CounterClass1.TM5.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM986.eqv (neg RRBAv1_Part01.tm87))) :::
    (one (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))) eq_refl) ::: nilC).
Qed.

Lemma part097 : Covers (List.map TM_from_str block097).
Proof.
  exact (
    (forever (neg CTLv1.nonhalt22310)) :::
    (one (at_slot (slot RWLAccHaltv1.tm635)) eq_refl) :::
    (one (pass EqvJoin03.TM3716.eqv (at_slot (slot RWLAccHaltv1.tm635))) eq_refl) :::
    (one (pass Eqv_v2.TM103.eqv (pass Eqv_v3.TM607.eqv (pass Eqv_v2.TM438.eqv (pos SOMDCv7.TM1.halt)))) eq_refl) :::
    (one (pos SOMDCv7.TM1.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM747.eqv (neg Indv3_Part03.nonhalt924))) :::
    (forever (neg CTLv1.nonhalt10912)) :::
    (forever (pass_no Eqv_v2.TM948.eqv (neg FARv2.nonhalt22))) :::
    (forever (neg Indv3_Part04.nonhalt1188)) :::
    (forever (neg Indv3_Part03.nonhalt835)) :::
    (forever (neg Indv3_Part02.nonhalt581)) :::
    (forever (neg Indv4_Part01.nonhalt14)) :::
    (forever (pass_no EqvJoin01.TM19.eqv (neg Indv3_Part04.nonhalt1188))) :::
    (forever (neg TCv1_Part01.tm129)) :::
    (one (pass Eqv_v2.TM1913.eqv (pos BECv10.TM5.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM1551.eqv (pass Eqv_v3.TM558.eqv (pos BECv10.TM5.halt))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM248.eqv) (pass Eqv_v3.TM605.eqv (pos BECv10.TM5.halt))) eq_refl) :::
    (one (pos M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC.TM1.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2557.eqv (neg HLv2_Part01.nonhalt52))) :::
    (forever (pass_no Eqv_v2.TM590.eqv (neg HLv2_Part01.nonhalt53))) :::
    (forever (neg CTLv1.nonhalt11257)) :::
    (forever (pass_no EqvJoin02.TM2103.eqv (neg CTLv1.nonhalt11257))) :::
    (forever (neg FARv1_Part01.nonhalt28)) :::
    (forever (neg M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt10315)) :::
    (forever (neg NG_v1_Part02.nonhalt12802)) :::
    (forever (pass_no Eqv_v2.TM1778.eqv (neg M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.nonhalt))) :::
    (forever (neg SBCv7.TM31.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2104.eqv (neg SOC_2_3_v1.TM74.nonhalt))) :::
    (forever (neg CPS_LRU_v4.nonhalt65593)) :::
    (forever (pass_no Eqv_v2.TM1716.eqv (neg Loop4v1.TM6.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt11743)) :::
    (forever (neg NG_v1_Part01.nonhalt9534)) :::
    (forever (pass_no EqvJoin02.TM2105.eqv (neg RRBAv5.tm904))) :::
    (forever (pass_no EqvJoin02.TM2106.eqv (neg RRBAv5.tm904))) :::
    (forever (pass_no EqvJoin02.TM1459.eqv (pass_no EqvJoin02.TM2106.eqv (neg RRBAv5.tm904)))) :::
    (forever (pass_no EqvJoin02.TM2107.eqv (neg RRBAv5.tm904))) :::
    (forever (neg NG_v1_Part01.nonhalt11835)) :::
    (forever (neg BTCv3.TM12.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75928)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76949)) :::
    (forever (neg CounterFinned.TM10.nonhalt)) :::
    (forever (neg FractalType1v2.nonhalt7)) :::
    (forever (pass_no Eqv_v2.TM890.eqv (neg FractalType1v3.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2296.eqv (neg FractalType1v1_6x2_solved.nonhalt7))) :::
    (forever (pass_no Eqv_v2.TM1339.eqv (neg FractalType1v3.TM4.nonhalt))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt10)) :::
    (one (at_slot (slot RWLAccHaltv5.tm288)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM735.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4006.eqv) (pass_no Eqv_v2.TM868.eqv (neg RRBAv3.tm440))))) :::
    (forever (neg RRBAv3.tm440)) :::
    (forever (pass_no Eqv_v2.TM627.eqv (neg LongNv1.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2108.eqv (neg RRBAv5.tm904))) :::
    (forever (pass_no Eqv_v2.TM917.eqv (neg BGASv2.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2205.eqv (neg FractalType1v3.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2248.eqv (neg FractalType1v3.TM5.nonhalt))) :::
    (one (pass EqvJoin03.TM3717.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM493.eqv) (pass EqvJoin03.TM2877.eqv (pass EqvJoin01.TM463.eqv (pass EqvJoin03.TM3717.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283)))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1437.eqv (neg FARv4.nonhalt38))) ::: nilC).
Qed.

Lemma part096
    (k7503 : Known (TM_from_str (List.nth 115 block052 "")))
    (k8541 : Known (TM_from_str (List.nth 15 block047 "")))
    (k4175 : Known (TM_from_str (List.nth 2 block080 "")))
    (k1845 : Known (TM_from_str (List.nth 61 block096 "")))
    (k1861 : Known (TM_from_str (List.nth 77 block096 ""))) : Covers (List.map TM_from_str block096).
Proof.
  exact (
    (one (pass (@iff_sym _ _ Eqv_v2.TM2630.eqv) (pass Eqv_v3.TM601.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503)))))) eq_refl) :::
    (one (pass Eqv.TM94.eqv (pass (@iff_sym _ _ Eqv_v2.TM2630.eqv) (pass Eqv_v3.TM601.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503))))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM289.eqv) (pass_no Eqv_v3.TM615.eqv (pass_no Eqv_v3.TM616.eqv (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1070.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1747.eqv) (pass_no Eqv_v3.TM616.eqv (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt)))))) :::
    (forever (neg RWL_mod_v4.nonhalt73726)) :::
    (forever (neg Loop4Mono.TM50.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM397.eqv (pass_no Eqv_v3.TM398.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM14.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM583.eqv) (pass_no Eqv_v2.TM503.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))) :::
    (forever (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))) :::
    (forever (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM813.eqv (pass_no Eqv_v3.TM489.eqv (pass_no Eqv_v3.TM490.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt)))))))) :::
    (forever (neg FractalType5v1.nonhalt7)) :::
    (forever (pass_no Eqv_v2.TM1079.eqv (neg FARv1_Part03_nonhalt139.nonhalt141))) :::
    (forever (pass_no Eqv_v2.TM2171.eqv (neg FractalType1v5.TM11.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt11668)) :::
    (forever (pass_no Eqv_v2.TM1798.eqv (pass_no Eqv_v4.TM7.eqv (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm375)) eq_refl) :::
    (one (at_slot (slot IndHaltv1.tm3544)) eq_refl) :::
    (one (pass EqvJoin04.TM4664.eqv (at_slot (slot IndHaltv1.tm3544))) eq_refl) :::
    (one (pos SOMDCv2.TM2.halt) eq_refl) :::
    (forever (neg CTLv1.nonhalt13094)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76516)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt57)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt59)) :::
    (forever (pass_no EqvJoin02.TM1925.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1599.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130)))))) :::
    (forever (pass_no EqvJoin02.TM1926.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3671.eqv) (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1255.eqv (pass_no Eqv.TM20.eqv (neg SBCv8.TM17.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2460.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1920.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4424.eqv) (pass_no Eqv_v2.TM2487.eqv (neg FractalType1v1_6x2_solved.nonhalt35)))))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt35)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76518)) :::
    (forever (neg TCv1_Part01.tm323)) :::
    (one (pass Eqv_v2.TM744.eqv (at_slot (slot UBRRBAHaltv1.tm25))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM494.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))))) :::
    (forever (neg RWL_mod_v3.nonhalt56196)) :::
    (one (pass Eqv_v2.TM165.eqv (pass Eqv_v3.TM380.eqv (pass Eqv.TM90.eqv (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2009.eqv) (pass Eqv_v3.TM600.eqv (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))) eq_refl) :::
    (forever (neg Loop4Mono_v3.TM2.nonhalt)) :::
    (forever (neg HLv2_Part01.nonhalt42)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1601)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM157.eqv (pass_no Eqv_v3.TM294.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM2476.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2512.eqv) (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM615.eqv (pass_no Eqv_v3.TM490.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM1764.eqv (neg IndBECv1.BL.nonhalt24))) :::
    (forever (neg CounterClass1.CounterClass1.TM6.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM78.eqv (neg CounterClass1.CounterClass1.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM412.eqv (neg RRBAv10.tm91))) :::
    (forever (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM717.eqv (pass_no Eqv_v3.TM586.eqv (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM585.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM765.eqv) (pass_no Eqv_v3.TM589.eqv (pass_no Eqv_v2.TM1559.eqv (neg CounterClass1.CounterClass1.TM4.nonhalt)))))) :::
    (forever (neg CounterClass1.CounterClass1.TM4.nonhalt)) :::
    (one (pass Eqv_v2.TM656.eqv (root k4175)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM529.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3619.eqv) (pass_no EqvJoin01.TM831.eqv (neg CTLv1.nonhalt24508))))) :::
    (forever (neg Indv1.nonhalt1096)) :::
    (forever (pass_no Eqv_v2.TM1820.eqv (neg CounterClass1.CounterClass1.TM11.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1167.eqv) (pass_no Eqv_v3.TM632.eqv (neg CounterClass1.CounterClass1.TM11.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM398.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM921.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1509.eqv (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM523.eqv) (pass_no EqvJoin01.TM709.eqv (neg NG_v1_Part02.nonhalt13328)))) :::
    k1845 :::
    (forever (neg CounterClass1.CounterClass1.TM7.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1619.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1201.eqv) (pass_no Eqv_v3.TM630.eqv (pass_no Eqv_v2.TM2499.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt)))))) :::
    (one (pass Eqv_v2.TM905.eqv (root k1845)) eq_refl) :::
    (forever (neg CTLv1.nonhalt22602)) :::
    (forever (pass_no Eqv_v2.TM2144.eqv (neg M_1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LDHHH.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM413.eqv (pass_no EqvJoin03.TM3690.eqv (neg RRBAv10.tm91)))) :::
    (forever (pass_no Eqv_v2.TM664.eqv (pass_no Eqv_Misc.TM31.eqv (neg PR_SOC.TM6.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1575.eqv (pass_no EqvJoin04.TM4822.eqv (neg CTLv2_Tail.nonhalt606)))) :::
    (forever (pass_no Eqv_v2.TM263.eqv (neg CTLv2_Tail.nonhalt606))) :::
    (forever (neg CounterClass1.CounterClass1.TM13.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM4.eqv (pass_no Eqv.TM78.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM430.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM224.eqv) (pass_no Eqv.TM107.eqv (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt))))))) :::
    (forever (neg NG_v1_Part01.nonhalt8468)) :::
    (forever (pass_no EqvJoin02.TM2109.eqv (neg NG_v1_Part01.nonhalt8468))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM816.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468))))) :::
    k1861 :::
    (forever (neg IndBGAS_Part01.nonhalt92)) :::
    (forever (neg NG_v1_Part01.nonhalt12073)) :::
    (forever (pass_no Eqv_v2.TM2268.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2349.eqv) (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM2615.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM617.eqv) (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt))))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1473)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt74972)) :::
    (forever (neg RWL_mod_v4.nonhalt73064)) :::
    (forever (pass_no Eqv_v2.TM1991.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1553.eqv (pass_no Eqv_v3.TM488.eqv (pass_no Eqv_v3.TM489.eqv (pass_no Eqv_v3.TM490.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))))))))) :::
    (forever (neg CTLv1.nonhalt21167)) :::
    (one (pass Eqv_v2.TM629.eqv (at_slot (slot RWLAccHaltv3_Only_tm769.tm769))) eq_refl) :::
    (one (pass Eqv_v2.TM1942.eqv (pass (@iff_sym _ _ Eqv_v2.TM154.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2229.eqv) (pass Eqv_v2.TM1741.eqv (at_slot (slot RWLAccHaltv3_Only_tm769.tm769)))))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12957)) :::
    (forever (pass_no Eqv_v2.TM1404.eqv (neg IndSBCv1.nonhalt7))) :::
    (forever (neg Loop4Mono.TM29.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM722.eqv) (pass_no EqvJoin03.TM3734.eqv (pass_no Eqv_v2.TM1414.eqv (neg Loop4Mono.TM29.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2256.eqv) (pass_no EqvJoin03.TM3735.eqv (pass_no Eqv_v2.TM1414.eqv (neg Loop4Mono.TM29.nonhalt))))) :::
    (forever (neg CTLv2_Part09.nonhalt558)) :::
    (forever (pass_no Eqv_v2.TM1233.eqv (neg CounterClass1.CounterClass1.TM9.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2239.eqv (pass_no Eqv_v4.TM20.eqv (neg CounterClass1.CounterClass1.TM9.nonhalt)))) :::
    (forever (neg CTLv2_Part09.nonhalt557)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM513.eqv) (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468)))))) ::: nilC).
Qed.
