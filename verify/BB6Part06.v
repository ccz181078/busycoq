From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import S2Expanded BB6Increment.
From BusyCoq Require BC BCv2 BECv10 BECv1_6x2_solved BECv3 BECv4.
From BusyCoq Require BECv6 BECv7 BECv8 BGASv2 BLECv1 BLECv2.
From BusyCoq Require BLv2 BLv3 BMO7 BMO9 BTCv3 BTCv4.
From BusyCoq Require BellPair BlockWords Bouncer_v1 Bouncer_v2 CCA9 CGAS_others.
From BusyCoq Require CGASv1 CPS_LRU_v1 CPS_LRU_v2 CPS_LRU_v3 CPS_LRU_v4 CSv1.
From BusyCoq Require CTLCertv1 CTLv1 CTLv2_Part01 CTLv2_Part02 CTLv2_Part03 CTLv2_Part04.
From BusyCoq Require CTLv2_Part07_nonhalt398 CTLv2_Part07_nonhalt401 CTLv2_Part08 CTLv2_Part09 CTLv2_Part10_nonhalt570 CTLv2_Part10_nonhalt578.
From BusyCoq Require CTLv2_Part10_nonhalt585 CTLv2_Tail ChaoticFractalOthers_v1_Fast_Shift CounterClass1.CounterClass1 CounterClass2v2 CounterClass2v3.
From BusyCoq Require CounterClass3v1 CounterClass4 CounterFinned CubicCupHalt_halt1 CubicCupHalt_halt25 CubicMachines_TM39.
From BusyCoq Require CubicMachines_v2 Eqv EqvJoin01 EqvJoin02 EqvJoin03 EqvJoin04.
From BusyCoq Require Eqv_CSv1 Eqv_CarryWaveShort Eqv_Misc Eqv_Misc_v2 Eqv_WordPairs Eqv_v2.
From BusyCoq Require Eqv_v3 Eqv_v4 FARv1_Part01 FARv1_Part02 FARv1_Part03_nonhalt139 FARv1_Part03_nonhalt151.
From BusyCoq Require FARv1_Part04_nonhalt154 FARv2 FARv3 FARv4 FIB FIBv3.
From BusyCoq Require FIBv6 FIBv7 FractalBEC FractalInv FractalInv_v2 FractalMisc.
From BusyCoq Require FractalType0 FractalType1v1_6x2_solved FractalType1v2 FractalType1v3 FractalType1v5 FractalType5v1.
From BusyCoq Require FractalType5v4 FractalType7 FractalType7v2 FractalType7v3 HLv1_native HLv2_Part01.
From BusyCoq Require HLv2_Part02 IndBECv1 IndBGAS_Part01 IndBGAS_Part02 IndHaltv1 IndHaltv2.
From BusyCoq Require IndSBCv1 Indv1 Indv3_Part01 Indv3_Part02 Indv3_Part03 Indv3_Part04.
From BusyCoq Require Indv3_Part05 Indv4_Part01 Indv4_Part02 Indv4_Part03 Indv5_Part01 Indv5_Part02.
From BusyCoq Require Indv6 Indv7 InfiniteRect_v2 LMv3 Lift43 Long49.
From BusyCoq Require LongAccHaltv1_Part01_tm1 LongAccHaltv1_Part01_tm15_tm16 LongAccv1_Part01_tm1 LongAccv1_Part01_tm20 LongAccv1_Part02_tm30 LongAccv1_Short.
From BusyCoq Require LongLoopv2 LongLoopv3_TM1 LongLoopv3_TM16_TM16 Loop3v2 Loop4Mono Loop4Mono_v2.
From BusyCoq Require Loop4Mono_v3 Loop4SSv1 Loop4v1 Loop4v4 M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LCHHH M_1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LAHHH.
From BusyCoq Require M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD M_1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RAHHH M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.
From BusyCoq Require M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH M_1RB0RC_1RC1LB_1LD1RA_1LE0LB_HHH1LF_0LF0LC M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.
From BusyCoq Require M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE M_1RBHHH_1RC0LE_1RD1RF_1LB0LB_0RD0LD_0RC0RA NG_v1_Part01 NG_v1_Part02 NG_v1_Part03 NG_v1_Part04.
From BusyCoq Require Others_v1 Others_v2 Others_v3 PR143_145BEC PR80Search PR84.
From BusyCoq Require PR_BEC PR_BouncerChaoticEdge PR_LongTranslatedCycler_2 PR_SOBC PR_SOBL PR_SOC.
From BusyCoq Require PR_SOMDC_Class1 QuadraticMess30 Queue_v1 RGRv1 RGRv3 RRBAHaltv1_Part03_tm41.
From BusyCoq Require RRBAHaltv1_Part03_tm62 RRBAHaltv1_Short RRBAv10 RRBAv1_Part01 RRBAv1_Part02 RRBAv3.
From BusyCoq Require RRBAv4 RRBAv5 RRBAv9 RWLAccHaltv1 RWLAccHaltv2_First RWLAccHaltv2_Last.
From BusyCoq Require RWLAccHaltv3_Only_tm769 RWLAccHaltv3_Part01 RWLAccHaltv3_Part02 RWLAccHaltv3_Part03 RWLAccHaltv3_Part04 RWLAccHaltv3_Part05.
From BusyCoq Require RWLAccHaltv3_Part06 RWLAccHaltv3_Part08 RWLAccHaltv4_Part01 RWLAccHaltv4_Part02 RWLAccHaltv5 RWLAccHaltv6.
From BusyCoq Require RWLAccHaltv7_Part01_tm29 RWLAccHaltv7_Part01_tm3 RWLAccHaltv7_Part01_tm9_tm17 RWLAccHaltv7_Part01_tm9_tm9 RWLAccHaltv7_Part02_tm40_tm40 RWLAccHaltv8_Part01_tm1.
From BusyCoq Require RWLAccHaltv8_Part01_tm13 RWLAccHaltv8_Part01_tm15_tm15 RWLAccHaltv8_Part01_tm21_tm21 RWLAccHaltv8_Part01_tm5_tm5 RWLAccHaltv8_Part01_tm9_tm9 RWLAccHaltv8_Part02_tm24.
From BusyCoq Require RWLAccHaltv8_Part02_tm28 RWLAccHaltv9_Part01_tm16_tm17 RWLAccHaltv9_Part01_tm3_tm4 RWLAccHaltv9_Part02_tm31 RWLAcc_v1 RWLAcc_v2_Part01.
From BusyCoq Require RWL_mod_v2 RWL_mod_v3 RWL_mod_v4 RWL_mod_v5_First RWL_mod_v5_Part03 RWL_mod_v5_Part04.
From BusyCoq Require RWL_mod_v5_Part05 S18 S2M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LDHHH S2M_1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RBHHH SBCv12 SBCv1_6x2_solved.
From BusyCoq Require SBCv2 SBCv2_6x2_solved SBCv3 SBCv5 SBCv6 SBCv6a.
From BusyCoq Require SBCv8 SOBC157 SOBCv13 SOBCv14 SOBCv2 SOBCv3.
From BusyCoq Require SOBCv5 SOBCv6 SOBCv7 SOBCv8 SOBCv9 SOBLv1.
From BusyCoq Require SOBLv2 SOC199 SOC43_Halt13 SOC5255Group SOCMisc SOCSS.
From BusyCoq Require SOCSSv2 SOCSSv3 SOCSSv4 SOC_2_2 SOC_2_3_v1 SOC_2_3_v2.
From BusyCoq Require SOC_2_3_v3 SOC_2_3_v4 SOC_2_3_v5 SOC_2_4_v3 SOC_2_4_v4 SOC_2_4_v5.
From BusyCoq Require SOC_2_4_v6 SOC_2_4_v8 SOC_2_5_v1_First SOC_2_5_v1_Last SOC_2_5_v2 SOC_3_3_v1.
From BusyCoq Require SOC_3_3_v2 SOC_3_3_v3 SOC_3_3_v5 SOC_3_4_v1 SOC_3_6_v1 SOC_4_4.
From BusyCoq Require SOC_Long49b SOCv1_6x2_solved SOCv2_6x2_solved SOMDC_Class1 SOMDCv1 SOMDCv3.
From BusyCoq Require SOMDCv5 SOMDCv6 SOTCv1 Sk1Class1_M5_Binary_late0 Sk1Class2_v1 Sk1Class2_v2.
From BusyCoq Require Sk1Class2_v3 Sk1Machines_TM104 Sk1Machines_v2 TCv1_Part01 TCv1_Part02 TCv2_Part01.
From BusyCoq Require TCv2_Part03 TCv2_Part04 TCv2_Part06 TCv2_Part14 TCv2_Part15 TranslatedBell.
From BusyCoq Require TranslatedBellv2 TranslatedBellv3 TranslatedBellv6 UBRRBAHaltv1 UBRRBAHaltv2.

Local Infix ":::" := S2Core.add (at level 60, right associativity).

Lemma part031
    (k11646 : Known (TM_from_str (List.nth 64 block031 "")))
    (k11661 : Known (TM_from_str (List.nth 79 block031 "")))
    (k11684 : Known (TM_from_str (List.nth 102 block031 "")))
    (k11686 : Known (TM_from_str (List.nth 104 block031 "")))
    (k11688 : Known (TM_from_str (List.nth 106 block031 ""))) : Covers (List.map TM_from_str block031).
Proof.
  exact (
    (forever (pass_no Eqv_v3.TM101.eqv (neg FIBv6.TM1.nonhalt))) :::
    (forever (neg FIBv6.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm43)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM100.eqv (pass_no Eqv_v3.TM101.eqv (neg FIBv6.TM1.nonhalt)))) :::
    (forever (neg TCv1_Part01.tm253)) :::
    (forever (neg TCv1_Part01.tm202)) :::
    (forever (neg NG_v1_Part01.nonhalt11236)) :::
    (forever (neg RRBAv9.tm16)) :::
    (forever (neg SOCSS.TM11.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt13009)) :::
    (forever (neg CTLv2_Part09.nonhalt515)) :::
    (forever (neg SOC_2_3_v1.TM197.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1681.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4889.eqv) (neg SOC_2_3_v1.TM197.nonhalt)))) :::
    (forever (neg NG_v1_Part03.nonhalt13467)) :::
    (one (at_slot (slot RWLAccHaltv1.tm193)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12373)) :::
    (forever (neg NG_v1_Part01.nonhalt7572)) :::
    (one (pass EqvJoin01.TM306.eqv (at_slot (slot RWLAccHaltv3_Part01.tm320))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM246.eqv (neg SOCSSv3.TM3.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM421.eqv (neg Sk1Class1_M5_Binary_late0.TM96.nonhalt))) :::
    (forever (neg CPS_LRU_v4.nonhalt66698)) :::
    (forever (pass_no Eqv_v2.TM689.eqv (neg LongLoopv3_TM1.TM1.nonhalt))) :::
    (forever (neg FARv1_Part02.nonhalt131)) :::
    (forever (neg SOC_2_3_v1.TM218.nonhalt)) :::
    (forever (neg SOC_3_3_v3.TM67.nonhalt)) :::
    (forever (neg BECv6.TM1.nonhalt)) :::
    (forever (neg TCv1_Part01.tm28)) :::
    (forever (neg CPS_LRU_v4.nonhalt66505)) :::
    (forever (neg CPS_LRU_v4.nonhalt67529)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1378.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1085.eqv) (pass_no EqvJoin01.TM676.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2138.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm58)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM641.eqv (neg NG_v1_Part01.nonhalt10512))) :::
    (forever (neg FARv1_Part01.nonhalt36)) :::
    (forever (neg IndBECv1.hlin.nonhalt3)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt275)) :::
    (forever (neg SOC_2_4_v3.TM99.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt92)) :::
    (forever (pass_no EqvJoin03.TM3146.eqv (neg SOCv1_6x2_solved.nonhalt92))) :::
    (forever (neg RWL_mod_v4.nonhalt73902)) :::
    (forever (pass_no EqvJoin03.TM3147.eqv (neg NG_v1_Part02.nonhalt12948))) :::
    (forever (neg SOC_2_3_v4.TM214.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4890.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1648.eqv) (pass_no Eqv_v2.TM1992.eqv (neg SOC_2_3_v1.TM218.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2190.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1648.eqv) (pass_no Eqv_v2.TM1992.eqv (neg SOC_2_3_v1.TM218.nonhalt))))) :::
    (forever (pass_no EqvJoin01.TM507.eqv (neg RWL_mod_v5_Part03.nonhalt76809))) :::
    (forever (pass_no EqvJoin03.TM3148.eqv (neg BLECv1.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM565.eqv (pass_no EqvJoin04.TM4863.eqv (neg BLECv1.TM6.nonhalt)))) :::
    (forever (neg BECv1_6x2_solved.nonhalt15)) :::
    (forever (pass_no EqvJoin01.TM307.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4235.eqv) (pass_no EqvJoin01.TM507.eqv (neg RWL_mod_v5_Part03.nonhalt76809))))) :::
    (forever (pass_no Eqv_v2.TM2197.eqv (pass_no EqvJoin02.TM1646.eqv (neg BLECv1.TM6.nonhalt)))) :::
    (forever (neg CounterFinned.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2322.eqv (neg SBCv8.TM2.nonhalt))) :::
    (forever (neg Indv3_Part01.nonhalt131)) :::
    (forever (pass_no EqvJoin01.TM1299.eqv (neg NG_v1_Part03.nonhalt13419))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM964.eqv) (pass_no EqvJoin02.TM2631.eqv (pass_no Eqv_v2.TM2270.eqv (neg BECv1_6x2_solved.nonhalt15))))) :::
    (forever (neg CTLv1.nonhalt24724)) :::
    (forever (pass_no EqvJoin04.TM4236.eqv (neg CTLv1.nonhalt24724))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4892.eqv) (pass_no EqvJoin04.TM4891.eqv (neg CTLv1.nonhalt24724)))) :::
    (forever (pass_no EqvJoin04.TM4891.eqv (neg CTLv1.nonhalt24724))) :::
    (forever (pass_no EqvJoin04.TM4237.eqv (pass_no EqvJoin04.TM4891.eqv (neg CTLv1.nonhalt24724)))) :::
    (forever (pass_no EqvJoin04.TM4238.eqv (pass_no EqvJoin04.TM4891.eqv (neg CTLv1.nonhalt24724)))) :::
    (forever (neg RRBAv10.tm59)) :::
    (forever (pass_no EqvJoin04.TM4239.eqv (neg RRBAv10.tm59))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm162)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM363.eqv (neg HLv2_Part01.nonhalt51))) :::
    k11646 :::
    (forever (pass_no Eqv_v2.TM867.eqv (neg SBCv12.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM308.eqv (neg CTLv1.nonhalt24302))) :::
    (forever (neg CTLv2_Part02.nonhalt123)) :::
    (forever (neg CTLv2_Part02.nonhalt121)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM600.eqv) (pass_no EqvJoin02.TM1647.eqv (neg FractalType0.TM30.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM906.eqv) (pass_no EqvJoin01.TM653.eqv (neg NG_v1_Part01.nonhalt12235)))) :::
    (forever (neg CTLv1.nonhalt24189)) :::
    (forever (pass_no EqvJoin01.TM642.eqv (neg RWL_mod_v5_First.nonhalt76536))) :::
    (forever (neg PR_LongTranslatedCycler_2.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM643.eqv (neg RWL_mod_v5_First.nonhalt76173))) :::
    (forever (pass_no EqvJoin04.TM4240.eqv (pass_no EqvJoin01.TM643.eqv (neg RWL_mod_v5_First.nonhalt76173)))) :::
    (forever (neg LMv3.TM2.nonhalt)) :::
    (forever (neg IndBGAS_Part01.nonhalt64)) :::
    (forever (pass_no EqvJoin03.TM3149.eqv (neg FARv3.nonhalt214))) :::
    k11661 :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM823.eqv) (pass_no EqvJoin01.TM1399.eqv (pass_no EqvJoin02.TM2427.eqv (neg Indv7.tm144))))) :::
    (forever (pass_no EqvJoin01.TM309.eqv (pass_no EqvJoin02.TM1419.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM310.eqv) (neg CPS_LRU_v4.nonhalt68482))))) :::
    (forever (neg CPS_LRU_v4.nonhalt68482)) :::
    (forever (pass_no EqvJoin01.TM311.eqv (neg NG_v1_Part02.nonhalt12415))) :::
    (forever (pass_no EqvJoin02.TM1797.eqv (pass_no EqvJoin03.TM3642.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM612.eqv) (neg CSv1.TM11.nonhalt))))) :::
    (one (pass EqvJoin04.TM4241.eqv (at_slot (slot RWLAccHaltv1.tm2335))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1320.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1649.eqv) (neg CTLCertv1.tm274)))) :::
    (forever (pass_no Eqv_v2.TM1731.eqv (neg CTLCertv1.tm274))) :::
    (forever (neg TCv1_Part01.tm157)) :::
    (forever (pass_no EqvJoin03.TM3150.eqv (neg TCv1_Part01.tm157))) :::
    (forever (neg NG_v1_Part01.nonhalt10071)) :::
    (forever (pass_no EqvJoin04.TM4242.eqv (neg BECv1_6x2_solved.nonhalt30))) :::
    (forever (pass_no EqvJoin04.TM4243.eqv (neg BECv1_6x2_solved.nonhalt30))) :::
    (forever (neg CPS_LRU_v4.nonhalt67875)) :::
    (forever (pass_no EqvJoin01.TM312.eqv (neg RWL_mod_v4.nonhalt75330))) :::
    (forever (neg TCv1_Part01.tm320)) :::
    (forever (neg CTLv1.nonhalt18578)) :::
    (forever (neg CTLv1.nonhalt23679)) :::
    (forever (neg FARv2.nonhalt14)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM651.eqv) (pass_no EqvJoin02.TM1420.eqv (pass_no EqvJoin02.TM1969.eqv (pass_no Eqv_v2.TM1147.eqv (neg FARv2.nonhalt14)))))) :::
    (forever (pass_no Eqv_v2.TM591.eqv (pass_no EqvJoin02.TM1969.eqv (pass_no Eqv_v2.TM1147.eqv (neg FARv2.nonhalt14))))) :::
    (forever (neg Indv4_Part02.nonhalt21)) :::
    k11684 :::
    (one (pass Eqv_WordPairs.TM78.eqv (root k11684)) eq_refl) :::
    k11686 :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm345)) eq_refl) :::
    k11688 ::: nilC).
Qed.

Lemma part030
    (k11692 : Known (TM_from_str (List.nth 3 block030 "")))
    (k11723 : Known (TM_from_str (List.nth 34 block030 "")))
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k6867 : Known (TM_from_str (List.nth 103 block058 ""))) : Covers (List.map TM_from_str block030).
Proof.
  exact (
    (one (pass EqvJoin04.TM4244.eqv (at_slot (slot RWLAccHaltv1.tm193))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2237.eqv (neg FractalType0.TM30.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1047.eqv) (pass_no EqvJoin01.TM509.eqv (neg NG_v1_Part03.nonhalt13646)))) :::
    k11692 :::
    (forever (neg CTLv1.nonhalt22774)) :::
    (forever (neg CTLv1.nonhalt22181)) :::
    (forever (neg CTLv1.nonhalt21722)) :::
    (forever (pass_no EqvJoin01.TM1374.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2148.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))))) :::
    (forever (pass_no EqvJoin01.TM1386.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2147.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))))) :::
    (forever (pass_no EqvJoin01.TM313.eqv (pass_no EqvJoin01.TM1379.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2149.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))))))) :::
    (forever (neg CTLv1.nonhalt23818)) :::
    (one (at_slot (slot RWLAccHaltv1.tm865)) eq_refl) :::
    (forever (neg PR_BouncerChaoticEdge.TM3.nonhalt)) :::
    (forever (neg CTLv2_Part02.nonhalt99)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5107.eqv) (neg CTLv2_Part02.nonhalt107))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3682.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4817.eqv) (neg CTLv2_Part02.nonhalt107)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5108.eqv) (neg CTLv2_Part02.nonhalt107))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4245.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5108.eqv) (neg CTLv2_Part02.nonhalt107)))) :::
    (forever (neg CTLv2_Part02.nonhalt93)) :::
    (forever (neg FARv1_Part01.nonhalt58)) :::
    (forever (pass_no EqvJoin03.TM3151.eqv (neg CTLv2_Part02.nonhalt99))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4893.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5108.eqv) (neg CTLv2_Part02.nonhalt107)))) :::
    (forever (pass_no EqvJoin03.TM3152.eqv (neg CTLv2_Part02.nonhalt99))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4246.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5108.eqv) (neg CTLv2_Part02.nonhalt107)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4247.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5108.eqv) (neg CTLv2_Part02.nonhalt107)))) :::
    (forever (neg CTLv2_Part02.nonhalt120)) :::
    (forever (neg CTLv2_Part02.nonhalt126)) :::
    (forever (neg CTLv2_Part02.nonhalt95)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm91)) eq_refl) :::
    (forever (neg CTLv1.nonhalt10291)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2012.eqv) (pass_no EqvJoin02.TM2675.eqv (neg BLECv1.TM6.nonhalt)))) :::
    (forever (neg CPS_LRU_v4.nonhalt67999)) :::
    (one (pass EqvJoin01.TM1284.eqv (pass (@iff_sym _ _ EqvJoin02.TM2444.eqv) (pass EqvJoin01.TM1287.eqv (at_slot (slot RWLAccHaltv1.tm1754))))) eq_refl) :::
    (forever (neg CTLv2_Part02.nonhalt82)) :::
    k11723 :::
    (forever (neg CPS_LRU_v4.nonhalt61344)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm615)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM508.eqv (neg CTLv2_Part03.nonhalt275))) :::
    (forever (neg RWL_mod_v3.nonhalt56856)) :::
    (forever (neg NG_v1_Part01.nonhalt11608)) :::
    (one (pass (@iff_sym _ _ Eqv_CarryWaveShort.CarryWave.eqv13) (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151))) eq_refl) :::
    (one (pass Eqv_Misc.TM6.eqv (pass (@iff_sym _ _ Eqv_CarryWaveShort.CarryWave.eqv13) (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151)))) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt562)) :::
    (forever (neg IndBECv1._3ary.nonhalt6)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1262.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4248.eqv) (neg IndBECv1._3ary.nonhalt6)))) :::
    (forever (neg IndBECv1._3ary.nonhalt2)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm157)) eq_refl) :::
    (one (pass EqvJoin03.TM3153.eqv (at_slot (slot RWLAccHaltv2_First.tm157))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM852.eqv (neg CTLv1.nonhalt11296))) :::
    (forever (neg CTLv1.nonhalt10531)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM827.eqv) (pass_no EqvJoin03.TM3577.eqv (pass_no EqvJoin01.TM826.eqv (neg CTLv1.nonhalt10531))))) :::
    (one (pass Eqv_v3.TM394.eqv (root k6867)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt8936)) :::
    (forever (pass_no Eqv_v2.TM1058.eqv (neg FractalType0.TM48.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM644.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5106.eqv) (neg CTLv2_Part02.nonhalt107)))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77251)) :::
    (forever (neg FARv1_Part01.nonhalt29)) :::
    (forever (neg NG_v1_Part01.nonhalt10455)) :::
    (forever (pass_no EqvJoin01.TM645.eqv (neg NG_v1_Part01.nonhalt11459))) :::
    (forever (pass_no EqvJoin01.TM314.eqv (neg NG_v1_Part01.nonhalt9824))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM593.eqv) (pass_no Eqv_v2.TM784.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM2317.eqv (neg SOC_2_4_v3.TM137.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM833.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1650.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5163.eqv) (pass_no Eqv_v2.TM1175.eqv (neg FARv4.nonhalt93)))))) :::
    (forever (pass_no EqvJoin03.TM3154.eqv (neg RWL_mod_v5_First.nonhalt76091))) :::
    (forever (pass_no Eqv_v2.TM2359.eqv (neg SOCSS.TM1.nonhalt))) :::
    (forever (neg FARv1_Part01.nonhalt112)) :::
    (forever (pass_no Eqv_v2.TM929.eqv (neg FractalInv_v2.TM2.nonhalt))) ::: nilC).
Qed.

Lemma part029
    (k11759 : Known (TM_from_str (List.nth 3 block029 "")))
    (k11782 : Known (TM_from_str (List.nth 26 block029 "")))
    (k3058 : Known (TM_from_str (List.nth 214 block085 "")))
    (k11810 : Known (TM_from_str (List.nth 54 block029 ""))) : Covers (List.map TM_from_str block029).
Proof.
  exact (
    (forever (pass_no EqvJoin03.TM3155.eqv (neg RRBAv4.tm786))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1642.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2499.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM265.eqv) (pass_no EqvJoin03.TM3155.eqv (neg RRBAv4.tm786)))))) :::
    (forever (pass_no Eqv_v2.TM550.eqv (neg SBCv8.TM5.nonhalt))) :::
    k11759 :::
    (forever (pass_no EqvJoin01.TM784.eqv (pass_no EqvJoin02.TM1993.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1994.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM202.eqv) (neg NG_v1_Part03.nonhalt13589)))))) :::
    (forever (pass_no EqvJoin01.TM785.eqv (neg NG_v1_Part01.nonhalt12210))) :::
    (forever (pass_no EqvJoin01.TM315.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4249.eqv) (pass_no EqvJoin01.TM785.eqv (neg NG_v1_Part01.nonhalt12210))))) :::
    (forever (pass_no EqvJoin04.TM4250.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4249.eqv) (pass_no EqvJoin01.TM785.eqv (neg NG_v1_Part01.nonhalt12210))))) :::
    (forever (neg NG_v1_Part01.nonhalt8323)) :::
    (forever (pass_no EqvJoin04.TM4504.eqv (neg NG_v1_Part01.nonhalt8323))) :::
    (one (at_slot (slot RWLAccHaltv6.tm11)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4505.eqv (neg IndSBCv1.nonhalt31))) :::
    (forever (pass_no Eqv_v2.TM1499.eqv (pass_no EqvJoin03.TM4185.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1041.eqv) (pass_no EqvJoin04.TM4503.eqv (neg IndSBCv1.nonhalt31)))))) :::
    (forever (pass_no EqvJoin04.TM4506.eqv (neg IndSBCv1.nonhalt31))) :::
    (forever (pass_no EqvJoin04.TM4251.eqv (neg NG_v1_Part01.nonhalt12243))) :::
    (forever (neg FARv1_Part02.nonhalt137)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75769)) :::
    (forever (pass_no Eqv_v2.TM570.eqv (neg FARv1_Part01.nonhalt12))) :::
    (forever (neg FARv1_Part01.nonhalt11)) :::
    (forever (pass_no EqvJoin01.TM316.eqv (neg NG_v1_Part01.nonhalt12243))) :::
    (forever (neg NG_v1_Part01.nonhalt11155)) :::
    (forever (pass_no EqvJoin01.TM647.eqv (pass_no EqvJoin02.TM2770.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2762.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))))))) :::
    (forever (pass_no EqvJoin01.TM648.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4645.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM646.eqv) (pass_no EqvJoin01.TM647.eqv (pass_no EqvJoin02.TM2770.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2762.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))))))))))) :::
    (one (pos Sk1Machines_TM104.TM104.halt) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13440)) :::
    (forever (pass_no EqvJoin01.TM317.eqv (neg RWL_mod_v5_Part04.nonhalt77206))) :::
    k11782 :::
    (forever (neg BGASv2.TM31.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM318.eqv (neg CTLv1.nonhalt702))) :::
    (forever (pass_no EqvJoin01.TM319.eqv (pass_no EqvJoin02.TM2706.eqv (neg CTLv1.nonhalt702)))) :::
    (forever (pass_no EqvJoin03.TM3156.eqv (neg CTLv1.nonhalt702))) :::
    (forever (pass_no EqvJoin03.TM3157.eqv (neg CTLv1.nonhalt702))) :::
    (forever (pass_no Eqv_v2.TM473.eqv (neg M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH.PR74Prefix.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1945.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3671.eqv) (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no EqvJoin02.TM1947.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1599.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130)))))) :::
    (forever (neg FractalInv_v2.TM4.nonhalt)) :::
    (one (pass EqvJoin01.TM1236.eqv (at_slot (slot RWLAccHaltv1.tm1086))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4252.eqv (neg SBCv3.TM138.nonhalt))) :::
    (one (pass Eqv_v2.TM1578.eqv (at_slot (slot UBRRBAHaltv2.tm47))) eq_refl) :::
    (one (pass EqvJoin01.TM649.eqv (pass (@iff_sym _ _ EqvJoin02.TM2033.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265)))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM308.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM593.eqv) (pass_no Eqv_v2.TM784.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt)))))) :::
    (forever (pass_no EqvJoin04.TM4253.eqv (neg IndBECv1.Others.nonhalt11))) :::
    (forever (neg NG_v1_Part02.nonhalt13066)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76767)) :::
    (one (pass Eqv_v2.TM204.eqv (root k3058)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4254.eqv (neg TCv1_Part01.tm245))) :::
    (forever (neg CTLv1.nonhalt10617)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76695)) :::
    (forever (pass_no EqvJoin01.TM1381.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2150.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))))) :::
    (forever (pass_no EqvJoin01.TM320.eqv (pass_no EqvJoin01.TM1391.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2151.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))))))) :::
    (forever (pass_no EqvJoin01.TM1392.eqv (pass_no EqvJoin01.TM1324.eqv (neg Indv3_Part03.nonhalt912)))) :::
    (forever (pass_no EqvJoin01.TM321.eqv (pass_no EqvJoin03.TM4038.eqv (neg NG_v1_Part02.nonhalt12415)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1387.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1128.eqv) (pass_no EqvJoin01.TM675.eqv (pass_no EqvJoin02.TM1665.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1390.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))) :::
    k11810 :::
    (forever (neg TCv1_Part01.tm126)) :::
    (forever (pass_no EqvJoin03.TM3158.eqv (neg NG_v1_Part01.nonhalt7420))) :::
    (forever (pass_no EqvJoin01.TM650.eqv (pass_no EqvJoin02.TM1674.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))))) :::
    (forever (pass_no EqvJoin01.TM651.eqv (pass_no EqvJoin02.TM1672.eqv (pass_no EqvJoin04.TM4595.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))))))) :::
    (forever (pass_no EqvJoin01.TM787.eqv (pass_no EqvJoin02.TM2328.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))) :::
    (forever (pass_no EqvJoin01.TM788.eqv (neg RWL_mod_v5_First.nonhalt76368))) :::
    (forever (pass_no EqvJoin01.TM322.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))))) :::
    (forever (pass_no EqvJoin01.TM323.eqv (pass_no EqvJoin04.TM4595.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))))) :::
    (forever (pass_no EqvJoin01.TM1273.eqv (neg TCv1_Part01.tm67))) :::
    (forever (neg RWL_mod_v4.nonhalt74474)) :::
    (forever (pass_no EqvJoin01.TM789.eqv (neg RWL_mod_v4.nonhalt71705))) :::
    (forever (pass_no EqvJoin02.TM1799.eqv (pass_no EqvJoin01.TM789.eqv (neg RWL_mod_v4.nonhalt71705)))) :::
    (forever (pass_no EqvJoin01.TM652.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2709.eqv) (pass_no EqvJoin04.TM4595.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))))))) :::
    (forever (pass_no EqvJoin01.TM790.eqv (pass_no EqvJoin02.TM2327.eqv (neg RWL_mod_v5_First.nonhalt76368)))) :::
    (forever (pass_no EqvJoin01.TM324.eqv (pass_no EqvJoin02.TM1673.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2709.eqv) (pass_no EqvJoin04.TM4595.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm366)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm214)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4556.eqv (pass_no EqvJoin01.TM1154.eqv (pass_no EqvJoin01.TM542.eqv (pass_no EqvJoin02.TM2156.eqv (neg Indv3_Part03.nonhalt745)))))) :::
    (forever (pass_no Eqv_v3.TM50.eqv (pass_no Eqv_v3.TM51.eqv (pass_no Eqv_v3.TM52.eqv (neg SOMDC_Class1.TM49.nonhalt))))) :::
    (forever (neg NG_v1_Part01.nonhalt11820)) :::
    (forever (neg NG_v1_Part02.nonhalt12782)) :::
    (forever (neg NG_v1_Part03.nonhalt13547)) :::
    (forever (neg SOC199.TM134.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM330.eqv) (neg RWL_mod_v4.nonhalt74628))) :::
    (forever (neg LongAccv1_Part01_tm20.tm20)) ::: nilC).
Qed.

Lemma part028
    (k12203 : Known (TM_from_str (List.nth 84 block026 "")))
    (k12556 : Known (TM_from_str (List.nth 296 block025 "")))
    (k11876 : Known (TM_from_str (List.nth 40 block028 "")))
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k11948 : Known (TM_from_str (List.nth 112 block028 "")))
    (k14482 : Known (TM_from_str (List.nth 72 block015 ""))) : Covers (List.map TM_from_str block028).
Proof.
  exact (
    (one (pass Eqv.TM70.eqv (root k12203)) eq_refl) :::
    (forever (neg CTLv1.nonhalt11558)) :::
    (one (at_slot (slot RWLAccHaltv6.tm7)) eq_refl) :::
    (forever (neg RRBAv4.tm899)) :::
    (forever (neg SOMDCv6.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM653.eqv (neg NG_v1_Part01.nonhalt12235))) :::
    (forever (neg RWL_mod_v4.nonhalt63698)) :::
    (forever (pass_no EqvJoin04.TM4255.eqv (neg RWL_mod_v4.nonhalt63698))) :::
    (forever (neg SOC199.TM133.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm267)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1179)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM943.eqv (pass_no EqvJoin02.TM2129.eqv (neg NG_v1_Part01.nonhalt9017)))) :::
    (forever (pass_no Eqv_v3.TM231.eqv (neg Others_v1.TM24.nonhalt))) :::
    (forever (neg Others_v1.TM24.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM331.eqv) (pass_no EqvJoin01.TM855.eqv (neg NG_v1_Part01.nonhalt9017)))) :::
    (forever (neg BECv1_6x2_solved.nonhalt63)) :::
    (forever (pass_no EqvJoin01.TM1347.eqv (neg CTLv1.nonhalt21893))) :::
    (forever (neg NG_v1_Part01.nonhalt9423)) :::
    (forever (neg Indv6.tm359)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76586)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76875)) :::
    (forever (neg RWL_mod_v2.nonhalt32354)) :::
    (forever (neg CTLv1.nonhalt39925)) :::
    (forever (pass_no Eqv_v3.TM179.eqv (neg SOMDCv3.TM4.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4774.eqv (neg RWL_mod_v2.nonhalt32354))) :::
    (forever (pass_no EqvJoin04.TM4256.eqv (pass_no EqvJoin04.TM4774.eqv (neg RWL_mod_v2.nonhalt32354)))) :::
    (forever (pass_no EqvJoin04.TM4606.eqv (neg RWL_mod_v2.nonhalt32354))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm11)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24703)) :::
    (forever (pass_no Eqv_v2.TM1640.eqv (pass_no Eqv_v3.TM524.eqv (neg SBCv8.TM32.nonhalt)))) :::
    (one (pass Eqv_v2.TM87.eqv (root k12556)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12148)) :::
    (forever (neg NG_v1_Part01.nonhalt12004)) :::
    (forever (neg CPS_LRU_v4.nonhalt67476)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5019.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM473.eqv (neg SOCSSv2.TM8.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4775.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5019.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))))))) :::
    (forever (neg SOC_2_4_v5.TM162.nonhalt)) :::
    (one (pass Eqv_v3.TM597.eqv (pass Eqv_v2.TM1393.eqv (pos PR_SOBL.TM1.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM1393.eqv (pos PR_SOBL.TM1.halt)) eq_refl) :::
    k11876 :::
    (one (pass Eqv_v3.TM411.eqv (root k11876)) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt35)) :::
    (forever (neg M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt12028)) :::
    (forever (neg RWL_mod_v4.nonhalt75547)) :::
    (one (pass Eqv_v2.TM2418.eqv (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt128)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm140)) eq_refl) :::
    (forever (neg CTLv2_Part02.nonhalt48)) :::
    (forever (pass_no EqvJoin01.TM654.eqv (neg NG_v1_Part04.nonhalt13730))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm48)) eq_refl) :::
    (one (pos SOBCv5.TM62.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm137)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23517)) :::
    (forever (pass_no EqvJoin04.TM4257.eqv (neg IndBECv1.Eat1Digit.nonhalt8))) :::
    (forever (neg TCv1_Part01.tm43)) :::
    (one (at_slot (slot RWLAccHaltv1.tm52)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11855)) :::
    (forever (neg IndBGAS_Part01.nonhalt94)) :::
    (forever (neg SBCv6.TM5.nonhalt)) :::
    (forever (neg Loop3v2.TM36.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt83)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76312)) :::
    (one (at_slot (slot RWLAccHaltv7_Part02_tm40_tm40.tm40)) eq_refl) :::
    (forever (neg TCv1_Part01.tm282)) :::
    (forever (neg NG_v1_Part01.nonhalt12220)) :::
    (forever (pass_no Eqv_v2.TM870.eqv (neg BECv1_6x2_solved.nonhalt20))) :::
    (forever (neg RRBAv4.tm1248)) :::
    (forever (pass_no EqvJoin04.TM4258.eqv (neg RRBAv4.tm1248))) :::
    (forever (pass_no Eqv_v3.TM204.eqv (neg LongLoopv2.TM21.nonhalt))) :::
    (forever (neg LongLoopv2.TM21.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt13099)) :::
    (forever (neg FARv1_Part01.nonhalt66)) :::
    (forever (neg RWL_mod_v4.nonhalt69707)) :::
    (forever (pass_no EqvJoin01.TM1329.eqv (neg Indv6.tm432))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm179)) eq_refl) :::
    (forever (neg M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.TM1.nonhalt)) :::
    (forever (neg CTLv1.nonhalt16743)) :::
    (forever (pass_no EqvJoin01.TM1321.eqv (neg Indv6.tm193))) :::
    (forever (neg Loop4v1.TM26.nonhalt)) :::
    (one (pass Eqv_v3.TM86.eqv (pass Eqv_v3.TM87.eqv (at_slot (slot LongAccHaltv1_Part01_tm1.tm4)))) eq_refl) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm4)) eq_refl) :::
    (one (pass Eqv_v2.TM907.eqv (pass Eqv_v3.TM87.eqv (at_slot (slot LongAccHaltv1_Part01_tm1.tm4)))) eq_refl) :::
    (forever (pass_no Eqv_v4.TM10.eqv (neg SOMDCv3.TM4.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1937.eqv (pass_no EqvJoin02.TM1932.eqv (neg CPS_LRU_v4.nonhalt67100)))) :::
    (forever (pass_no EqvJoin01.TM1028.eqv (pass_no EqvJoin03.TM3016.eqv (neg CPS_LRU_v4.nonhalt67100)))) :::
    (forever (neg CTLv1.nonhalt17577)) :::
    (forever (neg NG_v1_Part01.nonhalt11714)) :::
    (forever (neg HLv2_Part01.nonhalt32)) :::
    (forever (neg SBCv8.TM4.nonhalt)) :::
    (forever (neg RRBAv1_Part02.tm145)) :::
    (forever (neg RRBAv1_Part01.tm139)) :::
    (forever (pass_no EqvJoin03.TM3159.eqv (neg RRBAv1_Part01.tm139))) :::
    (forever (neg Sk1Class2_v1.TM2.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt13084)) :::
    (forever (pass_no EqvJoin04.TM4633.eqv (neg Indv3_Part04.nonhalt1051))) :::
    (forever (neg NG_v1_Part01.nonhalt11814)) :::
    (forever (neg NG_v1_Part01.nonhalt11062)) :::
    (forever (neg CTLv1.nonhalt23688)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1085.eqv) (pass_no EqvJoin01.TM676.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2138.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))) :::
    (forever (neg RWL_mod_v4.nonhalt75412)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm158)) eq_refl) :::
    (one (pass EqvJoin03.TM3160.eqv (at_slot (slot RWLAccHaltv2_First.tm158))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2777)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1128.eqv) (pass_no EqvJoin01.TM675.eqv (pass_no EqvJoin02.TM1665.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))) :::
    (forever (neg NG_v1_Part02.nonhalt12577)) :::
    (forever (neg Sk1Machines_v2.TM25.nonhalt)) :::
    (forever (neg IndBGAS_Part01.nonhalt78)) :::
    (forever (neg TranslatedBellv3.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm562)) eq_refl) :::
    (forever (neg TCv1_Part01.tm270)) :::
    k11948 :::
    (forever (pass_no Eqv_v2.TM342.eqv (neg SOC_2_2.TM1.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt75357)) :::
    (forever (neg CPS_LRU_v4.nonhalt68349)) :::
    (one (pos CounterClass3v1.TM6.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1057.eqv (neg CTLv1.nonhalt16857))) :::
    (forever (neg BECv1_6x2_solved.nonhalt130)) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt588)) :::
    (forever (neg FARv1_Part04_nonhalt154.nonhalt155)) :::
    (forever (neg NG_v1_Part02.nonhalt12584)) :::
    (forever (neg CPS_LRU_v3.nonhalt54796)) :::
    (forever (neg CPS_LRU_v4.nonhalt66266)) :::
    (forever (neg CPS_LRU_v4.nonhalt65388)) :::
    (forever (pass_no EqvJoin04.TM4607.eqv (neg CPS_LRU_v4.nonhalt65388))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4625.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4259.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1116.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5184.eqv) (pass_no EqvJoin04.TM5182.eqv (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4259.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1116.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5184.eqv) (pass_no EqvJoin04.TM5182.eqv (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1116.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5184.eqv) (pass_no EqvJoin04.TM5182.eqv (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468)))))))) :::
    (forever (pass_no EqvJoin04.TM4260.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4259.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1116.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5184.eqv) (pass_no EqvJoin04.TM5182.eqv (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4552.eqv) (neg NG_v1_Part01.nonhalt10462))) :::
    (forever (pass_no EqvJoin01.TM853.eqv (pass_no EqvJoin03.TM3725.eqv (neg NG_v1_Part01.nonhalt9576)))) :::
    (forever (neg CTLv2_Part03.nonhalt354)) :::
    (forever (neg CPS_LRU_v4.nonhalt69093)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt93)) :::
    (forever (neg TCv1_Part01.tm30)) :::
    (forever (neg CTLv1.nonhalt24700)) :::
    (forever (pass_no EqvJoin01.TM1067.eqv (neg NG_v1_Part01.nonhalt9409))) :::
    (forever (pass_no EqvJoin01.TM1068.eqv (neg NG_v1_Part01.nonhalt12007))) :::
    (forever (pass_no EqvJoin01.TM1069.eqv (pass_no EqvJoin03.TM3037.eqv (neg NG_v1_Part01.nonhalt9409)))) :::
    (forever (pass_no EqvJoin04.TM4261.eqv (pass_no EqvJoin01.TM1068.eqv (neg NG_v1_Part01.nonhalt12007)))) :::
    (forever (pass_no EqvJoin04.TM5034.eqv (pass_no EqvJoin01.TM1068.eqv (neg NG_v1_Part01.nonhalt12007)))) :::
    (forever (neg CTLv1.nonhalt33680)) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm9_tm9.tm9)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5064.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5065.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2939.eqv) (pass_no Eqv_v2.TM1586.eqv (neg SOC_2_3_v1.TM207.nonhalt))))) :::
    (one (pass Eqv_v3.TM20.eqv (pass Eqv_v3.TM21.eqv (root k14482))) eq_refl) ::: nilC).
Qed.

Lemma part027
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k15911 : Known (TM_from_str (List.nth 60 block002 "")))
    (k12092 : Known (TM_from_str (List.nth 109 block027 ""))) : Covers (List.map TM_from_str block027).
Proof.
  exact (
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3162.eqv) (neg CPS_LRU_v3.nonhalt56664))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76624)) :::
    (forever (pass_no Eqv_v2.TM193.eqv (neg SOBCv13.TM13.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1111.eqv (neg Loop3v2.TM26.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1257.eqv (neg CTLv2_Part03.nonhalt173))) :::
    (one (pos SOBCv5.TM52.halt) eq_refl) :::
    (forever (neg CTLv1.nonhalt19172)) :::
    (one (pass Eqv_v3.TM450.eqv (root k9151)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3161.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3162.eqv) (neg CPS_LRU_v3.nonhalt56664)))) :::
    (forever (neg CPS_LRU_v3.nonhalt56664)) :::
    (forever (neg SOC_2_5_v1_First.TM75.nonhalt)) :::
    (forever (neg SOC_2_5_v1_First.TM83.nonhalt)) :::
    (forever (neg SOC_2_5_v2.TM79.nonhalt)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt388)) :::
    (one (pass Eqv_v2.TM1059.eqv (root k15911)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12942)) :::
    (forever (neg NG_v1_Part02.nonhalt13089)) :::
    (forever (pass_no EqvJoin01.TM1303.eqv (neg Indv3_Part01.nonhalt240))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5159.eqv) (pass_no EqvJoin04.TM5078.eqv (pass_no EqvJoin04.TM5165.eqv (pass_no EqvJoin01.TM455.eqv (neg Indv3_Part03.nonhalt768)))))) :::
    (forever (pass_no EqvJoin01.TM944.eqv (neg Indv3_Part05.nonhalt1408))) :::
    (forever (pass_no EqvJoin04.TM5078.eqv (pass_no EqvJoin04.TM5165.eqv (pass_no EqvJoin01.TM455.eqv (neg Indv3_Part03.nonhalt768))))) :::
    (forever (pass_no EqvJoin01.TM1305.eqv (neg Indv3_Part05.nonhalt1410))) :::
    (forever (pass_no EqvJoin01.TM1304.eqv (pass_no EqvJoin02.TM1645.eqv (neg Indv3_Part01.nonhalt240)))) :::
    (forever (pass_no EqvJoin01.TM1029.eqv (neg Indv3_Part05.nonhalt1392))) :::
    (forever (neg Indv3_Part01.nonhalt239)) :::
    (forever (neg Indv3_Part04.nonhalt1263)) :::
    (forever (pass_no EqvJoin01.TM1371.eqv (neg Indv3_Part01.nonhalt138))) :::
    (forever (neg NG_v1_Part02.nonhalt12468)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76985)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76234)) :::
    (one (pos M_1RBHHH_1RC0LE_1RD1RF_1LB0LB_0RD0LD_0RC0RA.halt) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt73)) :::
    (forever (neg CTLv2_Part01.nonhalt22)) :::
    (forever (neg RRBAv4.tm509)) :::
    (forever (pass_no EqvJoin02.TM1800.eqv (neg TCv1_Part01.tm282))) :::
    (forever (pass_no EqvJoin02.TM1801.eqv (neg TCv1_Part01.tm282))) :::
    (forever (pass_no EqvJoin01.TM1151.eqv (neg CTLv1.nonhalt20065))) :::
    (forever (pass_no EqvJoin03.TM3163.eqv (neg CTLv1.nonhalt33680))) :::
    (forever (neg RWL_mod_v4.nonhalt74776)) :::
    (forever (neg CPS_LRU_v4.nonhalt67198)) :::
    (forever (neg IndSBCv1.nonhalt94)) :::
    (forever (neg IndBECv1.BL.nonhalt21)) :::
    (forever (pass_no EqvJoin04.TM4262.eqv (neg IndBECv1.BL.nonhalt21))) :::
    (forever (neg NG_v1_Part01.nonhalt12275)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt38)) :::
    (forever (neg IndBGAS_Part01.nonhalt57)) :::
    (forever (pass_no EqvJoin03.TM3164.eqv (neg IndBGAS_Part01.nonhalt57))) :::
    (forever (neg NG_v1_Part01.nonhalt12300)) :::
    (forever (neg NG_v1_Part01.nonhalt12292)) :::
    (forever (neg FARv1_Part01.nonhalt117)) :::
    (forever (neg NG_v1_Part01.nonhalt11583)) :::
    (forever (pass_no EqvJoin01.TM979.eqv (neg NG_v1_Part01.nonhalt12389))) :::
    (forever (neg NG_v1_Part01.nonhalt11020)) :::
    (forever (neg NG_v1_Part01.nonhalt8060)) :::
    (forever (pass_no Eqv_v3.TM482.eqv (neg FARv1_Part01.nonhalt117))) :::
    (forever (pass_no EqvJoin01.TM325.eqv (neg NG_v1_Part01.nonhalt12292))) :::
    (forever (neg RWL_mod_v4.nonhalt72032)) :::
    (forever (neg CTLv1.nonhalt35662)) :::
    (forever (neg NG_v1_Part01.nonhalt12079)) :::
    (forever (pass_no EqvJoin01.TM980.eqv (neg NG_v1_Part02.nonhalt13082))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4263.eqv) (pass_no EqvJoin01.TM979.eqv (neg NG_v1_Part01.nonhalt12389)))) :::
    (forever (neg NG_v1_Part01.nonhalt11547)) :::
    (forever (neg PR80Search.TM2.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4776.eqv) (neg NG_v1_Part01.nonhalt12300))) :::
    (forever (neg FARv1_Part01.nonhalt85)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4264.eqv) (pass_no EqvJoin01.TM979.eqv (neg NG_v1_Part01.nonhalt12389)))) :::
    (forever (neg NG_v1_Part02.nonhalt13179)) :::
    (forever (pass_no Eqv_v2.TM1625.eqv (neg FARv1_Part01.nonhalt117))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4266.eqv) (neg RWL_mod_v4.nonhalt72032))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76634)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4265.eqv) (neg NG_v1_Part01.nonhalt8060))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4267.eqv) (neg RWL_mod_v4.nonhalt72032))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1084.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1041.eqv) (neg CPS_LRU_v4.nonhalt68352)))) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt17)) :::
    (forever (neg CTLCertv1.tm241)) :::
    (forever (pass_no EqvJoin03.TM3165.eqv (neg CTLCertv1.tm241))) :::
    (forever (pass_no Eqv_v2.TM1779.eqv (neg FARv4.nonhalt5))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76269)) :::
    (forever (neg CTLv1.nonhalt23346)) :::
    (forever (neg SOC_3_3_v2.TM57.nonhalt)) :::
    (forever (neg SOC_3_3_v2.TM26.nonhalt)) :::
    (forever (neg SOC_3_3_v5.TM113.nonhalt)) :::
    (forever (neg SOC_3_3_v2.TM10.nonhalt)) :::
    (forever (neg FIB.TM12.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt58)) :::
    (forever (neg TCv2_Part06.tm50)) :::
    (one (pass Eqv_v2.TM2100.eqv (at_slot (slot RWLAccHaltv7_Part01_tm9_tm17.tm17))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM326.eqv (neg RWL_mod_v5_First.nonhalt76624))) :::
    (forever (neg Loop3v2.TM26.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11695)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm218)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1171.eqv (neg NG_v1_Part01.nonhalt9788))) :::
    (forever (pass_no EqvJoin01.TM656.eqv (neg RWL_mod_v5_First.nonhalt76308))) :::
    (forever (pass_no EqvJoin01.TM1320.eqv (pass_no EqvJoin01.TM481.eqv (neg CPS_LRU_v4.nonhalt61733)))) :::
    (forever (pass_no EqvJoin01.TM1310.eqv (pass_no EqvJoin04.TM5047.eqv (pass_no EqvJoin01.TM481.eqv (neg CPS_LRU_v4.nonhalt61733))))) :::
    (forever (pass_no EqvJoin01.TM327.eqv (pass_no EqvJoin01.TM1304.eqv (pass_no EqvJoin02.TM1645.eqv (neg Indv3_Part01.nonhalt240))))) :::
    (forever (pass_no EqvJoin01.TM328.eqv (pass_no EqvJoin01.TM1303.eqv (neg Indv3_Part01.nonhalt240)))) :::
    (forever (neg Indv3_Part03.nonhalt653)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76928)) :::
    (one (pass EqvJoin01.TM1081.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM1224.eqv) (pass EqvJoin02.TM1409.eqv (pass EqvJoin02.TM2799.eqv (pass (@iff_sym _ _ EqvJoin02.TM1402.eqv) (pass EqvJoin01.TM1219.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086)))))))) eq_refl) :::
    (one (pass EqvJoin01.TM1082.eqv (at_slot (slot RWLAccHaltv1.tm1086))) eq_refl) :::
    (forever (neg TCv1_Part01.tm241)) :::
    (forever (pass_no EqvJoin04.TM4894.eqv (pass_no Eqv_v2.TM873.eqv (neg SBCv2_6x2_solved.nonhalt23)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1369.eqv) (pass_no EqvJoin01.TM514.eqv (neg CPS_LRU_v4.nonhalt63951)))) :::
    (forever (neg RWL_mod_v2.nonhalt36289)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1039.eqv) (pass_no EqvJoin01.TM925.eqv (neg CTLv1.nonhalt11648)))) :::
    (forever (pass_no Eqv_v2.TM625.eqv (neg BGASv2.TM27.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM277.eqv (pass_no Eqv.TM114.eqv (pass_no Eqv_v2.TM1996.eqv (neg CounterClass2v2.nonhalt))))) :::
    k12092 :::
    (forever (pass_no Eqv_v3.TM628.eqv (pass_no Eqv_v2.TM1996.eqv (neg CounterClass2v2.nonhalt)))) :::
    (forever (neg Loop4Mono.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4268.eqv (neg CTLv2_Part01.nonhalt22))) :::
    (forever (neg CTLv2_Part02.nonhalt89)) :::
    (forever (neg RWL_mod_v4.nonhalt75203)) :::
    (forever (pass_no Eqv_v3.TM52.eqv (neg SOMDC_Class1.TM49.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM49.eqv (pass_no Eqv_v3.TM50.eqv (pass_no Eqv_v3.TM51.eqv (pass_no Eqv_v3.TM52.eqv (neg SOMDC_Class1.TM49.nonhalt)))))) :::
    (forever (neg Indv3_Part05.nonhalt1497)) :::
    (forever (pass_no EqvJoin02.TM1401.eqv (neg NG_v1_Part02.nonhalt12621))) :::
    (forever (neg Indv7.tm21)) :::
    (forever (pass_no EqvJoin01.TM658.eqv (neg NG_v1_Part01.nonhalt11213))) :::
    (forever (neg TCv1_Part01.tm116)) :::
    (forever (neg CTLv2_Part01.nonhalt19)) :::
    (forever (pass_no EqvJoin01.TM1297.eqv (neg NG_v1_Part02.nonhalt13011))) :::
    (forever (neg SOC_3_6_v1.TM5.nonhalt)) :::
    (forever (neg CPS_LRU_v3.nonhalt58690)) :::
    (forever (neg CPS_LRU_v4.nonhalt67539)) :::
    (forever (neg RWL_mod_v4.nonhalt75092)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4387.eqv) (pass_no Eqv_v2.TM2118.eqv (neg IndSBCv1.nonhalt27)))) :::
    (forever (neg BGASv2.TM25.nonhalt)) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3166.eqv) (pass Eqv_v2.TM160.eqv (pos CubicCupHalt_halt1.halt3))) eq_refl) :::
    (one (pass Eqv_v2.TM160.eqv (pos CubicCupHalt_halt1.halt3)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM505.eqv (neg FractalType1v1_6x2_solved.nonhalt23))) :::
    (forever (neg IndBGAS_Part02.nonhalt34)) :::
    (forever (pass_no EqvJoin02.TM1802.eqv (pass_no EqvJoin04.TM4256.eqv (pass_no EqvJoin04.TM4774.eqv (neg RWL_mod_v2.nonhalt32354))))) :::
    (forever (pass_no EqvJoin04.TM4269.eqv (pass_no EqvJoin04.TM4774.eqv (neg RWL_mod_v2.nonhalt32354)))) ::: nilC).
Qed.

Lemma part026
    (k12164 : Known (TM_from_str (List.nth 45 block026 "")))
    (k12165 : Known (TM_from_str (List.nth 46 block026 "")))
    (k12166 : Known (TM_from_str (List.nth 47 block026 "")))
    (k12203 : Known (TM_from_str (List.nth 84 block026 "")))
    (k12179 : Known (TM_from_str (List.nth 60 block026 "")))
    (k12180 : Known (TM_from_str (List.nth 61 block026 "")))
    (k12195 : Known (TM_from_str (List.nth 76 block026 "")))
    (k12230 : Known (TM_from_str (List.nth 111 block026 "")))
    (k12232 : Known (TM_from_str (List.nth 113 block026 ""))) : Covers (List.map TM_from_str block026).
Proof.
  exact (
    (forever (neg Indv3_Part01.nonhalt35)) :::
    (forever (pass_no EqvJoin03.TM3167.eqv (neg Indv3_Part01.nonhalt35))) :::
    (forever (pass_no EqvJoin01.TM1175.eqv (neg CTLv1.nonhalt12391))) :::
    (forever (pass_no EqvJoin01.TM329.eqv (pass_no EqvJoin03.TM3167.eqv (neg Indv3_Part01.nonhalt35)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76895)) :::
    (forever (neg CPS_LRU_v4.nonhalt68983)) :::
    (forever (neg NG_v1_Part01.nonhalt10169)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1502)) eq_refl) :::
    (one (pass EqvJoin04.TM4923.eqv (at_slot (slot RWLAccHaltv1.tm1502))) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt107)) :::
    (forever (neg IndBECv1.BL.nonhalt5)) :::
    (forever (pass_no EqvJoin03.TM3168.eqv (neg CGASv1.nonhalt40))) :::
    (forever (neg BECv1_6x2_solved.nonhalt57)) :::
    (forever (neg NG_v1_Part01.nonhalt10363)) :::
    (forever (neg CTLv1.nonhalt9599)) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt591)) :::
    (forever (neg RRBAv1_Part01.tm84)) :::
    (forever (pass_no EqvJoin03.TM3169.eqv (neg TCv1_Part01.tm267))) :::
    (forever (pass_no EqvJoin01.TM1152.eqv (pass_no EqvJoin04.TM4202.eqv (neg CTLv2_Part03.nonhalt198)))) :::
    (forever (pass_no EqvJoin01.TM1135.eqv (neg CTLv2_Part03.nonhalt198))) :::
    (forever (neg RWL_mod_v4.nonhalt74628)) :::
    (forever (pass_no Eqv_v2.TM2252.eqv (neg IndBGAS_Part01.nonhalt103))) :::
    (one (at_slot (slot RWLAccHaltv1.tm904)) eq_refl) :::
    (forever (neg Loop3v2.TM11.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt12258)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76681)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4271.eqv) (pass_no Eqv_v2.TM2468.eqv (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37))))) :::
    (one (pass EqvJoin01.TM659.eqv (at_slot (slot RWLAccHaltv3_Part01.tm240))) eq_refl) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt1)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75984)) :::
    (forever (pass_no EqvJoin01.TM854.eqv (neg NG_v1_Part01.nonhalt11327))) :::
    (forever (neg FARv1_Part01.nonhalt69)) :::
    (forever (pass_no Eqv_v2.TM2581.eqv (neg CTLv2_Part03.nonhalt380))) :::
    (one (pass EqvJoin01.TM1291.eqv (at_slot (slot RWLAccHaltv1.tm1905))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12474)) :::
    (forever (pass_no EqvJoin03.TM3170.eqv (neg NG_v1_Part02.nonhalt12474))) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt143)) :::
    (forever (neg RWL_mod_v5_Part05.nonhalt77290)) :::
    (forever (pass_no EqvJoin03.TM3171.eqv (neg RWL_mod_v5_Part05.nonhalt77290))) :::
    (forever (pass_no EqvJoin01.TM855.eqv (neg NG_v1_Part01.nonhalt9017))) :::
    (forever (pass_no EqvJoin03.TM3172.eqv (neg Loop4Mono.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3173.eqv (neg Loop4Mono.TM2.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt10553)) :::
    (forever (pass_no EqvJoin01.TM660.eqv (pass_no EqvJoin01.TM586.eqv (neg NG_v1_Part01.nonhalt11379)))) :::
    (forever (pass_no EqvJoin01.TM856.eqv (neg NG_v1_Part01.nonhalt11774))) :::
    k12164 :::
    k12165 :::
    k12166 :::
    (one (pass Eqv_Misc_v2.TM74.eqv (pos S2M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LDHHH.TM1.halt)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1145.eqv (neg NG_v1_Part04.nonhalt13723))) :::
    (forever (neg CTLv1.nonhalt24434)) :::
    (forever (pass_no Eqv_v2.TM1153.eqv (neg CTLv2_Tail.nonhalt665))) :::
    (forever (pass_no EqvJoin01.TM907.eqv (pass_no EqvJoin01.TM495.eqv (neg CTLv1.nonhalt24116)))) :::
    (forever (neg M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.nonhalt)) :::
    (forever (neg Loop4Mono.TM40.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4895.eqv) (neg RWL_mod_v4.nonhalt75034))) :::
    (forever (neg RWL_mod_v4.nonhalt75034)) :::
    (one (pass Eqv_v3.TM621.eqv (pass Eqv.TM70.eqv (root k12203))) eq_refl) :::
    (forever (neg Loop3v2.TM10.nonhalt)) :::
    (forever (neg SOBC157.TM348.nonhalt)) :::
    k12179 :::
    k12180 :::
    (forever (neg CTLv1.nonhalt24141)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1029)) eq_refl) :::
    (forever (neg CounterFinned.TM15.nonhalt)) :::
    (forever (neg CTLv1.nonhalt16929)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt131)) :::
    (forever (neg IndBGAS_Part02.nonhalt9)) :::
    (forever (neg TCv1_Part01.tm299)) :::
    (forever (neg CTLv2_Part03.nonhalt355)) :::
    (forever (neg FARv3.nonhalt244)) :::
    (forever (pass_no EqvJoin04.TM4777.eqv (neg CTLv2_Part03.nonhalt355))) :::
    (forever (neg SOMDCv5.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM318.eqv (neg SOMDCv5.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM316.eqv (pass_no Eqv_v3.TM317.eqv (pass_no Eqv_v3.TM318.eqv (neg SOMDCv5.TM2.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM317.eqv (pass_no Eqv_v3.TM318.eqv (neg SOMDCv5.TM2.nonhalt)))) :::
    k12195 :::
    (forever (neg ChaoticFractalOthers_v1_Fast_Shift.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4270.eqv) (pass_no EqvJoin01.TM1211.eqv (neg RWL_mod_v3.nonhalt57128)))) :::
    (forever (pass_no EqvJoin01.TM1211.eqv (neg RWL_mod_v3.nonhalt57128))) :::
    (forever (pass_no Eqv_v2.TM2468.eqv (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37)))) :::
    (forever (pass_no Eqv_v2.TM1607.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM200.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4271.eqv) (pass_no Eqv_v2.TM2468.eqv (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37))))))) :::
    (forever (pass_no EqvJoin04.TM4272.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4271.eqv) (pass_no Eqv_v2.TM2468.eqv (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37)))))) :::
    (forever (pass_no EqvJoin04.TM4273.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4271.eqv) (pass_no Eqv_v2.TM2468.eqv (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37)))))) :::
    k12203 :::
    (forever (pass_no EqvJoin01.TM509.eqv (neg NG_v1_Part03.nonhalt13646))) :::
    (forever (pass_no EqvJoin01.TM510.eqv (neg CPS_LRU_v3.nonhalt58252))) :::
    (forever (neg RRBAv1_Part02.tm157)) :::
    (forever (pass_no Eqv_v2.TM1090.eqv (pass_no EqvJoin04.TM4801.eqv (pass_no Eqv_v2.TM1458.eqv (neg RRBAv1_Part02.tm157))))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77267)) :::
    (forever (neg CPS_LRU_v4.nonhalt69195)) :::
    (forever (neg NG_v1_Part01.nonhalt12332)) :::
    (forever (neg CTLv2_Part09.nonhalt560)) :::
    (forever (neg IndBGAS_Part02.nonhalt2)) :::
    (forever (pass_no Eqv_v2.TM1460.eqv (pass_no Eqv_Misc.TM44.eqv (neg M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD.TM1.nonhalt)))) :::
    (one (pass EqvJoin01.TM661.eqv (at_slot (slot RWLAccHaltv1.tm504))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm255)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76093)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1024.eqv) (root (one (pass Eqv_v2.TM1024.eqv (pos CCA9.TM26.halt)) eq_refl))) eq_refl) :::
    (forever (neg CTLv1.nonhalt34914)) :::
    (forever (neg NG_v1_Part03.nonhalt13641)) :::
    (forever (neg RRBAv1_Part01.tm77)) :::
    (forever (neg PR143_145BEC.TM143.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM264.eqv (neg SOC_3_3_v2.TM35.nonhalt))) :::
    (forever (neg FractalType7v2.TM6.nonhalt)) :::
    (forever (neg RWL_mod_v3.nonhalt55441)) :::
    (forever (neg FractalType1v5.TM6.nonhalt)) :::
    (forever (neg FractalType1v5.TM7.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12768)) :::
    (forever (neg FARv1_Part01.nonhalt59)) :::
    (forever (neg RWL_mod_v2.nonhalt30876)) :::
    k12230 :::
    (forever (neg RWL_mod_v4.nonhalt74443)) :::
    k12232 :::
    (forever (neg NG_v1_Part01.nonhalt12299)) :::
    (forever (neg CTLv1.nonhalt11628)) :::
    (forever (pass_no EqvJoin03.TM3174.eqv (neg CPS_LRU_v4.nonhalt63218))) :::
    (one (pass Eqv_v2.TM1707.eqv (at_slot (slot UBRRBAHaltv2.tm10))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1206.eqv (neg SBCv6a.TM3.nonhalt))) :::
    (forever (neg Indv5_Part01.nonhalt25)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm49)) eq_refl) :::
    (forever (neg IndBECv1.Eat2Digit.nonhalt10)) :::
    (forever (neg CPS_LRU_v4.nonhalt64171)) :::
    (forever (pass_no EqvJoin04.TM4274.eqv (neg CPS_LRU_v4.nonhalt64171))) :::
    (forever (pass_no EqvJoin04.TM4275.eqv (neg CPS_LRU_v4.nonhalt64171))) :::
    (forever (neg Indv7.tm55)) :::
    (forever (neg NG_v1_Part01.nonhalt12293)) :::
    (forever (pass_no Eqv_v2.TM36.eqv (neg InfiniteRect_v2.TM1.nonhalt))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm2)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13202)) :::
    (forever (neg CounterFinned.TM6.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76919)) :::
    (forever (neg NG_v1_Part03.nonhalt13523)) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt149)) :::
    (forever (pass_no Eqv_v4.TM2.eqv (neg FARv1_Part03_nonhalt139.nonhalt149))) :::
    (one (pass Eqv_v2.TM1757.eqv (at_slot (slot RRBAHaltv1_Short.tm54))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2858)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt10)) :::
    (forever (neg RRBAv1_Part02.tm164)) :::
    (forever (pass_no EqvJoin01.TM1168.eqv (pass_no EqvJoin04.TM4219.eqv (neg CTLv2_Part03.nonhalt198)))) :::
    (forever (neg Loop4Mono.TM52.nonhalt)) ::: nilC).
Qed.

Lemma part025
    (k12264 : Known (TM_from_str (List.nth 4 block025 "")))
    (k13899 : Known (TM_from_str (List.nth 7 block018 "")))
    (k12092 : Known (TM_from_str (List.nth 109 block027 "")))
    (k12342 : Known (TM_from_str (List.nth 82 block025 "")))
    (k10577 : Known (TM_from_str (List.nth 65 block037 "")))
    (k12390 : Known (TM_from_str (List.nth 130 block025 "")))
    (k12409 : Known (TM_from_str (List.nth 149 block025 "")))
    (k12438 : Known (TM_from_str (List.nth 178 block025 "")))
    (k13095 : Known (TM_from_str (List.nth 110 block021 "")))
    (k12476 : Known (TM_from_str (List.nth 216 block025 "")))
    (k9419 : Known (TM_from_str (List.nth 13 block042 "")))
    (k12556 : Known (TM_from_str (List.nth 296 block025 ""))) : Covers (List.map TM_from_str block025).
Proof.
  exact (
    (forever (neg RWL_mod_v4.nonhalt69233)) :::
    (forever (neg RWL_mod_v4.nonhalt65535)) :::
    (forever (neg NG_v1_Part02.nonhalt12861)) :::
    (forever (neg RRBAv4.tm1892)) :::
    k12264 :::
    (forever (neg CTLv1.nonhalt22972)) :::
    (forever (neg NG_v1_Part03.nonhalt13407)) :::
    (forever (pass_no EqvJoin02.TM1803.eqv (pass_no EqvJoin01.TM1068.eqv (neg NG_v1_Part01.nonhalt12007)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2594)) eq_refl) :::
    (forever (neg M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.nonhalt)) :::
    (forever (neg RRBAv1_Part01.tm67)) :::
    (one (pass Eqv_Misc.TM59.eqv (root k13899)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3175.eqv) (pass_no Eqv_v2.TM1795.eqv (neg RRBAv4.tm532)))) :::
    (forever (pass_no Eqv_v2.TM1795.eqv (neg RRBAv4.tm532))) :::
    (forever (neg SOCv2_6x2_solved.nonhalt112)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt43)) :::
    (forever (pass_no EqvJoin04.TM4276.eqv (neg SOCv2_6x2_solved.nonhalt43))) :::
    (forever (neg SOCv2_6x2_solved.nonhalt92)) :::
    (forever (pass_no EqvJoin03.TM3176.eqv (neg SOCv2_6x2_solved.nonhalt112))) :::
    (forever (neg SOC_2_4_v4.TM233.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM243.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3177.eqv (neg SOCv2_6x2_solved.nonhalt112))) :::
    (forever (pass_no EqvJoin04.TM4277.eqv (neg SOCv2_6x2_solved.nonhalt43))) :::
    (forever (pass_no EqvJoin04.TM4278.eqv (neg SOCv2_6x2_solved.nonhalt43))) :::
    (forever (pass_no EqvJoin03.TM3178.eqv (neg SOCv2_6x2_solved.nonhalt92))) :::
    (forever (pass_no Eqv.TM114.eqv (pass_no Eqv_v2.TM1996.eqv (neg CounterClass2v2.nonhalt)))) :::
    (one (pass Eqv_v3.TM627.eqv (root k12092)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1996.eqv (neg CounterClass2v2.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm273)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3538.eqv) (neg RWL_mod_v4.nonhalt75469))) :::
    (forever (pass_no EqvJoin04.TM4955.eqv (neg SOCv1_6x2_solved.nonhalt65))) :::
    (forever (pass_no EqvJoin04.TM4956.eqv (neg SOCv1_6x2_solved.nonhalt68))) :::
    (forever (pass_no EqvJoin03.TM3179.eqv (pass_no EqvJoin04.TM4956.eqv (neg SOCv1_6x2_solved.nonhalt68)))) :::
    (forever (pass_no EqvJoin04.TM4957.eqv (neg SOC_2_4_v3.TM93.nonhalt))) :::
    (forever (neg RWL_mod_v2.nonhalt32659)) :::
    (forever (neg SOC_2_4_v3.TM89.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4977.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))) :::
    (forever (neg RWL_mod_v4.nonhalt74174)) :::
    (forever (neg SOC_2_4_v5.TM170.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3180.eqv (pass_no EqvJoin04.TM4955.eqv (neg SOCv1_6x2_solved.nonhalt65)))) :::
    (forever (pass_no EqvJoin03.TM3181.eqv (pass_no EqvJoin04.TM4956.eqv (neg SOCv1_6x2_solved.nonhalt68)))) :::
    (forever (pass_no EqvJoin03.TM3182.eqv (pass_no EqvJoin04.TM4956.eqv (neg SOCv1_6x2_solved.nonhalt68)))) :::
    (forever (pass_no EqvJoin04.TM4279.eqv (pass_no EqvJoin04.TM4957.eqv (neg SOC_2_4_v3.TM93.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4970.eqv) (neg SOCv1_6x2_solved.nonhalt230))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt71)) :::
    (forever (pass_no EqvJoin04.TM4280.eqv (neg SOCv1_6x2_solved.nonhalt71))) :::
    (forever (neg SOC_2_4_v3.TM95.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1114.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1435.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1096.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3538.eqv) (neg RWL_mod_v4.nonhalt75469)))))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt26)) :::
    (forever (pass_no EqvJoin04.TM4281.eqv (neg SOCv1_6x2_solved.nonhalt26))) :::
    (forever (neg SOC_2_4_v3.TM81.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4990.eqv (pass_no EqvJoin04.TM4984.eqv (neg SOCv1_6x2_solved.nonhalt234)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5073.eqv) (neg SOCv1_6x2_solved.nonhalt227))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm362)) eq_refl) :::
    (one (pass Eqv_v2.TM1801.eqv (pos SOBCv5.TM62.halt)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68650)) :::
    (forever (neg NG_v1_Part03.nonhalt13692)) :::
    (forever (pass_no EqvJoin03.TM3183.eqv (neg CTLv1.nonhalt6190))) :::
    (forever (neg NG_v1_Part01.nonhalt12119)) :::
    (forever (pass_no EqvJoin03.TM3184.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3175.eqv) (pass_no Eqv_v2.TM1795.eqv (neg RRBAv4.tm532))))) :::
    (forever (pass_no EqvJoin03.TM3185.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3175.eqv) (pass_no Eqv_v2.TM1795.eqv (neg RRBAv4.tm532))))) :::
    (forever (neg NG_v1_Part02.nonhalt13214)) :::
    (forever (pass_no EqvJoin01.TM945.eqv (neg NG_v1_Part03.nonhalt13585))) :::
    (forever (neg CTLv1.nonhalt24578)) :::
    (forever (neg TCv1_Part01.tm201)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt108)) :::
    (forever (neg NG_v1_Part01.nonhalt8938)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm53)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt66974)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm675)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76932)) :::
    (forever (pass_no EqvJoin03.TM3186.eqv (neg RWL_mod_v5_Part03.nonhalt76932))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1899.eqv) (pass_no EqvJoin02.TM1716.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4750.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5011.eqv) (neg SOCv2_6x2_solved.nonhalt13)))))) :::
    (forever (pass_no Eqv_v2.TM1631.eqv (pass_no EqvJoin04.TM5128.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) :::
    (forever (pass_no EqvJoin03.TM3187.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76511)) :::
    (one (pass Eqv_v2.TM531.eqv (at_slot (slot RWLAccHaltv2_First.tm39))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13196)) :::
    (forever (neg FARv1_Part03_nonhalt151.nonhalt152)) :::
    (forever (pass_no EqvJoin01.TM1312.eqv (neg NG_v1_Part01.nonhalt12123))) :::
    (forever (neg SOC_3_3_v2.TM11.nonhalt)) :::
    k12342 :::
    (forever (neg CTLv1.nonhalt38845)) :::
    (forever (neg CTLv1.nonhalt40110)) :::
    (forever (neg CTLv1.nonhalt11059)) :::
    (forever (pass_no EqvJoin02.TM1804.eqv (neg RWL_mod_v4.nonhalt65535))) :::
    (one (pass Eqv_WordPairs.TM83.eqv (root k10577)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm88)) eq_refl) :::
    (one (pass EqvJoin03.TM3188.eqv (pass Eqv_v2.TM151.eqv (pos SOBCv5.TM10.halt))) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt203)) :::
    (forever (pass_no Eqv_v2.TM101.eqv (neg SOMDCv1.TM6.nonhalt))) :::
    (forever (neg SOMDCv1.TM8.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77177)) :::
    (forever (neg SOC_2_4_v4.TM228.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3189.eqv (neg SOCv2_6x2_solved.nonhalt112))) :::
    (forever (neg SOC_2_4_v4.TM203.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1805.eqv (pass_no EqvJoin03.TM3189.eqv (neg SOCv2_6x2_solved.nonhalt112)))) :::
    (forever (neg SOC_2_4_v4.TM213.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3190.eqv (neg SOCv2_6x2_solved.nonhalt112))) :::
    (forever (pass_no EqvJoin04.TM5054.eqv (neg SOC_2_4_v3.TM81.nonhalt))) :::
    (forever (neg SOCSSv2.TM7.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4924.eqv (pass_no EqvJoin04.TM5054.eqv (neg SOC_2_4_v3.TM81.nonhalt)))) :::
    (forever (neg SOMDC_Class1.TM5.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM433.eqv (neg SOMDC_Class1.TM15.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3191.eqv (pass_no EqvJoin04.TM5054.eqv (neg SOC_2_4_v3.TM81.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM348.eqv (neg SOCSSv2.TM7.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3192.eqv (pass_no EqvJoin04.TM4924.eqv (pass_no EqvJoin04.TM5054.eqv (neg SOC_2_4_v3.TM81.nonhalt))))) :::
    (forever (neg BLECv1.TM20.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM15.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4282.eqv (neg SOC_2_4_v3.TM3.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4989.eqv (neg SOCv1_6x2_solved.nonhalt65))) :::
    (forever (pass_no EqvJoin03.TM3193.eqv (pass_no EqvJoin04.TM4989.eqv (neg SOCv1_6x2_solved.nonhalt65)))) :::
    (forever (neg SOC_2_4_v3.TM118.nonhalt)) :::
    (forever (neg BLECv2.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4997.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4994.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))))) :::
    (forever (pass_no EqvJoin03.TM3194.eqv (pass_no EqvJoin04.TM4997.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4994.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1730.eqv) (pass_no EqvJoin04.TM5141.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))))))) :::
    (forever (neg SOCSSv2.TM11.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4528.eqv) (pass_no Eqv_v4.TM6.eqv (neg SOMDCv3.TM3.nonhalt)))) :::
    (forever (pass_no Eqv.TM105.eqv (pass_no Eqv_v2.TM433.eqv (neg SOMDC_Class1.TM15.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3195.eqv (neg SOCv2_6x2_solved.nonhalt112))) :::
    (forever (pass_no Eqv_v2.TM1371.eqv (neg BECv10.TM38.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM293.eqv (pass_no Eqv_v3.TM294.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))) :::
    (forever (pass_no EqvJoin02.TM1806.eqv (pass_no EqvJoin03.TM3176.eqv (neg SOCv2_6x2_solved.nonhalt112)))) :::
    (forever (pass_no Eqv_v2.TM1767.eqv (neg SOC_2_4_v4.TM219.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3196.eqv (neg SOCv2_6x2_solved.nonhalt112))) :::
    (forever (pass_no EqvJoin03.TM3197.eqv (neg SOCv2_6x2_solved.nonhalt112))) :::
    k12390 :::
    (one (at_slot (slot RRBAHaltv1_Short.tm19)) eq_refl) :::
    (forever (neg SOC_2_4_v5.TM180.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt231)) :::
    (forever (neg SOC_2_4_v3.TM53.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM57.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM61.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt114)) :::
    (forever (pass_no EqvJoin03.TM3198.eqv (neg SOCv1_6x2_solved.nonhalt114))) :::
    (forever (pass_no EqvJoin04.TM4283.eqv (neg SOC_2_4_v5.TM65.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3199.eqv (neg SOCv1_6x2_solved.nonhalt231))) :::
    (forever (neg SOC_2_4_v3.TM50.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1807.eqv (neg SOC_2_4_v5.TM180.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1808.eqv (neg SOCv1_6x2_solved.nonhalt231))) :::
    (forever (neg Indv3_Part05.nonhalt1357)) :::
    (forever (pass_no EqvJoin04.TM4778.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4970.eqv) (neg SOCv1_6x2_solved.nonhalt230)))) :::
    (forever (neg Indv3_Part03.nonhalt706)) :::
    (forever (neg SOC_2_5_v1_First.TM69.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3200.eqv (neg SOC_2_5_v1_First.TM69.nonhalt))) :::
    k12409 :::
    (forever (neg SOC_2_5_v2.TM86.nonhalt)) :::
    (one (pass Eqv_WordPairs.TM95.eqv (pass (@iff_sym _ _ Eqv_WordPairs.TM94.eqv) (root k12409))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm92)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM662.eqv (neg NG_v1_Part01.nonhalt11760))) :::
    (forever (neg SOMDC_Class1.TM9.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt63616)) :::
    (forever (neg SOCSSv2.TM14.nonhalt)) :::
    (forever (neg SOC_2_5_v1_Last.TM21.nonhalt)) :::
    (forever (neg SOC_2_5_v1_First.TM31.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM71.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3201.eqv (neg SOC_2_4_v3.TM71.nonhalt))) :::
    (forever (neg SOCSSv2.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1809.eqv (neg SBCv1_6x2_solved.nonhalt388))) :::
    (one (pass EqvJoin01.TM1306.eqv (at_slot (slot RWLAccHaltv3_Part01.tm335))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1030.eqv (neg NG_v1_Part01.nonhalt12341))) :::
    (forever (neg BECv10.TM10.nonhalt)) :::
    (forever (neg BECv10.TM31.nonhalt)) :::
    (forever (neg BECv10.TM25.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12757)) :::
    (forever (pass_no Eqv_v2.TM1559.eqv (neg CounterClass1.CounterClass1.TM4.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM589.eqv (pass_no Eqv_v2.TM1559.eqv (neg CounterClass1.CounterClass1.TM4.nonhalt)))) :::
    (forever (neg SOC_2_4_v3.TM194.nonhalt)) :::
    (one (pass EqvJoin02.TM1810.eqv (at_slot (slot RWLAccHaltv3_Part01.tm140))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1811.eqv (neg CTLv2_Part02.nonhalt48))) :::
    (forever (pass_no EqvJoin03.TM3202.eqv (neg CTLv2_Part02.nonhalt48))) :::
    (forever (neg CTLv1.nonhalt21995)) :::
    (forever (neg CTLv1.nonhalt22589)) :::
    (forever (neg Indv5_Part01.nonhalt36)) :::
    k12438 :::
    (forever (neg CTLv2_Part08.nonhalt490)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3203.eqv) (pass_no EqvJoin01.TM1253.eqv (neg NG_v1_Part03.nonhalt13508)))) :::
    (forever (pass_no EqvJoin01.TM1253.eqv (neg NG_v1_Part03.nonhalt13508))) :::
    (forever (pass_no Eqv_v2.TM1014.eqv (neg Loop4v4.TM24.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4284.eqv (neg RRBAv1_Part01.tm67))) :::
    (forever (neg FARv1_Part01.nonhalt16)) :::
    (one (at_slot (slot RWLAccHaltv1.tm442)) eq_refl) :::
    (one (pass EqvJoin04.TM4896.eqv (at_slot (slot RWLAccHaltv1.tm442))) eq_refl) :::
    (forever (neg CTLv1.nonhalt584)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1048.eqv) (pass_no EqvJoin01.TM1241.eqv (neg CTLv1.nonhalt24550)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76213)) :::
    (forever (pass_no Eqv_v2.TM720.eqv (neg FARv1_Part03_nonhalt151.nonhalt152))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1104.eqv) (pass_no EqvJoin03.TM3083.eqv (neg SOBCv2.TM6.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM210.eqv) (pass_no EqvJoin03.TM3084.eqv (neg SOBCv2.TM6.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv5.tm384)) eq_refl) :::
    (one (pass EqvJoin04.TM4779.eqv (at_slot (slot RWLAccHaltv5.tm384))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM511.eqv (neg Indv1.nonhalt1096))) :::
    (forever (pass_no EqvJoin01.TM332.eqv (pass_no EqvJoin04.TM4633.eqv (neg Indv3_Part04.nonhalt1051)))) :::
    (forever (pass_no EqvJoin02.TM1812.eqv (neg RWLAcc_v2_Part01.nonhalt17))) :::
    (one (at_slot (slot RWLAccHaltv5.tm351)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1126.eqv (pass_no EqvJoin03.TM3038.eqv (neg RWL_mod_v5_Part03.nonhalt76885)))) :::
    (forever (pass_no EqvJoin01.TM1127.eqv (neg RWL_mod_v5_Part03.nonhalt76885))) :::
    (forever (pass_no EqvJoin01.TM333.eqv (pass_no EqvJoin01.TM1126.eqv (pass_no EqvJoin03.TM3038.eqv (neg RWL_mod_v5_Part03.nonhalt76885))))) :::
    (forever (neg RWL_mod_v4.nonhalt71498)) :::
    (forever (neg SOMDC_Class1.TM39.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM47.eqv (neg SOMDC_Class1.TM39.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm149)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt66494)) :::
    (forever (neg CTLv1.nonhalt22184)) :::
    (one (pass Eqv_v2.TM1959.eqv (root k13095)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM334.eqv) (pass EqvJoin01.TM664.eqv (at_slot (slot RWLAccHaltv6.tm83)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm409)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm158)) eq_refl) :::
    (one (pos BellPair.TM17.halt) eq_refl) :::
    (forever (neg Indv7.tm93)) :::
    (one (at_slot (slot RWLAccHaltv4_Part02.tm256)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm204)) eq_refl) :::
    k12476 :::
    (forever (neg NG_v1_Part02.nonhalt13054)) :::
    (one (pass EqvJoin01.TM1014.eqv (at_slot (slot RWLAccHaltv5.tm321))) eq_refl) :::
    (one (pass EqvJoin01.TM946.eqv (pass EqvJoin03.TM2870.eqv (at_slot (slot RWLAccHaltv5.tm321)))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt64590)) :::
    (forever (pass_no EqvJoin01.TM663.eqv (neg Indv6.tm331))) :::
    (one (pass EqvJoin01.TM664.eqv (at_slot (slot RWLAccHaltv6.tm83))) eq_refl) :::
    (one (pass EqvJoin01.TM665.eqv (at_slot (slot RWLAccHaltv6.tm79))) eq_refl) :::
    (one (pass Eqv_v2.TM2546.eqv (root k9419)) eq_refl) :::
    (one (pass EqvJoin03.TM3204.eqv (at_slot (slot RWLAccHaltv6.tm39))) eq_refl) :::
    (one (pass EqvJoin03.TM3205.eqv (at_slot (slot RWLAccHaltv6.tm39))) eq_refl) :::
    (one (pass EqvJoin03.TM3206.eqv (at_slot (slot RWLAccHaltv6.tm39))) eq_refl) :::
    (one (pass EqvJoin03.TM3207.eqv (pass EqvJoin01.TM1014.eqv (at_slot (slot RWLAccHaltv5.tm321)))) eq_refl) :::
    (one (pass EqvJoin03.TM3208.eqv (pass EqvJoin01.TM1014.eqv (at_slot (slot RWLAccHaltv5.tm321)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2871)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1163)) eq_refl) :::
    (one (pass EqvJoin03.TM3209.eqv (at_slot (slot RWLAccHaltv1.tm2871))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm308)) eq_refl) :::
    (forever (neg SOC_2_4_v3.TM14.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13464)) :::
    (forever (neg Indv5_Part02.nonhalt41)) :::
    (forever (pass_no EqvJoin01.TM1136.eqv (neg NG_v1_Part01.nonhalt11441))) :::
    (forever (neg RWL_mod_v4.nonhalt69205)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm6)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1307.eqv (neg Indv3_Part01.nonhalt131))) :::
    (forever (pass_no Eqv_v2.TM2283.eqv (neg SBCv8.TM1.nonhalt))) :::
    (one (pass EqvJoin04.TM4285.eqv (at_slot (slot UBRRBAHaltv2.tm6))) eq_refl) :::
    (forever (neg IndBECv1._3ary.nonhalt4)) :::
    (forever (pass_no EqvJoin03.TM3210.eqv (neg IndBECv1._3ary.nonhalt4))) :::
    (forever (neg NG_v1_Part02.nonhalt13018)) :::
    (forever (neg TCv1_Part01.tm211)) :::
    (forever (pass_no EqvJoin01.TM1214.eqv (neg RWL_mod_v4.nonhalt73902))) :::
    (forever (neg CPS_LRU_v3.nonhalt56317)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm46)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt69176)) :::
    (forever (neg NG_v1_Part02.nonhalt12951)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1452)) eq_refl) :::
    (forever (neg SOCv2_6x2_solved.nonhalt88)) :::
    (forever (pass_no EqvJoin03.TM3211.eqv (neg SOCv2_6x2_solved.nonhalt88))) :::
    (forever (pass_no EqvJoin03.TM3212.eqv (neg SOCv2_6x2_solved.nonhalt88))) :::
    (forever (neg Sk1Machines_v2.TM23.nonhalt)) :::
    (forever (pass_no Eqv.TM60.eqv (neg Sk1Machines_v2.TM23.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM608.eqv (pass_no Eqv.TM60.eqv (neg Sk1Machines_v2.TM23.nonhalt)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76810)) :::
    (forever (pass_no Eqv_v2.TM595.eqv (neg Sk1Machines_v2.TM25.nonhalt))) :::
    (forever (neg CTLv1.nonhalt34509)) :::
    (forever (neg TCv1_Part01.tm36)) :::
    (forever (neg IndSBCv1.nonhalt106)) :::
    (forever (neg Bouncer_v1.TM2.nonhalt)) :::
    (forever (neg Indv3_Part04.nonhalt1017)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm606)) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt84)) :::
    (forever (pass_no EqvJoin02.TM1813.eqv (pass_no EqvJoin03.TM3161.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3162.eqv) (neg CPS_LRU_v3.nonhalt56664))))) :::
    (forever (pass_no EqvJoin01.TM1333.eqv (neg NG_v1_Part01.nonhalt9840))) :::
    (forever (neg CTLv2_Part08.nonhalt497)) :::
    (forever (pass_no EqvJoin01.TM1115.eqv (neg NG_v1_Part02.nonhalt12578))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76913)) :::
    (forever (neg SOC_2_4_v3.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1163.eqv (pass_no EqvJoin01.TM930.eqv (neg NG_v1_Part01.nonhalt10120)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm743)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt65644)) :::
    (forever (pass_no EqvJoin03.TM3213.eqv (neg RWL_mod_v4.nonhalt65644))) :::
    (forever (neg Loop4Mono.TM51.nonhalt)) :::
    (forever (neg CTLv1.nonhalt2639)) :::
    (forever (pass_no Eqv_v2.TM973.eqv (neg SOBCv9.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM981.eqv (neg CTLv1.nonhalt39288))) :::
    (forever (pass_no EqvJoin04.TM4780.eqv (neg RWL_mod_v5_Part03.nonhalt76895))) :::
    (forever (neg NG_v1_Part01.nonhalt11385)) :::
    (forever (pass_no EqvJoin01.TM335.eqv (neg NG_v1_Part02.nonhalt12861))) :::
    (forever (neg CTLv1.nonhalt19792)) :::
    (forever (pass_no EqvJoin03.TM3214.eqv (neg CTLv1.nonhalt19792))) :::
    (forever (pass_no EqvJoin03.TM3215.eqv (neg CTLv1.nonhalt19792))) :::
    (forever (neg CTLv1.nonhalt18405)) :::
    (forever (neg RWL_mod_v3.nonhalt57029)) :::
    (forever (neg NG_v1_Part02.nonhalt12550)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3216.eqv) (neg RWL_mod_v3.nonhalt56883))) :::
    (forever (neg RWL_mod_v3.nonhalt56883)) :::
    (forever (neg NG_v1_Part02.nonhalt12710)) :::
    (forever (pass_no Eqv_v2.TM1938.eqv (pass_no EqvJoin03.TM4027.eqv (neg CTLv2_Part07_nonhalt398.nonhalt398)))) :::
    (forever (neg SBCv8.TM32.nonhalt)) :::
    k12556 :::
    (forever (pass_no Eqv_v3.TM524.eqv (neg SBCv8.TM32.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt12439)) :::
    (forever (pass_no Eqv_v2.TM1815.eqv (neg M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM336.eqv (neg CPS_LRU_v4.nonhalt67476))) :::
    (one (pass Eqv_v2.TM1203.eqv (at_slot (slot RWLAccHaltv3_Part08.tm698))) eq_refl) :::
    (forever (neg RWLAcc_v1.nonhalt1)) :::
    (forever (pass_no EqvJoin01.TM669.eqv (pass_no EqvJoin03.TM2891.eqv (neg CTLv1.nonhalt39394)))) :::
    (forever (pass_no EqvJoin01.TM670.eqv (pass_no EqvJoin04.TM4756.eqv (neg CTLv1.nonhalt39394)))) :::
    (forever (pass_no EqvJoin01.TM671.eqv (neg CTLv1.nonhalt39394))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm52)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3217.eqv (neg SOC_2_4_v3.TM4.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM512.eqv (neg TCv1_Part01.tm220))) :::
    (forever (pass_no Eqv_Misc.TM39.eqv (neg RGRv3.TM1.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt75455)) :::
    (forever (neg NG_v1_Part02.nonhalt13227)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm97)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77256)) :::
    (forever (neg CTLCertv1.tm205)) :::
    (forever (neg BLECv2.TM5.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11632)) :::
    (forever (pass_no Eqv_v2.TM2222.eqv (neg HLv2_Part02.nonhalt66))) :::
    (forever (neg IndBGAS_Part01.nonhalt127)) :::
    (forever (neg NG_v1_Part01.nonhalt10545)) :::
    (forever (neg BECv1_6x2_solved.nonhalt78)) :::
    (forever (pass_no EqvJoin03.TM3218.eqv (neg BECv1_6x2_solved.nonhalt123))) :::
    (one (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966))) eq_refl) :::
    (one (pass EqvJoin01.TM1031.eqv (pass EqvJoin03.TM2856.eqv (pass (@iff_sym _ _ EqvJoin01.TM982.eqv) (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))))) eq_refl) :::
    (one (pass EqvJoin01.TM1032.eqv (pass EqvJoin04.TM5150.eqv (pass (@iff_sym _ _ EqvJoin01.TM982.eqv) (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm337)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt71179)) :::
    (forever (neg CTLv2_Part09.nonhalt518)) :::
    (one (pos CubicCupHalt_halt1.halt8) eq_refl) ::: nilC).
Qed.

Lemma part024
    (k10494 : Known (TM_from_str (List.nth 113 block038 "")))
    (k12604 : Known (TM_from_str (List.nth 15 block024 "")))
    (k12617 : Known (TM_from_str (List.nth 28 block024 "")))
    (k12621 : Known (TM_from_str (List.nth 32 block024 "")))
    (k12623 : Known (TM_from_str (List.nth 34 block024 "")))
    (k12672 : Known (TM_from_str (List.nth 83 block024 "")))
    (k6937 : Known (TM_from_str (List.nth 28 block057 "")))
    (k8105 : Known (TM_from_str (List.nth 234 block050 "")))
    (k12678 : Known (TM_from_str (List.nth 89 block024 "")))
    (k12684 : Known (TM_from_str (List.nth 95 block024 "")))
    (k6442 : Known (TM_from_str (List.nth 141 block061 "")))
    (k12694 : Known (TM_from_str (List.nth 105 block024 "")))
    (k2387 : Known (TM_from_str (List.nth 34 block090 "")))
    (k12722 : Known (TM_from_str (List.nth 133 block024 "")))
    (k12739 : Known (TM_from_str (List.nth 150 block024 "")))
    (k12760 : Known (TM_from_str (List.nth 171 block024 "")))
    (k12761 : Known (TM_from_str (List.nth 172 block024 ""))) : Covers (List.map TM_from_str block024).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv3_Part02.tm374)) eq_refl) :::
    (one (pass Eqv_v2.TM1735.eqv (root k10494)) eq_refl) :::
    (forever (neg Indv7.tm1)) :::
    (forever (neg RWL_mod_v4.nonhalt68685)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3219.eqv) (neg SOBCv2.TM9.nonhalt))) :::
    (forever (neg SOBCv2.TM9.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm173)) eq_refl) :::
    (forever (neg SOC_2_5_v2.TM27.nonhalt)) :::
    (forever (neg SOC_2_5_v1_First.TM22.nonhalt)) :::
    (forever (neg SOC_2_5_v1_First.TM30.nonhalt)) :::
    (forever (neg SOCSSv2.TM17.nonhalt)) :::
    (forever (neg SOC_2_5_v1_Last.TM20.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm30)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM765.eqv) (pass_no Eqv_v3.TM589.eqv (pass_no Eqv_v2.TM1559.eqv (neg CounterClass1.CounterClass1.TM4.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM562.eqv (neg CounterClass1.CounterClass1.TM4.nonhalt))) :::
    k12604 :::
    (forever (neg SOMDC_Class1.TM37.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM106.eqv (neg SOMDC_Class1.TM37.nonhalt))) :::
    (forever (neg PR_SOC.TM3.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1473.eqv (pass_no EqvJoin03.TM3110.eqv (neg SOBCv2.TM5.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1336.eqv (neg SOBCv2.TM5.nonhalt))) :::
    (forever (neg IndBECv1._3ary.nonhalt1)) :::
    (forever (neg SBCv8.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1237.eqv (pass_no EqvJoin01.TM1307.eqv (neg Indv3_Part01.nonhalt131)))) :::
    (forever (pass_no Eqv_WordPairs.TM79.eqv (neg Sk1Machines_v2.TM23.nonhalt))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76719)) :::
    (forever (neg CTLv2_Part08.nonhalt500)) :::
    (forever (neg NG_v1_Part01.nonhalt9743)) :::
    k12617 :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm437)) eq_refl) :::
    (forever (neg RWLAcc_v1.nonhalt2)) :::
    (forever (neg RRBAv4.tm1902)) :::
    k12621 :::
    (forever (pass_no EqvJoin01.TM1083.eqv (neg NG_v1_Part03.nonhalt13407))) :::
    k12623 :::
    (forever (neg SOCv1_6x2_solved.nonhalt2)) :::
    (forever (pass_no EqvJoin03.TM3220.eqv (neg SOCv1_6x2_solved.nonhalt2))) :::
    (forever (pass_no Eqv_v2.TM2357.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4995.eqv) (neg SOC_2_4_v3.TM93.nonhalt)))) :::
    (forever (neg NG_v1_Part03.nonhalt13673)) :::
    (forever (neg NG_v1_Part01.nonhalt12080)) :::
    (forever (neg NG_v1_Part01.nonhalt11508)) :::
    (forever (neg IndBECv1.Eat2Digit.nonhalt11)) :::
    (forever (pass_no Eqv_v2.TM514.eqv (neg CTLv2_Part03.nonhalt380))) :::
    (forever (neg NG_v1_Part02.nonhalt12479)) :::
    (forever (pass_no EqvJoin04.TM4286.eqv (neg NG_v1_Part02.nonhalt12479))) :::
    (forever (neg FARv1_Part01.nonhalt68)) :::
    (one (pass EqvJoin03.TM3221.eqv (at_slot (slot RWLAccHaltv1.tm2858))) eq_refl) :::
    (forever (neg CTLv1.nonhalt24053)) :::
    (forever (neg NG_v1_Part01.nonhalt11755)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76797)) :::
    (forever (neg NG_v1_Part01.nonhalt11247)) :::
    (forever (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468))))) :::
    (one (pass Eqv_v3.TM540.eqv (root k12672)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm406)) eq_refl) :::
    (one (pass EqvJoin04.TM4287.eqv (at_slot (slot RWLAccHaltv5.tm406))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM514.eqv (neg CPS_LRU_v4.nonhalt63951))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1622.eqv) (pass_no EqvJoin04.TM5058.eqv (neg SOC_2_3_v1.TM211.nonhalt)))) :::
    (forever (neg SOC_2_5_v1_First.TM76.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76978)) :::
    (forever (pass_no Eqv_v2.TM2286.eqv (neg RRBAv4.tm256))) :::
    (forever (neg CTLv1.nonhalt18429)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1041.eqv) (neg CPS_LRU_v4.nonhalt68352))) :::
    (forever (neg NG_v1_Part02.nonhalt12763)) :::
    (one (pass EqvJoin03.TM3222.eqv (at_slot (slot RWLAccHaltv1.tm2858))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5179.eqv (neg Indv3_Part02.nonhalt566))) :::
    (one (at_slot (slot RWLAccHaltv6.tm103)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt122)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5184.eqv) (pass_no EqvJoin04.TM5182.eqv (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468))))))) :::
    (forever (pass_no EqvJoin04.TM5182.eqv (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468)))))) :::
    (forever (pass_no EqvJoin01.TM1397.eqv (pass_no EqvJoin01.TM1347.eqv (neg CTLv1.nonhalt21893)))) :::
    (forever (neg NG_v1_Part01.nonhalt9129)) :::
    (forever (neg CTLv1.nonhalt21875)) :::
    (forever (pass_no Eqv_v2.TM1588.eqv (neg IndSBCv1.nonhalt105))) :::
    (forever (neg Loop3v2.TM38.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt82)) :::
    (forever (neg SBCv6.TM6.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm655)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12554)) :::
    (one (pass Eqv_v2.TM237.eqv (root k6937)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3223.eqv (neg RRBAv1_Part02.tm164))) :::
    (forever (neg NG_v1_Part01.nonhalt466)) :::
    (forever (pass_no Eqv_v2.TM250.eqv (neg RRBAv1_Part01.tm68))) :::
    (one (pass Eqv_Misc.TM58.eqv (root k8105)) eq_refl) :::
    k12672 :::
    (forever (pass_no EqvJoin03.TM3224.eqv (pass_no Eqv_v2.TM250.eqv (neg RRBAv1_Part01.tm68)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part06.tm757)) eq_refl) :::
    (one (pass EqvJoin03.TM3225.eqv (at_slot (slot RWLAccHaltv3_Part06.tm757))) eq_refl) :::
    (forever (neg CTLv1.nonhalt5279)) :::
    (forever (neg NG_v1_Part03.nonhalt13445)) :::
    k12678 :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm200)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm309)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5171.eqv (neg RWL_mod_v4.nonhalt69255))) :::
    (forever (neg Indv6.tm15)) :::
    (one (at_slot (slot RWLAccHaltv5.tm372)) eq_refl) :::
    k12684 :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm216)) eq_refl) :::
    (one (pass EqvJoin04.TM4288.eqv (at_slot (slot RWLAccHaltv2_Last.tm216))) eq_refl) :::
    (one (pass EqvJoin04.TM4289.eqv (at_slot (slot RWLAccHaltv2_Last.tm216))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13458)) :::
    (forever (neg TCv1_Part01.tm317)) :::
    (one (pass Eqv_v2.TM2323.eqv (root k6442)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23394)) :::
    (forever (neg FIB.TM13.nonhalt)) :::
    (forever (neg SOBC157.TM73.nonhalt)) :::
    k12694 :::
    (one (pass Eqv_v2.TM1492.eqv (root k2387)) eq_refl) :::
    (forever (neg SOCSS.TM18.nonhalt)) :::
    (one (pos Sk1Machines_TM104.TM105.halt) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt45070)) :::
    (forever (pass_no Eqv_v2.TM2521.eqv (neg SBCv1_6x2_solved.nonhalt253))) :::
    (forever (pass_no Eqv_v2.TM223.eqv (neg SBCv1_6x2_solved.nonhalt46))) :::
    (forever (neg IndSBCv1.nonhalt80)) :::
    (forever (pass_no EqvJoin03.TM3226.eqv (neg SBCv1_6x2_solved.nonhalt46))) :::
    (forever (pass_no Eqv_v2.TM2149.eqv (neg SBCv1_6x2_solved.nonhalt283))) :::
    (forever (neg FARv1_Part01.nonhalt111)) :::
    (forever (neg FARv1_Part01.nonhalt110)) :::
    (forever (pass_no Eqv_v4.TM5.eqv (neg FARv1_Part01.nonhalt111))) :::
    (forever (neg NG_v1_Part01.nonhalt11451)) :::
    (forever (pass_no EqvJoin01.TM791.eqv (neg RWL_mod_v3.nonhalt57357))) :::
    (forever (neg NG_v1_Part01.nonhalt11053)) :::
    (forever (pass_no Eqv_v2.TM1656.eqv (neg IndBGAS_Part02.nonhalt14))) :::
    (forever (neg SOCSS.TM7.nonhalt)) :::
    (forever (neg SOCSS.TM19.nonhalt)) :::
    (one (pass EqvJoin01.TM792.eqv (at_slot (slot RWLAccHaltv3_Part02.tm522))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1033.eqv (neg TCv1_Part02.tm356))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77125)) :::
    (one (pass EqvJoin03.TM3227.eqv (pass EqvJoin01.TM792.eqv (at_slot (slot RWLAccHaltv3_Part02.tm522)))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt67592)) :::
    (forever (pass_no EqvJoin04.TM4608.eqv (neg CPS_LRU_v4.nonhalt67592))) :::
    (forever (pass_no EqvJoin03.TM3228.eqv (neg RWL_mod_v5_Part04.nonhalt77125))) :::
    (forever (neg CPS_LRU_v3.nonhalt47698)) :::
    (forever (pass_no EqvJoin03.TM3229.eqv (neg CPS_LRU_v3.nonhalt56742))) :::
    k12722 :::
    (one (pos CubicMachines_v2.TM45.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1512)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9820)) :::
    (forever (pass_no EqvJoin04.TM4507.eqv (neg RWL_mod_v4.nonhalt75311))) :::
    (forever (neg NG_v1_Part01.nonhalt11860)) :::
    (one (pass Eqv_v2.TM2228.eqv (pos Sk1Machines_TM104.TM104.halt)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76338)) :::
    (forever (neg TranslatedBellv3.TM2.nonhalt)) :::
    (forever (neg Indv3_Part03.nonhalt885)) :::
    (forever (neg CTLv2_Tail.nonhalt664)) :::
    (forever (neg CTLv1.nonhalt23808)) :::
    (forever (neg Indv3_Part01.nonhalt202)) :::
    (forever (neg SOCSS.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4978.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4970.eqv) (neg SOCv1_6x2_solved.nonhalt230)))) :::
    (forever (pass_no EqvJoin03.TM3230.eqv (pass_no EqvJoin04.TM4978.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4970.eqv) (neg SOCv1_6x2_solved.nonhalt230))))) :::
    (forever (neg SOC_2_4_v3.TM115.nonhalt)) :::
    k12739 :::
    (forever (neg CTLv1.nonhalt12586)) :::
    (forever (neg CTLv2_Part08.nonhalt498)) :::
    (forever (neg NG_v1_Part02.nonhalt12500)) :::
    (forever (pass_no EqvJoin04.TM4972.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM354.eqv) (neg CPS_LRU_v4.nonhalt68873))) :::
    (forever (pass_no EqvJoin01.TM672.eqv (neg TCv1_Part01.tm243))) :::
    (forever (neg TCv1_Part01.tm27)) :::
    (forever (pass_no EqvJoin04.TM4925.eqv (neg TCv1_Part01.tm166))) :::
    (one (pos Others_v3.TM6.halt) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt69818)) :::
    (forever (neg Sk1Class2_v2.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3231.eqv (neg TCv1_Part01.tm166))) :::
    (forever (pass_no EqvJoin03.TM3232.eqv (neg TCv1_Part01.tm166))) :::
    (forever (pass_no EqvJoin02.TM1814.eqv (pass_no EqvJoin03.TM3232.eqv (neg TCv1_Part01.tm166)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76944)) :::
    (forever (pass_no EqvJoin04.TM4290.eqv (neg RWL_mod_v5_Part03.nonhalt76944))) :::
    (forever (neg HLv1_native.nonhalt3)) :::
    (forever (neg Indv5_Part01.nonhalt23)) :::
    (forever (neg NG_v1_Part02.nonhalt13354)) :::
    (one (pass Eqv_v2.TM1714.eqv (at_slot (slot UBRRBAHaltv2.tm105))) eq_refl) :::
    k12760 :::
    k12761 :::
    (forever (pass_no EqvJoin01.TM794.eqv (pass_no EqvJoin03.TM3149.eqv (neg FARv3.nonhalt214)))) :::
    (forever (pass_no EqvJoin01.TM515.eqv (neg FARv3.nonhalt214))) :::
    (forever (neg NG_v1_Part01.nonhalt11555)) :::
    (one (pass Eqv_v2.TM2340.eqv (pass Eqv_v3.TM472.eqv (root k12761))) eq_refl) :::
    (one (pass Eqv.TM54.eqv (root k12761)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt48760)) :::
    (forever (neg NG_v1_Part02.nonhalt13224)) :::
    (one (pass EqvJoin03.TM3233.eqv (at_slot (slot RWLAccHaltv1.tm647))) eq_refl) :::
    (one (pass EqvJoin01.TM1290.eqv (at_slot (slot RWLAccHaltv6.tm140))) eq_refl) :::
    (forever (neg CSv1.TM3.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm441)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1649.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2007.eqv) (pass_no Eqv_v2.TM1324.eqv (neg CSv1.TM3.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM71.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM619.eqv) (neg CSv1.TM3.nonhalt)))) :::
    (one (pass EqvJoin01.TM1293.eqv (pass EqvJoin02.TM2748.eqv (at_slot (slot RWLAccHaltv6.tm140)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM856.eqv (neg CSv1.TM4.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM262.eqv (pass_no EqvJoin03.TM3386.eqv (neg CSv1.TM4.nonhalt)))) :::
    (one (pass EqvJoin04.TM4291.eqv (pos CubicCupHalt_halt1.halt35)) eq_refl) :::
    (one (pass EqvJoin04.TM4292.eqv (pos CubicCupHalt_halt1.halt35)) eq_refl) :::
    (one (pass EqvJoin02.TM1815.eqv (pass EqvJoin04.TM4291.eqv (pos CubicCupHalt_halt1.halt35))) eq_refl) :::
    (one (pass EqvJoin04.TM4293.eqv (pos CubicCupHalt_halt1.halt21)) eq_refl) :::
    (one (pass EqvJoin04.TM4294.eqv (pos CubicCupHalt_halt1.halt21)) eq_refl) :::
    (forever (neg CSv1.TM15.nonhalt)) :::
    (forever (neg Loop4SSv1.TM1.nonhalt)) :::
    (forever (neg FARv2.nonhalt24)) :::
    (forever (neg CTLv1.nonhalt39354)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm18)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2426)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm112)) eq_refl) :::
    (one (pass EqvJoin04.TM4295.eqv (at_slot (slot RWLAccHaltv2_First.tm18))) eq_refl) :::
    (one (pass EqvJoin03.TM3234.eqv (at_slot (slot RWLAccHaltv1.tm2426))) eq_refl) :::
    (forever (neg CTLv1.nonhalt21459)) :::
    (one (pass EqvJoin04.TM4296.eqv (pos CubicCupHalt_halt1.halt21)) eq_refl) :::
    (one (pass EqvJoin01.TM908.eqv (pass (@iff_sym _ _ EqvJoin02.TM1978.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (one (pass EqvJoin01.TM795.eqv (pass (@iff_sym _ _ EqvJoin02.TM1982.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2041.eqv) (pass EqvJoin02.TM2039.eqv (pass EqvJoin01.TM891.eqv (pass (@iff_sym _ _ EqvJoin02.TM1980.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1249.eqv (neg SOC_3_3_v3.TM3.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5077.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4951.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4892.eqv) (pass_no EqvJoin04.TM4891.eqv (neg CTLv1.nonhalt24724)))))) ::: nilC).
Qed.

Lemma part023
    (k12843 : Known (TM_from_str (List.nth 44 block023 "")))
    (k14528 : Known (TM_from_str (List.nth 33 block014 "")))
    (k12871 : Known (TM_from_str (List.nth 72 block023 ""))) : Covers (List.map TM_from_str block023).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv3_Part01.tm114)) eq_refl) :::
    (one (pass EqvJoin03.TM3235.eqv (at_slot (slot RWLAccHaltv3_Part02.tm457))) eq_refl) :::
    (one (pos SOTCv1.TM4.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM909.eqv (neg Indv3_Part03.nonhalt924))) :::
    (forever (pass_no EqvJoin01.TM673.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2140.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))) :::
    (forever (neg BECv1_6x2_solved.nonhalt46)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1579.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2745.eqv) (pass_no Eqv_v2.TM358.eqv (neg SBCv1_6x2_solved.nonhalt18))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5103.eqv) (neg CTLv2_Part02.nonhalt96))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm74)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm646)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt55405)) :::
    (forever (pass_no Eqv_v2.TM2281.eqv (neg RRBAv4.tm312))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm169)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3521.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1876.eqv) (pass_no EqvJoin01.TM1089.eqv (neg CTLv1.nonhalt9993))))) :::
    (forever (neg M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.TM3.nonhalt)) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4351.eqv) (at_slot (slot RWLAccHaltv3_Part03.tm701))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2383.eqv (neg CGASv1.nonhalt37))) :::
    (forever (pass_no EqvJoin01.TM857.eqv (neg RWL_mod_v5_First.nonhalt76179))) :::
    (forever (neg SOC_2_4_v4.TM198.nonhalt)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt48)) :::
    (forever (neg SOC_2_4_v4.TM196.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4781.eqv (neg SOC_2_4_v4.TM196.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2194.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4297.eqv) (neg SOCv2_6x2_solved.nonhalt48)))) :::
    (forever (pass_no EqvJoin04.TM4298.eqv (neg SOCv2_6x2_solved.nonhalt48))) :::
    (forever (pass_no Eqv_v2.TM1088.eqv (neg SOBCv3.TM19.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3236.eqv (pass_no Eqv_v2.TM1088.eqv (neg SOBCv3.TM19.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part06.tm748)) eq_refl) :::
    (one (pos SOBCv6.TM11.halt) eq_refl) :::
    (forever (neg RRBAv3.tm461)) :::
    (forever (neg RRBAv3.tm479)) :::
    (forever (neg CTLv1.nonhalt22526)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm663)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3237.eqv (neg Indv3_Part04.nonhalt1187))) :::
    (forever (neg Indv4_Part02.nonhalt20)) :::
    (forever (pass_no EqvJoin03.TM3238.eqv (neg Indv4_Part02.nonhalt20))) :::
    (forever (pass_no EqvJoin03.TM3239.eqv (neg Indv4_Part02.nonhalt20))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76991)) :::
    (forever (neg NG_v1_Part02.nonhalt12652)) :::
    (one (pass EqvJoin03.TM3240.eqv (at_slot (slot RWLAccHaltv2_First.tm119))) eq_refl) :::
    (one (pass EqvJoin03.TM3241.eqv (pass (@iff_sym _ _ EqvJoin03.TM2868.eqv) (at_slot (slot RWLAccHaltv2_First.tm113)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4543.eqv) (pass Eqv_v2.TM2572.eqv (at_slot (slot RWLAccHaltv3_Part03.tm673)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1765.eqv (neg RRBAv3.tm437))) :::
    (forever (pass_no EqvJoin03.TM3242.eqv (neg NG_v1_Part01.nonhalt9861))) :::
    (forever (pass_no Eqv.TM17.eqv (pass_no Eqv_WordPairs.TM81.eqv (neg Sk1Machines_v2.TM25.nonhalt)))) :::
    k12843 :::
    (forever (neg CPS_LRU_v3.nonhalt55716)) :::
    (forever (pass_no EqvJoin03.TM3243.eqv (neg CPS_LRU_v3.nonhalt55716))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76744)) :::
    (forever (pass_no Eqv_v3.TM598.eqv (pass_no Eqv_WordPairs.TM81.eqv (neg Sk1Machines_v2.TM25.nonhalt)))) :::
    (forever (pass_no Eqv_WordPairs.TM81.eqv (neg Sk1Machines_v2.TM25.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3244.eqv (neg Indv4_Part02.nonhalt20))) :::
    (forever (pass_no EqvJoin03.TM3245.eqv (neg Indv4_Part02.nonhalt20))) :::
    (forever (neg IndBGAS_Part01.nonhalt132)) :::
    (forever (pass_no EqvJoin04.TM4299.eqv (neg IndBGAS_Part01.nonhalt132))) :::
    (one (pass Eqv_v2.TM2088.eqv (pos SOBCv6.TM1.halt)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM201.eqv) (pass EqvJoin04.TM4648.eqv (pass Eqv_v2.TM2196.eqv (pos SOBCv6.TM11.halt)))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12082)) :::
    (forever (neg IndBGAS_Part01.nonhalt76)) :::
    (forever (neg IndSBCv1.nonhalt104)) :::
    (forever (pass_no Eqv_CSv1.Class1.TM43_34.eqv (pass_no (@iff_sym _ _ Eqv.TM77.eqv) (pass_no (@iff_sym _ _ Eqv.TM76.eqv) (pass_no (@iff_sym _ _ Eqv.TM75.eqv) (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt))))))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76412)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76360)) :::
    (forever (neg CTLv2_Tail.nonhalt633)) :::
    (forever (neg NG_v1_Part01.nonhalt10286)) :::
    (forever (pass_no EqvJoin03.TM3246.eqv (neg NG_v1_Part01.nonhalt10286))) :::
    (forever (neg NG_v1_Part03.nonhalt13643)) :::
    (forever (pass_no EqvJoin01.TM910.eqv (neg CTLv1.nonhalt23818))) :::
    (forever (pass_no EqvJoin04.TM4897.eqv (pass_no EqvJoin01.TM910.eqv (neg CTLv1.nonhalt23818)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76933)) :::
    (forever (pass_no EqvJoin03.TM3247.eqv (neg NG_v1_Part01.nonhalt11451))) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm683)) eq_refl) :::
    (one (pass Eqv_v2.TM1039.eqv (root k14528)) eq_refl) :::
    k12871 :::
    (forever (neg CTLv2_Part02.nonhalt83)) :::
    (forever (pass_no Eqv_v3.TM640.eqv (pass_no Eqv_CSv1.Class1.TM43_34.eqv (pass_no (@iff_sym _ _ Eqv.TM77.eqv) (pass_no (@iff_sym _ _ Eqv.TM76.eqv) (pass_no (@iff_sym _ _ Eqv.TM75.eqv) (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28))) :::
    (forever (pass_no EqvJoin02.TM1816.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28)))) :::
    (forever (pass_no EqvJoin02.TM1817.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28)))) :::
    (forever (neg FractalType0.TM36.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11745)) :::
    (forever (neg CPS_LRU_v4.nonhalt68318)) :::
    (forever (neg CPS_LRU_v4.nonhalt66777)) :::
    (forever (neg CTLv2_Part03.nonhalt285)) :::
    (forever (pass_no EqvJoin01.TM337.eqv (neg CTLv2_Part03.nonhalt285))) :::
    (forever (neg NG_v1_Part02.nonhalt12759)) :::
    (forever (pass_no EqvJoin03.TM3248.eqv (neg NG_v1_Part02.nonhalt12759))) ::: nilC).
Qed.

Lemma part022
    (k12904 : Known (TM_from_str (List.nth 19 block022 ""))) : Covers (List.map TM_from_str block022).
Proof.
  exact (
    (forever (neg Indv4_Part02.nonhalt35)) :::
    (forever (neg NG_v1_Part02.nonhalt13144)) :::
    (forever (neg NG_v1_Part01.nonhalt12066)) :::
    (one (pos M_1RB0RC_1RC1LB_1LD1RA_1LE0LB_HHH1LF_0LF0LC.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11156)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75740)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1928.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1935.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1637.eqv) (pass_no EqvJoin01.TM1324.eqv (neg Indv3_Part03.nonhalt912)))))) :::
    (forever (neg NG_v1_Part01.nonhalt12310)) :::
    (forever (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))) :::
    (forever (pass_no EqvJoin01.TM675.eqv (pass_no EqvJoin02.TM1665.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))) :::
    (forever (neg NG_v1_Part01.nonhalt10257)) :::
    (forever (pass_no EqvJoin04.TM4300.eqv (neg NG_v1_Part01.nonhalt10257))) :::
    (forever (neg CPS_LRU_v4.nonhalt65304)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm51)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm87)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt74)) :::
    (forever (pass_no EqvJoin03.TM3249.eqv (neg NG_v1_Part01.nonhalt12310))) :::
    (forever (pass_no EqvJoin01.TM676.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2138.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))) :::
    (forever (pass_no EqvJoin01.TM338.eqv (neg IndBGAS_Part01.nonhalt74))) :::
    k12904 :::
    (forever (neg RWL_mod_v4.nonhalt73930)) :::
    (forever (neg CPS_LRU_v3.nonhalt57115)) :::
    (forever (neg NG_v1_Part01.nonhalt10450)) :::
    (forever (neg NG_v1_Part03.nonhalt13499)) :::
    (forever (neg NG_v1_Part01.nonhalt8744)) :::
    (forever (pass_no EqvJoin01.TM1108.eqv (pass_no EqvJoin01.TM1299.eqv (neg NG_v1_Part03.nonhalt13419)))) :::
    (forever (pass_no EqvJoin01.TM1274.eqv (neg NG_v1_Part01.nonhalt7572))) :::
    (forever (neg IndBGAS_Part01.nonhalt48)) :::
    (forever (neg Indv5_Part02.nonhalt38)) :::
    (forever (neg TCv1_Part01.tm198)) :::
    (forever (pass_no EqvJoin01.TM911.eqv (neg NG_v1_Part01.nonhalt11441))) :::
    (forever (pass_no EqvJoin01.TM912.eqv (neg RWL_mod_v4.nonhalt69231))) :::
    (forever (neg NG_v1_Part01.nonhalt10603)) :::
    (forever (neg CTLv1.nonhalt19799)) :::
    (forever (pass_no EqvJoin03.TM3250.eqv (neg CTLv1.nonhalt19799))) :::
    (forever (neg NG_v1_Part01.nonhalt9970)) :::
    (forever (pass_no EqvJoin04.TM4301.eqv (neg NG_v1_Part01.nonhalt9970))) :::
    (forever (pass_no EqvJoin01.TM913.eqv (neg NG_v1_Part02.nonhalt12447))) :::
    (one (at_slot (slot IndHaltv2.tm101)) eq_refl) :::
    (forever (neg CGAS_others.TM2.nonhalt)) :::
    (one (pass EqvJoin04.TM5080.eqv (at_slot (slot RWLAccHaltv1.tm865))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13469)) :::
    (forever (pass_no EqvJoin04.TM4302.eqv (neg NG_v1_Part03.nonhalt13469))) :::
    (forever (neg IndBECv1._3ary.nonhalt5)) :::
    (forever (pass_no EqvJoin03.TM3251.eqv (neg IndBECv1._3ary.nonhalt5))) :::
    (forever (neg NG_v1_Part02.nonhalt13030)) :::
    (forever (neg CTLv1.nonhalt11544)) :::
    (forever (neg SBCv8.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1280.eqv (neg Indv3_Part01.nonhalt131))) :::
    (forever (neg BTCv3.TM5.nonhalt)) :::
    (forever (neg TCv1_Part01.tm204)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2688)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1949.eqv (neg CTLv1.nonhalt16523))) :::
    (one (pass EqvJoin03.TM3252.eqv (at_slot (slot RWLAccHaltv1.tm2688))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm18)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10168)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3612.eqv) (neg CPS_LRU_v4.nonhalt68638))) :::
    (forever (pass_no EqvJoin03.TM3253.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3612.eqv) (neg CPS_LRU_v4.nonhalt68638)))) :::
    (forever (neg NG_v1_Part01.nonhalt9379)) :::
    (forever (neg FARv3.nonhalt210)) :::
    (forever (neg CTLv2_Tail.nonhalt663)) :::
    (one (pass EqvJoin03.TM3254.eqv (at_slot (slot RWLAccHaltv3_Part02.tm550))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9965)) :::
    (forever (neg SOC_2_4_v3.TM13.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76287)) :::
    (forever (pass_no EqvJoin04.TM4303.eqv (neg RWL_mod_v5_First.nonhalt76287))) :::
    (forever (neg Indv4_Part01.nonhalt12)) :::
    (one (at_slot (slot RWLAccHaltv1.tm291)) eq_refl) :::
    (one (pos SOBLv1.TM4.halt) eq_refl) :::
    (forever (neg CTLv2_Part10_nonhalt578.nonhalt578)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76749)) :::
    (forever (pass_no EqvJoin03.TM3255.eqv (neg RWL_mod_v5_Part03.nonhalt76749))) :::
    (one (at_slot (slot RWLAccHaltv1.tm507)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM947.eqv (pass_no EqvJoin01.TM1252.eqv (neg NG_v1_Part02.nonhalt13013)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm636)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt67656)) :::
    (one (at_slot (slot RWLAccHaltv1.tm910)) eq_refl) :::
    (one (pos SOBLv2.TM3.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9692)) :::
    (forever (neg TCv1_Part01.tm156)) :::
    (forever (neg PR_SOC.TM2.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1723.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3219.eqv) (neg SOBCv2.TM9.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1904.eqv) (pass_no EqvJoin03.TM3280.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3219.eqv) (neg SOBCv2.TM9.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1444.eqv (neg SOBCv2.TM9.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm656)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5144.eqv (neg CTLv1.nonhalt6474))) :::
    (one (pass EqvJoin01.TM1254.eqv (at_slot (slot RWLAccHaltv1.tm2709))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1194.eqv (neg NG_v1_Part02.nonhalt12465))) :::
    (forever (neg CPS_LRU_v4.nonhalt63142)) :::
    (forever (pass_no Eqv_v2.TM1663.eqv (neg Loop4v4.TM24.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt73696)) :::
    (forever (neg PR_SOMDC_Class1.TM3.nonhalt)) :::
    (forever (neg CTLv2_Part03.nonhalt345)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm102)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm568)) eq_refl) :::
    (forever (neg SBCv8.TM10.nonhalt)) :::
    (forever (neg SBCv2.nonhalt27)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76877)) :::
    (one (pass EqvJoin01.TM858.eqv (pass (@iff_sym _ _ EqvJoin01.TM965.eqv) (pass EqvJoin01.TM528.eqv (at_slot (slot RWLAccHaltv1.tm1601))))) eq_refl) :::
    (one (pass EqvJoin01.TM859.eqv (pass (@iff_sym _ _ EqvJoin01.TM966.eqv) (pass EqvJoin03.TM3613.eqv (pass EqvJoin01.TM528.eqv (at_slot (slot RWLAccHaltv1.tm1601)))))) eq_refl) ::: nilC).
Qed.

Lemma part021
    (k12997 : Known (TM_from_str (List.nth 12 block021 "")))
    (k13017 : Known (TM_from_str (List.nth 32 block021 "")))
    (k15773 : Known (TM_from_str (List.nth 52 block003 "")))
    (k15760 : Known (TM_from_str (List.nth 39 block003 "")))
    (k13067 : Known (TM_from_str (List.nth 82 block021 "")))
    (k10004 : Known (TM_from_str (List.nth 315 block041 "")))
    (k13074 : Known (TM_from_str (List.nth 89 block021 "")))
    (k13095 : Known (TM_from_str (List.nth 110 block021 "")))
    (k13104 : Known (TM_from_str (List.nth 119 block021 "")))
    (k13121 : Known (TM_from_str (List.nth 136 block021 "")))
    (k10820 : Known (TM_from_str (List.nth 53 block035 "")))
    (k13176 : Known (TM_from_str (List.nth 191 block021 "")))
    (k13191 : Known (TM_from_str (List.nth 206 block021 "")))
    (k13219 : Known (TM_from_str (List.nth 234 block021 "")))
    (k13250 : Known (TM_from_str (List.nth 265 block021 ""))) : Covers (List.map TM_from_str block021).
Proof.
  exact (
    (forever (neg TCv1_Part01.tm336)) :::
    (forever (neg CTLCertv1.tm243)) :::
    (one (pass EqvJoin01.TM948.eqv (at_slot (slot RWLAccHaltv6.tm21))) eq_refl) :::
    (forever (neg CTLv1.nonhalt10652)) :::
    (forever (pass_no EqvJoin01.TM1348.eqv (neg CPS_LRU_v3.nonhalt47771))) :::
    (forever (pass_no EqvJoin01.TM1344.eqv (pass_no EqvJoin03.TM3052.eqv (neg CPS_LRU_v3.nonhalt47771)))) :::
    (forever (pass_no EqvJoin01.TM1349.eqv (pass_no EqvJoin03.TM3051.eqv (neg CPS_LRU_v3.nonhalt47771)))) :::
    (forever (pass_no EqvJoin01.TM339.eqv (pass_no EqvJoin01.TM1344.eqv (pass_no EqvJoin03.TM3052.eqv (neg CPS_LRU_v3.nonhalt47771))))) :::
    (forever (neg NG_v1_Part01.nonhalt11633)) :::
    (one (at_slot (slot RWLAccHaltv5.tm381)) eq_refl) :::
    (one (pass EqvJoin04.TM4898.eqv (at_slot (slot RWLAccHaltv5.tm381))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3256.eqv (neg NG_v1_Part03.nonhalt13585))) :::
    k12997 :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm9_tm9.tm9)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12833)) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4519.eqv) (at_slot (slot RWLAccHaltv2_First.tm153))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68772)) :::
    (forever (neg RRBAv1_Part01.tm137)) :::
    (forever (neg RRBAv1_Part01.tm138)) :::
    (forever (neg RRBAv1_Part02.tm147)) :::
    (forever (neg RRBAv1_Part01.tm136)) :::
    (forever (pass_no EqvJoin03.TM3257.eqv (neg RRBAv1_Part01.tm138))) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt31)) :::
    (one (at_slot (slot RWLAccHaltv5.tm403)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1818.eqv (neg RWLAcc_v2_Part01.nonhalt31))) :::
    (forever (neg NG_v1_Part01.nonhalt11261)) :::
    (forever (pass_no EqvJoin02.TM1819.eqv (neg NG_v1_Part01.nonhalt11261))) :::
    (forever (neg Sk1Class2_v1.TM3.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt75210)) :::
    (forever (neg Indv3_Part01.nonhalt296)) :::
    (forever (neg Indv3_Part04.nonhalt1082)) :::
    (forever (neg Indv3_Part04.nonhalt1081)) :::
    k13017 :::
    (forever (pass_no EqvJoin01.TM1015.eqv (neg Indv1.nonhalt753))) :::
    (forever (pass_no EqvJoin04.TM4304.eqv (neg CTLv2_Part03.nonhalt345))) :::
    (forever (neg Indv3_Part01.nonhalt121)) :::
    (forever (pass_no Eqv_v2.TM1419.eqv (neg IndBGAS_Part01.nonhalt101))) :::
    (forever (pass_no Eqv_v3.TM96.eqv (pass_no Eqv_v3.TM97.eqv (neg FractalType7v2.TM14.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2297.eqv (neg FractalType7v3.TM16.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2585.eqv (pass_no Eqv_v3.TM97.eqv (neg FractalType7v2.TM14.nonhalt)))) :::
    (forever (pass_no EqvJoin01.TM1243.eqv (neg NG_v1_Part02.nonhalt13084))) :::
    (forever (pass_no Eqv_v3.TM95.eqv (neg FractalType7.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM97.eqv (neg FractalType7v2.TM14.nonhalt))) :::
    (forever (neg FractalType7v3.TM16.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4899.eqv (pass_no Eqv_v2.TM1419.eqv (neg IndBGAS_Part01.nonhalt101)))) :::
    (forever (neg Indv3_Part04.nonhalt1058)) :::
    (forever (neg IndBGAS_Part01.nonhalt96)) :::
    (forever (neg Indv3_Part04.nonhalt1070)) :::
    (forever (pass_no EqvJoin04.TM4305.eqv (neg Indv3_Part04.nonhalt1058))) :::
    (forever (pass_no EqvJoin04.TM4306.eqv (neg IndBGAS_Part01.nonhalt96))) :::
    (forever (pass_no EqvJoin04.TM4307.eqv (neg Indv3_Part04.nonhalt1070))) :::
    (forever (neg IndBGAS_Part01.nonhalt98)) :::
    (forever (neg IndBGAS_Part01.nonhalt100)) :::
    (forever (neg FractalType7v2.TM5.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM98.eqv (neg FractalType7v3.TM16.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM94.eqv (pass_no Eqv_v3.TM95.eqv (neg FractalType7.TM6.nonhalt)))) :::
    (forever (neg FractalType7v2.TM14.nonhalt)) :::
    (forever (neg FractalType7.TM6.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2129.eqv (pass_no Eqv_v3.TM96.eqv (pass_no Eqv_v3.TM97.eqv (neg FractalType7v2.TM14.nonhalt))))) :::
    (forever (neg FractalType7.TM3.nonhalt)) :::
    (forever (neg FractalType7v2.TM9.nonhalt)) :::
    (one (pass Eqv_v2.TM1966.eqv (at_slot (slot RWLAccHaltv8_Part01_tm5_tm5.tm5))) eq_refl) :::
    (one (pass Eqv_v2.TM2014.eqv (root k15773)) eq_refl) :::
    (forever (neg CTLv1.nonhalt18510)) :::
    (forever (pass_no EqvJoin02.TM1820.eqv (neg CTLv1.nonhalt18510))) :::
    (one (pass Eqv_v2.TM2329.eqv (at_slot (slot RWLAccHaltv4_Part01.tm249))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13656)) :::
    (forever (pass_no EqvJoin01.TM1173.eqv (neg NG_v1_Part01.nonhalt11340))) :::
    (forever (neg CTLv2_Part10_nonhalt570.nonhalt571)) :::
    (one (pass Eqv_v2.TM147.eqv (root k15760)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm385)) eq_refl) :::
    (one (pass Eqv_v3.TM191.eqv (pos SOTCv1.TM4.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM190.eqv (pass Eqv_v3.TM191.eqv (pos SOTCv1.TM4.halt))) eq_refl) :::
    (forever (neg CTLv2_Tail.nonhalt653)) :::
    (forever (neg CTLv2_Tail.nonhalt652)) :::
    (one (pass Eqv_v2.TM645.eqv (at_slot (slot RWLAccHaltv3_Only_tm769.tm769))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM154.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2229.eqv) (pass Eqv_v2.TM1741.eqv (at_slot (slot RWLAccHaltv3_Only_tm769.tm769))))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76889)) :::
    (forever (pass_no EqvJoin03.TM3258.eqv (neg RWL_mod_v5_Part03.nonhalt76889))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76048)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm65)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt59126)) :::
    k13067 :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM55.eqv) (pass Eqv_Misc.TM56.eqv (root k10004))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2526)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1499)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM12.eqv (neg SOMDC_Class1.TM48.nonhalt))) :::
    (forever (neg SOMDC_Class1.TM48.nonhalt)) :::
    (forever (neg CTLv2_Part04.nonhalt391)) :::
    k13074 :::
    (forever (neg NG_v1_Part01.nonhalt12385)) :::
    (one (at_slot (slot RWLAccHaltv1.tm915)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1016.eqv (pass_no EqvJoin01.TM1272.eqv (neg CTLv1.nonhalt24428)))) :::
    (forever (neg CGASv1.nonhalt6)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm402)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt64583)) :::
    (forever (neg CGASv1.nonhalt39)) :::
    (forever (pass_no EqvJoin04.TM4308.eqv (neg CGASv1.nonhalt6))) :::
    (forever (pass_no EqvJoin04.TM4309.eqv (neg CGASv1.nonhalt6))) :::
    (forever (neg CGASv1.nonhalt7)) :::
    (forever (neg CGASv1.nonhalt9)) :::
    (forever (neg CPS_LRU_v4.nonhalt67296)) :::
    (forever (neg NG_v1_Part02.nonhalt13228)) :::
    (forever (neg NG_v1_Part02.nonhalt13322)) :::
    (forever (neg CTLv1.nonhalt24068)) :::
    (forever (neg NG_v1_Part02.nonhalt13276)) :::
    (forever (neg CTLv1.nonhalt24451)) :::
    (forever (neg RRBAv1_Part01.tm129)) :::
    (forever (pass_no EqvJoin03.TM3259.eqv (neg RRBAv1_Part01.tm129))) :::
    (forever (pass_no EqvJoin03.TM3260.eqv (neg RRBAv1_Part01.tm129))) :::
    k13095 :::
    (forever (pass_no EqvJoin01.TM796.eqv (neg RWL_mod_v5_Part04.nonhalt77187))) :::
    (one (at_slot (slot RWLAccHaltv5.tm332)) eq_refl) :::
    (one (pass EqvJoin03.TM3261.eqv (at_slot (slot RWLAccHaltv5.tm332))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3262.eqv) (at_slot (slot RWLAccHaltv6.tm60))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm60)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt69301)) :::
    (forever (neg Indv6.tm457)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm194)) eq_refl) :::
    k13104 :::
    (one (pass EqvJoin01.TM340.eqv (at_slot (slot RWLAccHaltv6.tm60))) eq_refl) :::
    (one (pass EqvJoin03.TM3263.eqv (pass (@iff_sym _ _ EqvJoin03.TM3262.eqv) (at_slot (slot RWLAccHaltv6.tm60)))) eq_refl) :::
    (one (pass EqvJoin03.TM3264.eqv (pass (@iff_sym _ _ EqvJoin03.TM3262.eqv) (at_slot (slot RWLAccHaltv6.tm60)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv4_Part02.tm254)) eq_refl) :::
    (one (pass EqvJoin03.TM3265.eqv (at_slot (slot RWLAccHaltv4_Part02.tm254))) eq_refl) :::
    (forever (neg RWL_mod_v2.nonhalt31381)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm223)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM861.eqv (neg NG_v1_Part02.nonhalt13216))) :::
    (one (pass EqvJoin03.TM3266.eqv (at_slot (slot RWLAccHaltv5.tm332))) eq_refl) :::
    (one (pass EqvJoin03.TM3267.eqv (at_slot (slot RWLAccHaltv5.tm332))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1821.eqv (neg NG_v1_Part01.nonhalt11633))) :::
    (forever (neg RWL_mod_v3.nonhalt54676)) :::
    (forever (pass_no EqvJoin03.TM3268.eqv (neg RWL_mod_v3.nonhalt54676))) :::
    (forever (pass_no Eqv_v2.TM2103.eqv (neg FARv1_Part01.nonhalt96))) :::
    (forever (neg CTLv1.nonhalt7013)) :::
    (forever (pass_no EqvJoin02.TM1822.eqv (neg CTLv1.nonhalt7013))) :::
    k13121 :::
    (one (at_slot (slot RWLAccHaltv1.tm2935)) eq_refl) :::
    (one (pass EqvJoin03.TM3269.eqv (at_slot (slot RWLAccHaltv1.tm2935))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm21_tm21.tm21)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt72697)) :::
    (one (pass EqvJoin01.TM862.eqv (at_slot (slot RWLAccHaltv5.tm371))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM162.eqv (neg FractalMisc.TM13.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3270.eqv (neg CTLv1.nonhalt7013))) :::
    (forever (pass_no EqvJoin01.TM341.eqv (pass_no EqvJoin02.TM1822.eqv (neg CTLv1.nonhalt7013)))) :::
    (forever (pass_no EqvJoin01.TM342.eqv (neg CTLv1.nonhalt7013))) :::
    (forever (neg CTLv1.nonhalt15689)) :::
    (forever (neg CTLv1.nonhalt15150)) :::
    (forever (pass_no EqvJoin03.TM3271.eqv (neg CTLv1.nonhalt15150))) :::
    (forever (neg NG_v1_Part02.nonhalt13108)) :::
    (forever (neg CTLv1.nonhalt11587)) :::
    (forever (neg CTLv1.nonhalt33810)) :::
    (forever (pass_no EqvJoin03.TM3272.eqv (neg CTLv1.nonhalt11587))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3273.eqv) (pass Eqv_v2.TM634.eqv (at_slot (slot RWLAccHaltv8_Part01_tm15_tm15.tm15)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm1.tm1)) eq_refl) :::
    (one (pass Eqv_v2.TM634.eqv (at_slot (slot RWLAccHaltv8_Part01_tm15_tm15.tm15))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm357)) eq_refl) :::
    (one (pass Eqv_v2.TM2134.eqv (at_slot (slot RWLAccHaltv8_Part01_tm13.tm14))) eq_refl) :::
    (one (pass Eqv_v2.TM2451.eqv (at_slot (slot RWLAccHaltv4_Part01.tm240))) eq_refl) :::
    (forever (neg TCv1_Part01.tm143)) :::
    (forever (pass_no EqvJoin01.TM1213.eqv (neg TCv1_Part01.tm93))) :::
    (forever (neg TranslatedBell.TM2.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt96)) :::
    (forever (neg CTLv1.nonhalt15378)) :::
    (forever (neg CTLv1.nonhalt15217)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm471)) eq_refl) :::
    (forever (neg M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv5.tm394)) eq_refl) :::
    (one (pass Eqv_v2.TM2266.eqv (at_slot (slot RWLAccHaltv4_Part01.tm231))) eq_refl) :::
    (one (pass Eqv_v2.TM2027.eqv (at_slot (slot RWLAccHaltv4_Part01.tm231))) eq_refl) :::
    (one (pass EqvJoin01.TM863.eqv (at_slot (slot RWLAccHaltv5.tm393))) eq_refl) :::
    (one (pass EqvJoin01.TM864.eqv (at_slot (slot RWLAccHaltv6.tm51))) eq_refl) :::
    (one (pass EqvJoin01.TM865.eqv (at_slot (slot RWLAccHaltv5.tm397))) eq_refl) :::
    (one (pass EqvJoin03.TM3274.eqv (pass EqvJoin01.TM863.eqv (at_slot (slot RWLAccHaltv5.tm393)))) eq_refl) :::
    (one (pass Eqv_v2.TM1960.eqv (root k10820)) eq_refl) :::
    (one (pass EqvJoin01.TM343.eqv (pass EqvJoin03.TM3274.eqv (pass EqvJoin01.TM863.eqv (at_slot (slot RWLAccHaltv5.tm393))))) eq_refl) :::
    (one (pass EqvJoin03.TM3275.eqv (pass EqvJoin01.TM863.eqv (at_slot (slot RWLAccHaltv5.tm393)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM868.eqv (neg RWL_mod_v5_Part04.nonhalt77231))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76640)) :::
    (forever (neg FARv3.nonhalt251)) :::
    (forever (neg CTLv2_Tail.nonhalt661)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm56)) eq_refl) :::
    (forever (neg S18.TM1.nonhalt)) :::
    (one (pass Eqv_v2.TM2273.eqv (pass EqvJoin02.TM1762.eqv (at_slot (slot RWLAccHaltv3_Part03.tm689)))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13369)) :::
    (one (pass Eqv_v2.TM1112.eqv (at_slot (slot UBRRBAHaltv2.tm18))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt60081)) :::
    (forever (neg CTLv1.nonhalt23961)) :::
    (forever (pass_no EqvJoin04.TM4310.eqv (neg CTLv1.nonhalt23961))) :::
    (one (at_slot (slot RWLAccHaltv1.tm549)) eq_refl) :::
    (forever (neg CTLv2_Tail.nonhalt604)) :::
    k13176 :::
    (one (at_slot (slot RWLAccHaltv6.tm145)) eq_refl) :::
    (one (pass EqvJoin03.TM3276.eqv (at_slot (slot RWLAccHaltv6.tm145))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77140)) :::
    (forever (pass_no EqvJoin04.TM4311.eqv (neg RWL_mod_v5_Part04.nonhalt77140))) :::
    (one (at_slot (slot RWLAccHaltv1.tm400)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2553)) eq_refl) :::
    (one (pass EqvJoin04.TM4312.eqv (at_slot (slot RWLAccHaltv1.tm2553))) eq_refl) :::
    (one (pass Eqv_v2.TM2580.eqv (at_slot (slot RWLAccHaltv7_Part01_tm9_tm9.tm9))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm706)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4950.eqv) (at_slot (slot RWLAccHaltv2_First.tm147))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM869.eqv (neg RWL_mod_v4.nonhalt75700))) :::
    (forever (neg TCv1_Part01.tm238)) :::
    (one (at_slot (slot RWLAccHaltv6.tm127)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM798.eqv (neg Indv4_Part02.nonhalt29))) :::
    k13191 :::
    (one (pass Eqv_v3.TM178.eqv (root k13191)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm201)) eq_refl) :::
    (forever (neg TCv2_Part15.tm64)) :::
    (forever (neg NG_v1_Part02.nonhalt12517)) :::
    (forever (neg NG_v1_Part02.nonhalt12544)) :::
    (one (at_slot (slot RWLAccHaltv6.tm110)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm418)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75154)) :::
    (forever (pass_no EqvJoin01.TM870.eqv (neg NG_v1_Part02.nonhalt12868))) :::
    (forever (neg NG_v1_Part02.nonhalt12709)) :::
    (forever (pass_no EqvJoin01.TM871.eqv (neg RWL_mod_v5_First.nonhalt76646))) :::
    (forever (neg CTLv2_Part09.nonhalt535)) :::
    (forever (neg NG_v1_Part02.nonhalt12789)) :::
    (forever (neg CTLv1.nonhalt39890)) :::
    (forever (neg CTLv2_Part09.nonhalt531)) :::
    (forever (neg NG_v1_Part02.nonhalt12727)) :::
    (forever (neg NG_v1_Part02.nonhalt12829)) :::
    (forever (pass_no EqvJoin04.TM4313.eqv (neg CTLv2_Part09.nonhalt531))) :::
    (forever (pass_no EqvJoin01.TM344.eqv (neg NG_v1_Part02.nonhalt12833))) :::
    (forever (neg NG_v1_Part03.nonhalt13573)) :::
    (forever (neg BLv3.TM2.nonhalt)) :::
    (forever (neg CTLv2_Part09.nonhalt536)) :::
    (forever (pass_no EqvJoin04.TM4314.eqv (neg CTLv2_Part09.nonhalt531))) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm29.tm33)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1847)) eq_refl) :::
    (one (pass EqvJoin03.TM3277.eqv (at_slot (slot RWLAccHaltv7_Part01_tm29.tm33))) eq_refl) :::
    (forever (neg FARv1_Part02.nonhalt136)) :::
    k13219 :::
    (one (pass Eqv_v2.TM2082.eqv (at_slot (slot RWLAccHaltv6.tm138))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4315.eqv (neg RWL_mod_v5_First.nonhalt76287))) :::
    (forever (pass_no EqvJoin04.TM4316.eqv (neg RWL_mod_v5_First.nonhalt76287))) :::
    (forever (neg RWL_mod_v4.nonhalt64276)) :::
    (forever (neg RWL_mod_v4.nonhalt75313)) :::
    (forever (pass_no Eqv_v2.TM1659.eqv (neg BGASv2.TM17.nonhalt))) :::
    (forever (neg BGASv2.TM18.nonhalt)) :::
    (forever (neg BGASv2.TM13.nonhalt)) :::
    (forever (neg CTLv1.nonhalt16765)) :::
    (forever (pass_no Eqv_v2.TM1237.eqv (neg FARv3.nonhalt179))) :::
    (one (pos PR84.TM2.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2852)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM307.eqv (neg Loop4v4.TM24.nonhalt))) :::
    (forever (neg RRBAv3.tm409)) :::
    (forever (pass_no EqvJoin04.TM4317.eqv (neg RRBAv3.tm409))) :::
    (forever (pass_no EqvJoin04.TM4318.eqv (neg RRBAv3.tm409))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1046)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1238)) eq_refl) :::
    (forever (neg Indv6.tm50)) :::
    (forever (pass_no Eqv_v2.TM1356.eqv (neg SOMDCv3.TM1.nonhalt))) :::
    (forever (neg RRBAv1_Part01.tm72)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1146)) eq_refl) :::
    (one (pass EqvJoin04.TM4319.eqv (at_slot (slot RWLAccHaltv1.tm1146))) eq_refl) :::
    (forever (neg PR_SOMDC_Class1.TM2.nonhalt)) :::
    (one (pass EqvJoin04.TM4320.eqv (at_slot (slot RWLAccHaltv1.tm1146))) eq_refl) :::
    (forever (neg SOC5255Group.TM54.nonhalt)) :::
    (forever (neg SOMDCv3.TM1.nonhalt)) :::
    (forever (neg CTLv2_Part08.nonhalt422)) :::
    (forever (neg CTLv2_Part08.nonhalt439)) :::
    (forever (pass_no EqvJoin01.TM516.eqv (neg CTLv1.nonhalt21167))) :::
    k13250 :::
    (forever (neg FARv1_Part01.nonhalt67)) :::
    (forever (pass_no EqvJoin01.TM1109.eqv (neg Indv3_Part04.nonhalt1250))) :::
    (forever (neg TCv2_Part03.tm19)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm17)) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt41)) :::
    (forever (pass_no Eqv_v2.TM839.eqv (neg SBCv2_6x2_solved.nonhalt7))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2482)) eq_refl) :::
    (one (pass EqvJoin04.TM4321.eqv (at_slot (slot RWLAccHaltv1.tm2482))) eq_refl) :::
    (one (pass EqvJoin01.TM1017.eqv (at_slot (slot RWLAccHaltv3_Part02.tm576))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11008)) :::
    (one (at_slot (slot RWLAccHaltv9_Part01_tm3_tm4.tm4)) eq_refl) ::: nilC).
Qed.

Lemma part020
    (k977 : Known (TM_from_str (List.nth 81 block105 "")))
    (k13344 : Known (TM_from_str (List.nth 82 block020 "")))
    (k13434 : Known (TM_from_str (List.nth 172 block020 "")))
    (k14714 : Known (TM_from_str (List.nth 4 block013 "")))
    (k13520 : Known (TM_from_str (List.nth 258 block020 "")))
    (k13680 : Known (TM_from_str (List.nth 418 block020 ""))) : Covers (List.map TM_from_str block020).
Proof.
  exact (
    (one (pass EqvJoin03.TM3278.eqv (at_slot (slot RWLAccHaltv1.tm2852))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1188.eqv (pass_no EqvJoin03.TM3010.eqv (neg CTLv1.nonhalt15107)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2532)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1241.eqv (neg CTLv1.nonhalt24550))) :::
    (forever (pass_no EqvJoin01.TM1232.eqv (neg CTLv1.nonhalt18343))) :::
    (forever (neg RRBAv5.tm2195)) :::
    (forever (pass_no EqvJoin01.TM1034.eqv (neg CTLv1.nonhalt17577))) :::
    (forever (neg FractalType5v4.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3279.eqv (neg FractalType5v4.TM5.nonhalt))) :::
    (forever (neg NG_v1_Part03.nonhalt13412)) :::
    (one (pass Eqv_v2.TM1737.eqv (pos PR84.TM2.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM626.eqv (pos PR84.TM1.halt)) eq_refl) :::
    (one (pos PR84.TM1.halt) eq_refl) :::
    (one (pass Eqv_v3.TM276.eqv (pos PR84.TM1.halt)) eq_refl) :::
    (one (pos S2M_1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RBHHH.TM1.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm16)) eq_refl) :::
    (forever (neg RRBAv3.tm451)) :::
    (one (pass Eqv_v3.TM548.eqv (root k977)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3280.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3219.eqv) (neg SOBCv2.TM9.nonhalt)))) :::
    (forever (neg CPS_LRU_v4.nonhalt68297)) :::
    (one (pass Eqv_v2.TM2334.eqv (pass Eqv_v3.TM292.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt)))) eq_refl) :::
    (one (pass EqvJoin03.TM3281.eqv (at_slot (slot RWLAccHaltv3_Part02.tm550))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm347)) eq_refl) :::
    (forever (neg SOC_2_3_v2.TM5.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2161.eqv (pass_no EqvJoin04.TM4225.eqv (neg SOC_3_3_v1.tm46)))) :::
    (forever (neg RWL_mod_v4.nonhalt73901)) :::
    (forever (neg CTLv2_Part08.nonhalt493)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm26)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11685)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76642)) :::
    (one (pass EqvJoin03.TM3282.eqv (at_slot (slot RWLAccHaltv3_Part02.tm550))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3283.eqv (neg FARv3.nonhalt246))) :::
    (forever (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0)))) :::
    (forever (neg SOC_2_4_v4.TM226.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4322.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89)))) :::
    (forever (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))) :::
    (forever (pass_no EqvJoin02.TM1823.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89))))) :::
    (forever (pass_no Eqv_v2.TM2507.eqv (neg SOC_2_3_v2.TM227.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4783.eqv (neg RRBAv1_Part01.tm129))) :::
    (forever (neg SOC_2_4_v5.TM238.nonhalt)) :::
    (forever (neg SOC_2_4_v4.TM216.nonhalt)) :::
    (forever (neg SOC_2_4_v4.TM209.nonhalt)) :::
    (forever (neg SOC_2_4_v4.TM206.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1824.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4322.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0)))))) :::
    (forever (neg TCv1_Part01.tm12)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm91)) eq_refl) :::
    (one (pass EqvJoin04.TM4329.eqv (at_slot (slot UBRRBAHaltv2.tm91))) eq_refl) :::
    (one (pos BLv2.TM2.halt) eq_refl) :::
    (one (pass EqvJoin04.TM4330.eqv (at_slot (slot UBRRBAHaltv2.tm91))) eq_refl) :::
    (forever (neg SOC_2_4_v6.TM102.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1825.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (neg FractalInv.TM12.nonhalt)) :::
    (forever (neg SOC_3_3_v1.tm41)) :::
    (forever (neg SOC_3_3_v1.tm43)) :::
    (forever (neg CTLv2_Part02.nonhalt146)) :::
    (forever (neg RRBAv1_Part01.tm42)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4517.eqv) (neg LongAccv1_Part01_tm1.tm12))) :::
    (forever (pass_no EqvJoin04.TM5143.eqv (neg SOC_2_4_v3.TM83.nonhalt))) :::
    (forever (neg CTLv1.nonhalt20056)) :::
    (forever (neg NG_v1_Part01.nonhalt11096)) :::
    (forever (pass_no Eqv_v3.TM625.eqv (pass_no Eqv_v3.TM153.eqv (pass_no Eqv_v3.TM154.eqv (neg SOMDC_Class1.TM47.nonhalt))))) :::
    (forever (neg SOMDC_Class1.TM47.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM97.eqv (neg LongAccv1_Part02_tm30.tm31))) :::
    (forever (pass_no Eqv_v3.TM360.eqv (pass_no Eqv_v4.TM14.eqv (neg SOMDCv3.TM2.nonhalt)))) :::
    (forever (neg BLECv1.TM17.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM153.eqv (pass_no Eqv_v3.TM154.eqv (neg SOMDC_Class1.TM47.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1929.eqv) (pass_no EqvJoin03.TM3224.eqv (pass_no Eqv_v2.TM250.eqv (neg RRBAv1_Part01.tm68))))) :::
    (forever (pass_no Eqv_v2.TM598.eqv (neg RRBAv1_Part01.tm68))) :::
    (forever (neg PR_SOC.TM4.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM40.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM189.eqv (neg SOMDC_Class1.TM40.nonhalt))) :::
    (forever (neg RWL_mod_v3.nonhalt58260)) :::
    (forever (pass_no Eqv_v3.TM177.eqv (pass_no Eqv_Misc.TM27.eqv (pass_no Eqv_v3.TM104.eqv (neg SOC_Long49b.SOC20.nonhalt))))) :::
    (forever (neg NG_v1_Part01.nonhalt10125)) :::
    (forever (neg SOCSSv2.TM12.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5142.eqv (neg SOC_2_4_v3.TM93.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4987.eqv (neg SOCv1_6x2_solved.nonhalt65))) :::
    (forever (pass_no EqvJoin03.TM3292.eqv (pass_no EqvJoin04.TM4987.eqv (neg SOCv1_6x2_solved.nonhalt65)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm75)) eq_refl) :::
    (forever (pass_no Eqv_v4.TM14.eqv (neg SOMDCv3.TM2.nonhalt))) :::
    (one (pass Eqv_v3.TM359.eqv (root k13344)) eq_refl) :::
    k13344 :::
    (forever (pass_no Eqv_v3.TM154.eqv (neg SOMDC_Class1.TM47.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM152.eqv (pass_no Eqv_v3.TM153.eqv (pass_no Eqv_v3.TM154.eqv (neg SOMDC_Class1.TM47.nonhalt))))) :::
    (forever (pass_no EqvJoin04.TM4943.eqv (neg SOCv1_6x2_solved.nonhalt65))) :::
    (forever (pass_no Eqv_v2.TM2004.eqv (neg BECv8.nonhalt))) :::
    (forever (neg BECv1_6x2_solved.nonhalt3)) :::
    (forever (pass_no EqvJoin03.TM3293.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no EqvJoin03.TM3294.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (neg SOC_2_4_v5.TM173.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3295.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no EqvJoin03.TM3296.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no Eqv_v2.TM2644.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (pass_no Eqv_v2.TM2642.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (neg SOC_2_4_v3.TM40.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt11)) :::
    (forever (pass_no EqvJoin04.TM4331.eqv (neg SOCv1_6x2_solved.nonhalt11))) :::
    (forever (pass_no EqvJoin04.TM4332.eqv (neg SOCv1_6x2_solved.nonhalt11))) :::
    (forever (pass_no EqvJoin04.TM4333.eqv (neg SOCv1_6x2_solved.nonhalt11))) :::
    (forever (pass_no Eqv_v2.TM2663.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3284.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no Eqv_v2.TM2653.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (neg M_1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LAHHH.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM159.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM151.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3297.eqv (neg SOC_2_4_v3.TM151.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1103.eqv (pass_no EqvJoin04.TM5132.eqv (neg SOC_2_4_v3.TM117.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4979.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))) :::
    (forever (pass_no EqvJoin04.TM4334.eqv (pass_no EqvJoin04.TM4979.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))))) :::
    (forever (pass_no Eqv_v2.TM649.eqv (neg SOC_2_3_v1.TM195.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM686.eqv (pass_no Eqv_v3.TM81.eqv (neg SOMDC_Class1.TM10.nonhalt)))) :::
    (forever (neg SOMDC_Class1.TM10.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4335.eqv (pass_no EqvJoin04.TM4943.eqv (neg SOCv1_6x2_solved.nonhalt65)))) :::
    (forever (pass_no EqvJoin02.TM1826.eqv (pass_no EqvJoin04.TM4943.eqv (neg SOCv1_6x2_solved.nonhalt65)))) :::
    (forever (pass_no Eqv_v2.TM300.eqv (pass_no Eqv_v3.TM176.eqv (neg Sk1Class2_v3.TM6.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1835.eqv (pass_no Eqv_v3.TM175.eqv (pass_no Eqv_v3.TM176.eqv (neg Sk1Class2_v3.TM6.nonhalt))))) :::
    (forever (neg Sk1Class2_v3.TM6.nonhalt)) :::
    (one (pos Lift43.TM1.halt) eq_refl) :::
    (forever (neg SOMDC_Class1.TM7.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2148.eqv (pass_no Eqv_v3.TM260.eqv (neg SOMDC_Class1.TM0.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM989.eqv (neg SOMDC_Class1.TM0.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2518.eqv (neg SOMDC_Class1.TM10.nonhalt))) :::
    (forever (neg PR_SOMDC_Class1.TM11.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM3.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2058.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM82.eqv) (pass_no Eqv_v3.TM567.eqv (pass_no Eqv_v2.TM793.eqv (neg SOMDC_Class1.TM0.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM188.eqv (pass_no Eqv_v3.TM80.eqv (pass_no Eqv_v3.TM81.eqv (neg SOMDC_Class1.TM10.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM653.eqv (neg LongLoopv2.TM7.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM422.eqv (pass_no Eqv_v3.TM567.eqv (pass_no Eqv_v2.TM793.eqv (neg SOMDC_Class1.TM0.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM81.eqv (neg SOMDC_Class1.TM10.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4336.eqv (pass_no EqvJoin04.TM4943.eqv (neg SOCv1_6x2_solved.nonhalt65)))) :::
    (forever (pass_no EqvJoin04.TM4337.eqv (pass_no EqvJoin04.TM4943.eqv (neg SOCv1_6x2_solved.nonhalt65)))) :::
    (forever (neg RRBAv3.tm454)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm131)) eq_refl) :::
    (forever (neg PR_SOMDC_Class1.TM10.nonhalt)) :::
    (one (pass EqvJoin04.TM4338.eqv (at_slot (slot RWLAccHaltv3_Part01.tm131))) eq_refl) :::
    (forever (neg SOMDCv3.TM2.nonhalt)) :::
    (forever (neg SOC5255Group.TM53.nonhalt)) :::
    (one (pass EqvJoin04.TM4339.eqv (at_slot (slot RWLAccHaltv3_Part01.tm131))) eq_refl) :::
    (forever (neg BLECv1.TM19.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4340.eqv (neg BLECv1.TM19.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1146.eqv (neg NG_v1_Part03.nonhalt13550))) :::
    (forever (neg RWL_mod_v4.nonhalt61508)) :::
    (forever (pass_no EqvJoin03.TM3298.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no EqvJoin03.TM3299.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no EqvJoin02.TM1827.eqv (pass_no EqvJoin03.TM3294.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))))) :::
    (forever (neg SOC_2_4_v3.TM193.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM190.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt64405)) :::
    (forever (neg CTLv1.nonhalt21723)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm155)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12618)) :::
    (one (pass Eqv_v3.TM150.eqv (pass Eqv_v3.TM151.eqv (pos SOTCv1.TM6.halt))) eq_refl) :::
    (one (pos SOTCv1.TM6.halt) eq_refl) :::
    (forever (neg M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.TM1.nonhalt)) :::
    (one (pass Eqv_v3.TM151.eqv (pos SOTCv1.TM6.halt)) eq_refl) :::
    (forever (neg Indv3_Part04.nonhalt1321)) :::
    (forever (neg CTLv1.nonhalt22291)) :::
    (forever (neg CTLv1.nonhalt5098)) :::
    (forever (neg SOC_2_4_v3.TM12.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM799.eqv (neg NG_v1_Part01.nonhalt22))) :::
    (forever (neg SOC_2_4_v3.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3300.eqv (neg SOC_2_4_v3.TM1.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5075.eqv) (neg SOCv2_6x2_solved.nonhalt112))) :::
    (forever (pass_no EqvJoin04.TM5035.eqv (pass_no EqvJoin04.TM5142.eqv (neg SOC_2_4_v3.TM93.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4983.eqv) (neg SOCv1_6x2_solved.nonhalt65))) :::
    (forever (pass_no EqvJoin03.TM3301.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4983.eqv) (neg SOCv1_6x2_solved.nonhalt65)))) :::
    (one (pass EqvJoin04.TM4784.eqv (at_slot (slot RWLAccHaltv3_Part01.tm75))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1342.eqv (neg Indv3_Part04.nonhalt1321))) :::
    (forever (neg CTLv1.nonhalt21228)) :::
    (forever (neg PR_SOMDC_Class1.TM9.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm27)) eq_refl) :::
    k13434 :::
    (forever (pass_no Eqv_v2.TM1687.eqv (neg FARv4.nonhalt43))) :::
    (forever (neg CTLv1.nonhalt9747)) :::
    (forever (neg SOC_2_4_v3.TM157.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM149.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4341.eqv (neg SOC_2_4_v3.TM149.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM386.eqv) (pass_no EqvJoin04.TM5139.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))))))) :::
    (forever (pass_no EqvJoin04.TM4988.eqv (neg SOCv1_6x2_solved.nonhalt234))) :::
    (forever (pass_no EqvJoin03.TM3302.eqv (pass_no EqvJoin04.TM4988.eqv (neg SOCv1_6x2_solved.nonhalt234)))) :::
    (one (pass Eqv_v2.TM2695.eqv (root k14714)) eq_refl) :::
    (forever (neg RRBAv1_Part01.tm125)) :::
    (forever (neg TCv1_Part01.tm315)) :::
    (forever (neg NG_v1_Part02.nonhalt12871)) :::
    (forever (neg BCv2.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM2457.eqv (pass_no Eqv_v3.TM488.eqv (pass_no Eqv_v3.TM489.eqv (pass_no Eqv_v3.TM490.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM1565.eqv (neg RRBAv4.tm20))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2356.eqv) (pass_no EqvJoin04.TM4568.eqv (neg RRBAv4.tm20)))) :::
    (forever (neg RRBAv4.tm1398)) :::
    (forever (pass_no EqvJoin04.TM5072.eqv (neg SOC_2_3_v1.TM75.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3303.eqv (neg SOC_3_3_v1.tm41))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4323.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))))) :::
    (forever (neg BECv3.ShiftDigit.nonhalt7)) :::
    (forever (neg BECv4.TM1.nonhalt)) :::
    (forever (neg BECv1_6x2_solved.nonhalt71)) :::
    (forever (neg BECv10.TM39.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11991)) :::
    (forever (pass_no EqvJoin03.TM3304.eqv (neg NG_v1_Part01.nonhalt11991))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm2)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm479)) eq_refl) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt1)) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt4)) :::
    (forever (neg Indv5_Part01.nonhalt34)) :::
    (forever (pass_no EqvJoin03.TM3305.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89))))) :::
    (forever (pass_no EqvJoin03.TM3306.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89))))) :::
    (forever (pass_no Eqv_v3.TM572.eqv (neg SBCv5.TM18.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2178.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2512.eqv) (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM2571.eqv (pass_no Eqv_v3.TM294.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4324.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))))) :::
    (forever (pass_no EqvJoin03.TM3307.eqv (neg SOC_2_4_v4.TM216.nonhalt))) :::
    (forever (neg SOC_2_4_v4.TM219.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4325.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4326.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))))) :::
    (forever (pass_no Eqv_v2.TM837.eqv (neg FractalType1v2.nonhalt15))) :::
    (forever (neg TCv2_Part01.tm6)) :::
    (forever (neg SOC_2_3_v4.TM17.nonhalt)) :::
    (forever (neg LongAccv1_Short.tm22)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2130.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2532.eqv) (neg SOC_3_3_v2.TM91.nonhalt)))) :::
    (one (pass EqvJoin04.TM4342.eqv (at_slot (slot UBRRBAHaltv2.tm91))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3308.eqv) (neg CPS_LRU_v4.nonhalt66545))) :::
    (forever (neg CPS_LRU_v4.nonhalt66545)) :::
    (one (at_slot (slot RWLAccHaltv6.tm100)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68312)) :::
    (forever (neg Indv3_Part01.nonhalt264)) :::
    (forever (pass_no EqvJoin03.TM3309.eqv (neg CPS_LRU_v4.nonhalt68312))) :::
    (forever (pass_no Eqv_v2.TM2060.eqv (neg SOC_3_3_v2.TM91.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1752.eqv (neg CounterClass1.CounterClass1.TM15.nonhalt))) :::
    (forever (neg SOC_3_3_v1.tm42)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4345.eqv) (pass_no Eqv_v2.TM57.eqv (neg SOC_3_3_v1.tm2)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1091)) eq_refl) :::
    (forever (neg SOC_2_4_v5.TM175.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4984.eqv (neg SOCv1_6x2_solved.nonhalt234))) :::
    (forever (pass_no EqvJoin02.TM1828.eqv (neg SOC_2_4_v5.TM175.nonhalt))) :::
    (forever (neg TCv2_Part01.tm1)) :::
    (forever (pass_no EqvJoin02.TM1829.eqv (pass_no EqvJoin04.TM4984.eqv (neg SOCv1_6x2_solved.nonhalt234)))) :::
    (forever (pass_no EqvJoin04.TM5136.eqv (neg SOC_2_4_v3.TM40.nonhalt))) :::
    (forever (neg FARv2.nonhalt10)) :::
    (forever (pass_no Eqv_v2.TM1089.eqv (neg SOC_2_4_v5.TM60.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4992.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4991.eqv) (neg SOCv1_6x2_solved.nonhalt11)))) :::
    (forever (pass_no EqvJoin04.TM4343.eqv (pass_no EqvJoin04.TM4992.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4991.eqv) (neg SOCv1_6x2_solved.nonhalt11))))) :::
    (forever (neg SOC_2_4_v5.TM48.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4344.eqv (pass_no EqvJoin04.TM4984.eqv (neg SOCv1_6x2_solved.nonhalt234)))) :::
    (forever (neg SOC_2_4_v3.TM49.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM57.eqv (neg SOC_3_3_v1.tm2))) :::
    (forever (pass_no EqvJoin04.TM4926.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4345.eqv) (pass_no Eqv_v2.TM57.eqv (neg SOC_3_3_v1.tm2))))) :::
    (forever (pass_no EqvJoin04.TM4346.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4345.eqv) (pass_no Eqv_v2.TM57.eqv (neg SOC_3_3_v1.tm2))))) :::
    (forever (pass_no Eqv_v2.TM1592.eqv (neg SOC_4_4.TM2.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm482)) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt356)) :::
    (forever (neg FractalType0.TM31.nonhalt)) :::
    (one (pos SOC_2_3_v5.TM82.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1343.eqv (neg FractalType1v3.TM9.nonhalt))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt121)) :::
    (forever (pass_no Eqv_v2.TM2652.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (neg SOC_2_4_v6.TM246.nonhalt)) :::
    (forever (neg SOCMisc.TM3.nonhalt)) :::
    k13520 :::
    (forever (neg SOC_2_5_v1_Last.TM11.nonhalt)) :::
    (forever (neg SOC_2_5_v1_Last.TM12.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4974.eqv (neg SOC_2_5_v1_First.TM23.nonhalt))) :::
    (forever (neg SOC_2_5_v1_First.TM8.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2482.eqv (neg SOC_2_5_v1_First.TM69.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4347.eqv (pass_no Eqv_v2.TM2482.eqv (neg SOC_2_5_v1_First.TM69.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM767.eqv (pass_no EqvJoin03.TM3200.eqv (neg SOC_2_5_v1_First.TM69.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4348.eqv (pass_no Eqv_v2.TM2482.eqv (neg SOC_2_5_v1_First.TM69.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3310.eqv (pass_no EqvJoin04.TM4974.eqv (neg SOC_2_5_v1_First.TM23.nonhalt)))) :::
    (forever (neg SOC_2_5_v1_Last.TM10.nonhalt)) :::
    (forever (neg SOC_2_5_v1_Last.TM18.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3311.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (neg SOC_3_6_v1.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3312.eqv (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm49)) eq_refl) :::
    (forever (neg SOC_2_4_v3.TM26.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM19.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3317.eqv) (neg SOC_2_4_v6.TM165.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3313.eqv (neg SOC_2_4_v3.TM26.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3314.eqv (neg SOC_2_4_v3.TM26.nonhalt))) :::
    (forever (neg SOC_2_4_v3.TM131.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM130.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3315.eqv (neg SOC_2_4_v3.TM130.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3316.eqv (neg SOC_2_4_v3.TM26.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2675.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (pass_no Eqv_v3.TM455.eqv (neg SOCMisc.TM3.nonhalt))) :::
    (forever (neg SOCMisc.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1762.eqv (neg SOCMisc.TM3.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3285.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no Eqv_v2.TM1227.eqv (pass_no Eqv_v3.TM571.eqv (pass_no Eqv_v2.TM1647.eqv (pass_no Eqv_v3.TM455.eqv (neg SOCMisc.TM3.nonhalt)))))) :::
    (forever (neg SOC_2_4_v6.TM165.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM136.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3318.eqv (neg SOC_2_4_v3.TM26.nonhalt))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm79)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3319.eqv (neg SOC_2_4_v3.TM19.nonhalt))) :::
    (forever (neg SOC_2_4_v3.TM140.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3320.eqv (neg SOC_2_4_v3.TM140.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3287.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3288.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3289.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4782.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm7)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM737.eqv (neg SOC_3_4_v1.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2645.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (pass_no Eqv_v2.TM1373.eqv (neg SOC_2_4_v6.TM246.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3290.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3291.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt151)) :::
    (forever (pass_no EqvJoin03.TM3321.eqv (neg SOC_2_4_v6.TM246.nonhalt))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt37)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt205)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm19)) eq_refl) :::
    (one (pass EqvJoin03.TM3322.eqv (at_slot (slot UBRRBAHaltv2.tm19))) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt25)) :::
    (forever (neg RWL_mod_v2.nonhalt32595)) :::
    (forever (neg CTLv1.nonhalt18455)) :::
    (forever (neg NG_v1_Part01.nonhalt11746)) :::
    (forever (neg FractalType1v3.TM10.nonhalt)) :::
    (forever (neg CTLv1.nonhalt11931)) :::
    (forever (pass_no Eqv_v2.TM895.eqv (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM224.eqv) (pass_no Eqv.TM107.eqv (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1540.eqv (neg Loop4Mono_v3.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1377.eqv (neg Indv3_Part02.nonhalt555))) :::
    (forever (neg SOC_2_3_v1.TM216.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1634.eqv (pass_no EqvJoin02.TM1842.eqv (pass_no Eqv_v2.TM1880.eqv (neg SOC_2_3_v1.TM216.nonhalt))))) :::
    (forever (neg SOC_2_3_v1.TM195.nonhalt)) :::
    (forever (neg FractalBEC.nonhalt9)) :::
    (forever (pass_no Eqv_v3.TM155.eqv (neg BECv10.TM23.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3323.eqv (neg FractalBEC.nonhalt9))) :::
    (forever (neg BECv10.TM23.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3324.eqv (neg FractalBEC.nonhalt3))) :::
    (forever (pass_no EqvJoin03.TM3325.eqv (neg FractalBEC.nonhalt3))) :::
    (forever (neg SOC_3_3_v1.tm48)) :::
    (one (at_slot (slot RWLAccHaltv1.tm478)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt8405)) :::
    (forever (neg NG_v1_Part01.nonhalt10601)) :::
    (forever (neg CPS_LRU_v4.nonhalt68962)) :::
    (forever (neg FractalInv.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5153.eqv (pass_no EqvJoin04.TM4549.eqv (neg CTLv1.nonhalt6383)))) :::
    (forever (pass_no EqvJoin03.TM3327.eqv (pass_no EqvJoin04.TM5153.eqv (pass_no EqvJoin04.TM4549.eqv (neg CTLv1.nonhalt6383))))) :::
    (forever (pass_no Eqv_v2.TM1317.eqv (pass_no Eqv_v3.TM81.eqv (neg SOMDC_Class1.TM10.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1549.eqv (neg SOMDC_Class1.TM3.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM226.eqv (pass_no Eqv_v3.TM260.eqv (neg SOMDC_Class1.TM0.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM793.eqv (neg SOMDC_Class1.TM0.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1438.eqv (neg SOMDC_Class1.TM10.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1574.eqv (neg PR_SOMDC_Class1.TM11.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM711.eqv (neg SOMDC_Class1.TM7.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM567.eqv (pass_no Eqv_v2.TM793.eqv (neg SOMDC_Class1.TM0.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM80.eqv (pass_no Eqv_v3.TM81.eqv (neg SOMDC_Class1.TM10.nonhalt)))) :::
    (forever (neg LongLoopv2.TM7.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM82.eqv) (pass_no Eqv_v3.TM567.eqv (pass_no Eqv_v2.TM793.eqv (neg SOMDC_Class1.TM0.nonhalt))))) :::
    (forever (neg BECv10.TM26.nonhalt)) :::
    (forever (neg FractalBEC.nonhalt1)) :::
    (forever (neg BECv10.TM28.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1164.eqv (pass_no EqvJoin01.TM1030.eqv (neg NG_v1_Part01.nonhalt12341)))) :::
    (forever (neg CTLv2_Part01.nonhalt13)) :::
    (forever (pass_no EqvJoin03.TM3328.eqv (neg CTLv2_Part01.nonhalt13))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1487)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM955.eqv (neg BECv10.TM10.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt13043)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt95)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt167)) :::
    (forever (pass_no EqvJoin04.TM4349.eqv (neg SOCv1_6x2_solved.nonhalt167))) :::
    (forever (pass_no Eqv_v2.TM877.eqv (pass_no EqvJoin04.TM4335.eqv (pass_no EqvJoin04.TM4943.eqv (neg SOCv1_6x2_solved.nonhalt65))))) :::
    (forever (neg SOC_2_5_v2.TM26.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM648.eqv (pass_no EqvJoin02.TM1826.eqv (pass_no EqvJoin04.TM4943.eqv (neg SOCv1_6x2_solved.nonhalt65))))) :::
    (forever (neg SOC_2_5_v1_First.TM25.nonhalt)) :::
    (one (pos Lift43.TM15.halt) eq_refl) :::
    (one (pass EqvJoin01.TM1217.eqv (pass EqvJoin01.TM1306.eqv (at_slot (slot RWLAccHaltv3_Part01.tm335)))) eq_refl) :::
    (one (pass Eqv_v2.TM2569.eqv (root (one (pos Lift43.TM1.halt) eq_refl))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1834.eqv (neg SBCv1_6x2_solved.nonhalt209))) :::
    (forever (pass_no Eqv_v3.TM176.eqv (neg Sk1Class2_v3.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1213.eqv (neg Sk1Class2_v3.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM175.eqv (pass_no Eqv_v3.TM176.eqv (neg Sk1Class2_v3.TM6.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm699)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12824)) :::
    (forever (pass_no Eqv_v2.TM821.eqv (neg FractalType1v2.nonhalt14))) :::
    (forever (pass_no Eqv_v2.TM1797.eqv (pass_no Eqv_v3.TM586.eqv (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1201.eqv) (pass_no Eqv_v3.TM630.eqv (pass_no Eqv_v2.TM2499.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM181.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))) :::
    (forever (pass_no Eqv.TM78.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM488.eqv (pass_no Eqv_v3.TM489.eqv (pass_no Eqv_v3.TM490.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt)))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM617.eqv) (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM491.eqv (neg CounterClass1.CounterClass1.TM8.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2512.eqv) (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))))) :::
    (forever (neg CounterClass1.CounterClass1.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2074.eqv (neg CounterClass1.CounterClass1.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM607.eqv (neg CounterClass1.CounterClass1.TM3.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM492.eqv (neg CounterClass1.CounterClass1.TM10.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM613.eqv (pass_no Eqv_v3.TM629.eqv (pass_no Eqv_v2.TM2166.eqv (neg CounterClass1.CounterClass1.TM12.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM616.eqv (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2537.eqv (pass_no Eqv_v3.TM397.eqv (pass_no Eqv_v3.TM398.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM556.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM489.eqv (pass_no Eqv_v3.TM490.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM1401.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1676.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1736.eqv (pass_no Eqv_v3.TM398.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM866.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM708.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt)))))) :::
    (forever (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt))) :::
    (forever (neg CounterClass1.CounterClass1.TM8.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1169.eqv (pass_no Eqv_v3.TM294.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM350.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))))) :::
    (forever (pass_no Eqv_v2.TM1976.eqv (neg CounterClass1.CounterClass1.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM490.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt)))))) :::
    (forever (neg CounterClass1.CounterClass1.TM10.nonhalt)) :::
    (forever (neg CounterClass1.CounterClass1.TM12.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM615.eqv (pass_no Eqv_v3.TM616.eqv (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM484.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM199.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM583.eqv) (pass_no Eqv_v2.TM503.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt)))) :::
    (forever (neg CTLv1.nonhalt21605)) :::
    (forever (pass_no EqvJoin04.TM4350.eqv (neg CTLv1.nonhalt21605))) :::
    (forever (neg CTLv1.nonhalt11334)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76513)) :::
    (forever (pass_no EqvJoin03.TM3329.eqv (neg CTLv1.nonhalt11334))) :::
    (one (at_slot (slot RWLAccHaltv8_Part02_tm28.tm28)) eq_refl) :::
    k13680 :::
    (forever (pass_no EqvJoin01.TM1172.eqv (pass_no EqvJoin01.TM590.eqv (neg CTLv1.nonhalt21462)))) :::
    (forever (neg CPS_LRU_v3.nonhalt47366)) :::
    (forever (neg NG_v1_Part01.nonhalt11769)) :::
    (forever (neg NG_v1_Part03.nonhalt13468)) :::
    (forever (pass_no EqvJoin03.TM3330.eqv (neg NG_v1_Part03.nonhalt13468))) :::
    (forever (neg CTLv1.nonhalt24682)) ::: nilC).
Qed.

Lemma part019
    (k13702 : Known (TM_from_str (List.nth 15 block019 "")))
    (k13728 : Known (TM_from_str (List.nth 41 block019 "")))
    (k13736 : Known (TM_from_str (List.nth 49 block019 "")))
    (k13746 : Known (TM_from_str (List.nth 59 block019 "")))
    (k14055 : Known (TM_from_str (List.nth 163 block018 "")))
    (k13823 : Known (TM_from_str (List.nth 136 block019 "")))
    (k13835 : Known (TM_from_str (List.nth 148 block019 "")))
    (k13855 : Known (TM_from_str (List.nth 168 block019 ""))) : Covers (List.map TM_from_str block019).
Proof.
  exact (
    (forever (neg FractalMisc.TM9.nonhalt)) :::
    (forever (neg BlockWords.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2434.eqv) (pass_no EqvJoin02.TM1768.eqv (neg SOC_2_2.TM1.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2028)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2309)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM346.eqv) (neg CPS_LRU_v4.nonhalt68808))) :::
    (one (at_slot (slot RWLAccHaltv6.tm41)) eq_refl) :::
    (forever (neg CTLv1.nonhalt37146)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm67)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm433)) eq_refl) :::
    (one (pass EqvJoin03.TM3331.eqv (at_slot (slot RWLAccHaltv1.tm433))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm39)) eq_refl) :::
    (forever (neg CTLv2_Part02.nonhalt42)) :::
    (forever (neg NG_v1_Part01.nonhalt11890)) :::
    (forever (neg CTLv2_Part07_nonhalt401.nonhalt401)) :::
    k13702 :::
    (forever (neg CTLv1.nonhalt12116)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm701)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76901)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt34)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm159)) eq_refl) :::
    (one (pass Eqv_v2.TM1589.eqv (at_slot (slot RWLAccHaltv3_Part03.tm701))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1179.eqv (pass_no EqvJoin04.TM4752.eqv (neg NG_v1_Part01.nonhalt10085)))) :::
    (forever (pass_no EqvJoin01.TM1180.eqv (neg NG_v1_Part01.nonhalt10085))) :::
    (one (pass EqvJoin03.TM3332.eqv (at_slot (slot RWLAccHaltv1.tm433))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12197)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77171)) :::
    (forever (neg CTLv2_Part03.nonhalt189)) :::
    (forever (pass_no EqvJoin03.TM3333.eqv (neg CTLv2_Part03.nonhalt189))) :::
    (forever (pass_no EqvJoin01.TM1256.eqv (neg NG_v1_Part01.nonhalt11040))) :::
    (forever (pass_no EqvJoin04.TM4352.eqv (neg CPS_LRU_v4.nonhalt65304))) :::
    (forever (pass_no EqvJoin01.TM1169.eqv (neg CTLv2_Part03.nonhalt203))) :::
    (forever (neg SOMDCv1.TM5.nonhalt)) :::
    (forever (neg SOMDCv1.TM9.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76972)) :::
    (forever (neg SOC_2_5_v2.TM91.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM588.eqv) (pass_no EqvJoin02.TM1425.eqv (neg SOBCv3.TM16.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM740.eqv (neg SOBCv3.TM16.nonhalt))) :::
    (one (pass EqvJoin03.TM3334.eqv (at_slot (slot RWLAccHaltv2_First.tm71))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM880.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM262.eqv) (pass_no Eqv_v3.TM590.eqv (pass_no Eqv_v2.TM967.eqv (neg LongLoopv3_TM16_TM16.TM16.nonhalt)))))) :::
    (forever (neg NG_v1_Part02.nonhalt12659)) :::
    k13728 :::
    (forever (neg TCv1_Part01.tm322)) :::
    (forever (pass_no EqvJoin03.TM3335.eqv (neg TCv1_Part01.tm322))) :::
    (forever (neg Loop4v1.TM55.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3336.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1728.eqv) (pass_no EqvJoin04.TM4940.eqv (pass_no Eqv_v2.TM787.eqv (neg Loop4v1.TM55.nonhalt)))))) :::
    (forever (neg Loop4v4.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1728.eqv) (pass_no EqvJoin04.TM4940.eqv (pass_no Eqv_v2.TM787.eqv (neg Loop4v1.TM55.nonhalt))))) :::
    (forever (neg Loop4Mono.TM48.nonhalt)) :::
    k13736 :::
    (one (at_slot (slot RWLAccHaltv9_Part01_tm16_tm17.tm17)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3337.eqv (neg TCv1_Part01.tm322))) :::
    (forever (pass_no EqvJoin01.TM345.eqv (pass_no EqvJoin03.TM3335.eqv (neg TCv1_Part01.tm322)))) :::
    (one (pass EqvJoin03.TM3338.eqv (at_slot (slot RWLAccHaltv9_Part01_tm16_tm17.tm17))) eq_refl) :::
    (forever (neg CTLv1.nonhalt39949)) :::
    (one (pass EqvJoin03.TM3339.eqv (at_slot (slot RWLAccHaltv9_Part01_tm16_tm17.tm17))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13002)) :::
    (forever (neg LongLoopv2.TM24.nonhalt)) :::
    (one (pass Eqv_v3.TM634.eqv (root k13746)) eq_refl) :::
    k13746 :::
    (forever (neg CTLv1.nonhalt39704)) :::
    (forever (neg CTLv1.nonhalt39455)) :::
    (forever (neg SBCv3.TM129.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt86)) :::
    (forever (pass_no EqvJoin03.TM3340.eqv (neg SBCv3.TM129.nonhalt))) :::
    (forever (neg Indv6.tm383)) :::
    (forever (pass_no Eqv_v2.TM1866.eqv (neg SOC_2_2.TM1.nonhalt))) :::
    (one (pass EqvJoin01.TM1086.eqv (pass EqvJoin04.TM5189.eqv (at_slot (slot RWLAccHaltv1.tm855)))) eq_refl) :::
    (forever (neg IndBECv1.Bell.nonhalt3)) :::
    (forever (neg CPS_LRU_v4.nonhalt68808)) :::
    (forever (neg CTLv1.nonhalt34184)) :::
    (forever (neg CTLv1.nonhalt40057)) :::
    (forever (neg CTLv1.nonhalt40021)) :::
    (one (at_slot (slot RWLAccHaltv1.tm920)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm25)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt72624)) :::
    (one (pass Eqv_v2.TM2046.eqv (root k14055)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt69054)) :::
    (one (pos M_1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RAHHH.halt) eq_refl) :::
    (forever (neg RRBAv3.tm482)) :::
    (forever (pass_no EqvJoin03.TM3341.eqv (neg RRBAv3.tm482))) :::
    (forever (pass_no EqvJoin03.TM3342.eqv (neg RRBAv3.tm482))) :::
    (one (pos M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LCHHH.halt) eq_refl) :::
    (one (pass Eqv_v3.TM173.eqv (pass Eqv_v3.TM174.eqv (pos M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LCHHH.halt))) eq_refl) :::
    (one (pos S2M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LDHHH.TM1.halt) eq_refl) :::
    (one (pass Eqv_v3.TM174.eqv (pos M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LCHHH.halt)) eq_refl) :::
    (forever (neg SOMDCv6.TM6.nonhalt)) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm8)) eq_refl) :::
    (forever (neg Loop4Mono_v2.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3343.eqv (neg CTLv1.nonhalt23778))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm212)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt22)) :::
    (forever (pass_no EqvJoin04.TM4353.eqv (neg NG_v1_Part01.nonhalt12080))) :::
    (forever (pass_no EqvJoin03.TM3344.eqv (neg IndBECv1.Eat2Digit.nonhalt11))) :::
    (forever (pass_no Eqv_v2.TM297.eqv (pass_no Eqv_v3.TM564.eqv (pass_no Eqv_v2.TM2290.eqv (neg FARv1_Part01.nonhalt68))))) :::
    (forever (pass_no EqvJoin04.TM4354.eqv (neg NG_v1_Part01.nonhalt466))) :::
    (forever (pass_no EqvJoin03.TM3345.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5064.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85))))))) :::
    (one (pass EqvJoin04.TM4355.eqv (at_slot (slot RWLAccHaltv3_Part02.tm362))) eq_refl) :::
    (forever (neg IndBECv1.BL.nonhalt2)) :::
    (forever (neg NG_v1_Part01.nonhalt12190)) :::
    (one (pass EqvJoin03.TM3346.eqv (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))) eq_refl) :::
    (one (pass EqvJoin03.TM3347.eqv (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))) eq_refl) :::
    (one (pass EqvJoin04.TM4785.eqv (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))) eq_refl) :::
    (one (pass EqvJoin03.TM3348.eqv (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))) eq_refl) :::
    (one (pass EqvJoin03.TM3349.eqv (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))) eq_refl) :::
    (one (pass EqvJoin04.TM4786.eqv (pass EqvJoin01.TM1032.eqv (pass EqvJoin04.TM5150.eqv (pass (@iff_sym _ _ EqvJoin01.TM982.eqv) (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966))))))) eq_refl) :::
    (one (pass EqvJoin03.TM3350.eqv (pos CubicCupHalt_halt1.halt8)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1593.eqv (neg BC.TM12.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM488.eqv (neg BC.TM11.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4356.eqv (neg IndBECv1.Eat2Digit.nonhalt10))) :::
    (forever (pass_no EqvJoin03.TM3351.eqv (neg NG_v1_Part01.nonhalt12293))) :::
    (forever (neg CounterClass4.TM2.nonhalt)) :::
    (one (pass EqvJoin04.TM4787.eqv (pass (@iff_sym _ _ EqvJoin03.TM3166.eqv) (pass Eqv_v2.TM160.eqv (pos CubicCupHalt_halt1.halt3)))) eq_refl) :::
    (one (pass EqvJoin03.TM3352.eqv (pass EqvJoin04.TM4787.eqv (pass (@iff_sym _ _ EqvJoin03.TM3166.eqv) (pass Eqv_v2.TM160.eqv (pos CubicCupHalt_halt1.halt3))))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1830.eqv (pass_no EqvJoin03.TM3345.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5064.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5063.eqv) (neg SOC_2_5_v1_First.TM82.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5060.eqv) (neg SOCv2_6x2_solved.nonhalt12))) :::
    (forever (neg SOCv2_6x2_solved.nonhalt29)) :::
    (forever (pass_no EqvJoin01.TM1049.eqv (neg NG_v1_Part01.nonhalt11504))) :::
    (forever (pass_no EqvJoin04.TM4357.eqv (neg BECv1_6x2_solved.nonhalt63))) :::
    (one (at_slot (slot IndHaltv1.tm5750)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3353.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5019.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))))))) :::
    (forever (neg SOCSSv2.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4358.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4775.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5019.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))))))) :::
    (forever (neg SOCSSv2.TM15.nonhalt)) :::
    (forever (neg SOC_2_5_v1_First.TM32.nonhalt)) :::
    (forever (neg SOCSSv2.TM5.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM70.nonhalt)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt51)) :::
    (forever (pass_no EqvJoin04.TM4359.eqv (neg SOC_2_4_v3.TM70.nonhalt))) :::
    (forever (neg SOCSSv2.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3354.eqv (neg BECv1_6x2_solved.nonhalt35))) :::
    (forever (pass_no Eqv_v2.TM249.eqv (neg SOMDC_Class1.TM3.nonhalt))) :::
    (forever (neg CTLv1.nonhalt12175)) :::
    (forever (neg IndBGAS_Part02.nonhalt14)) :::
    (forever (neg Sk1Class2_v2.TM10.nonhalt)) :::
    k13823 :::
    (forever (pass_no Eqv_v3.TM350.eqv (pass_no Eqv_v3.TM351.eqv (neg SOMDC_Class1.TM34.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM351.eqv (neg SOMDC_Class1.TM34.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1261.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3392.eqv) (pass_no EqvJoin01.TM1269.eqv (neg RWL_mod_v5_Part03.nonhalt76896))))) :::
    (forever (neg PR_SOMDC_Class1.TM8.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt74532)) :::
    (forever (neg NG_v1_Part03.nonhalt13620)) :::
    (forever (neg SOC_2_4_v3.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1316.eqv (neg NG_v1_Part02.nonhalt13028))) :::
    (forever (pass_no Eqv_v2.TM397.eqv (neg SOMDC_Class1.TM7.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt66279)) :::
    (forever (pass_no EqvJoin03.TM3355.eqv (pass_no Eqv_v2.TM2507.eqv (neg SOC_2_3_v2.TM227.nonhalt)))) :::
    k13835 :::
    (forever (neg CTLv1.nonhalt19833)) :::
    (forever (pass_no EqvJoin01.TM1097.eqv (neg CTLv2_Part01.nonhalt13))) :::
    (forever (neg NG_v1_Part02.nonhalt13286)) :::
    (forever (pass_no EqvJoin01.TM983.eqv (pass_no EqvJoin03.TM4081.eqv (pass_no EqvJoin04.TM4872.eqv (neg TCv1_Part01.tm61))))) :::
    (forever (pass_no EqvJoin01.TM1035.eqv (pass_no EqvJoin04.TM4872.eqv (neg TCv1_Part01.tm61)))) :::
    (forever (neg SOMDC_Class1.TM1.nonhalt)) :::
    (forever (neg Others_v2.TM23.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM261.eqv (neg SOMDC_Class1.TM1.nonhalt))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt183)) :::
    (forever (pass_no EqvJoin04.TM4360.eqv (neg CTLv2_Part08.nonhalt454))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm154)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm256)) eq_refl) :::
    (one (pass EqvJoin04.TM5036.eqv (at_slot (slot RWLAccHaltv5.tm256))) eq_refl) :::
    (one (pass EqvJoin04.TM5037.eqv (at_slot (slot RWLAccHaltv5.tm256))) eq_refl) :::
    (forever (neg TCv2_Part04.tm29)) :::
    (forever (neg NG_v1_Part01.nonhalt12398)) :::
    (forever (neg CPS_LRU_v4.nonhalt64451)) :::
    (forever (pass_no EqvJoin02.TM1940.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1936.eqv) (neg RWL_mod_v5_Part04.nonhalt77273)))) :::
    (forever (pass_no EqvJoin04.TM4508.eqv (neg RWL_mod_v4.nonhalt75311))) :::
    k13855 :::
    (forever (neg CTLv2_Tail.nonhalt666)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_Misc.TM38.eqv) (pass_no Eqv_Misc.TM39.eqv (neg RGRv3.TM1.nonhalt)))) :::
    (forever (neg BC.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM984.eqv (pass_no EqvJoin03.TM4078.eqv (pass_no EqvJoin04.TM4872.eqv (neg TCv1_Part01.tm61))))) :::
    (forever (pass_no Eqv_v2.TM361.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM233.eqv) (pass_no Eqv_v3.TM585.eqv (pass_no Eqv_v2.TM927.eqv (pass_no Eqv_v3.TM261.eqv (neg SOMDC_Class1.TM1.nonhalt))))))) :::
    (one (pass Eqv_v3.TM464.eqv (pass Eqv_Misc.TM7.eqv (root k13855))) eq_refl) :::
    (forever (neg SOCSS.TM15.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM34.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1117.eqv (pass_no EqvJoin03.TM3328.eqv (neg CTLv2_Part01.nonhalt13)))) :::
    (forever (neg IndBGAS_Part01.nonhalt120)) :::
    (one (pass Eqv_Misc.TM7.eqv (root k13855)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3356.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8))))) :::
    (forever (neg LongLoopv2.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1036.eqv (pass_no EqvJoin02.TM1691.eqv (pass_no EqvJoin03.TM4078.eqv (pass_no EqvJoin04.TM4872.eqv (neg TCv1_Part01.tm61)))))) :::
    (forever (neg CubicMachines_TM39.TM41.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2023.eqv (pass_no Eqv_v3.TM585.eqv (pass_no Eqv_v2.TM927.eqv (pass_no Eqv_v3.TM261.eqv (neg SOMDC_Class1.TM1.nonhalt)))))) :::
    (one (pass Eqv_v3.TM463.eqv (pass Eqv_v3.TM464.eqv (pass Eqv_Misc.TM7.eqv (root k13855)))) eq_refl) :::
    (forever (neg TCv1_Part01.tm138)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75949)) :::
    (forever (pass_no EqvJoin01.TM1137.eqv (neg CTLv2_Part08.nonhalt456))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt17)) :::
    (forever (neg CGASv1.nonhalt26)) :::
    (forever (pass_no EqvJoin01.TM517.eqv (neg CTLv2_Part03.nonhalt171))) :::
    (forever (pass_no EqvJoin01.TM347.eqv (neg Indv3_Part01.nonhalt202))) :::
    (forever (neg CTLv2_Part03.nonhalt372)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM390.eqv) (neg CPS_LRU_v4.nonhalt65675))) :::
    (forever (neg TCv1_Part01.tm34)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76682)) :::
    (forever (pass_no EqvJoin04.TM4361.eqv (neg RWL_mod_v5_First.nonhalt76682))) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4557.eqv) (at_slot (slot RWLAccHaltv2_First.tm43))) eq_refl) :::
    (forever (neg CTLv1.nonhalt22722)) :::
    (forever (pass_no EqvJoin04.TM5172.eqv (neg Indv5_Part01.nonhalt28))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1831.eqv) (neg CPS_LRU_v4.nonhalt67490))) :::
    (forever (neg CPS_LRU_v4.nonhalt67490)) :::
    (forever (pass_no Eqv_v2.TM1912.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2603.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1621.eqv) (neg SBCv2_6x2_solved.nonhalt4))))) :::
    (forever (neg NG_v1_Part02.nonhalt13258)) ::: nilC).
Qed.

Lemma part018
    (k13899 : Known (TM_from_str (List.nth 7 block018 "")))
    (k13916 : Known (TM_from_str (List.nth 24 block018 "")))
    (k12672 : Known (TM_from_str (List.nth 83 block024 "")))
    (k13968 : Known (TM_from_str (List.nth 76 block018 "")))
    (k14008 : Known (TM_from_str (List.nth 116 block018 "")))
    (k14055 : Known (TM_from_str (List.nth 163 block018 "")))
    (k12761 : Known (TM_from_str (List.nth 172 block024 "")))
    (k7512 : Known (TM_from_str (List.nth 124 block052 ""))) : Covers (List.map TM_from_str block018).
Proof.
  exact (
    (one (pos SOTCv1.TM1.halt) eq_refl) :::
    (one (pass Eqv_v2.TM2299.eqv (pos QuadraticMess30.TM1.halt)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt58636)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76036)) :::
    (forever (neg FARv1_Part01.nonhalt64)) :::
    (forever (neg NG_v1_Part02.nonhalt13239)) :::
    (forever (neg Queue_v1.TM2.nonhalt)) :::
    k13899 :::
    (forever (pass_no Eqv_v2.TM405.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM451.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2082.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))))) :::
    (forever (neg CPS_LRU_v3.nonhalt53164)) :::
    (forever (pass_no Eqv_v2.TM2151.eqv (neg RGRv1.nonhalt2))) :::
    (forever (pass_no Eqv_v2.TM292.eqv (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))) :::
    (one (pos CubicMachines_TM39.TM39.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM668.eqv (neg Loop4SSv1.TM1.nonhalt))) :::
    (forever (neg Indv4_Part01.nonhalt15)) :::
    (forever (neg CPS_LRU_v4.nonhalt64029)) :::
    (one (pass EqvJoin03.TM3357.eqv (at_slot (slot UBRRBAHaltv1.tm54))) eq_refl) :::
    (one (pass EqvJoin03.TM3358.eqv (at_slot (slot UBRRBAHaltv1.tm54))) eq_refl) :::
    (one (pass EqvJoin04.TM4362.eqv (at_slot (slot RWLAccHaltv1.tm690))) eq_refl) :::
    (one (pass EqvJoin04.TM4363.eqv (at_slot (slot RWLAccHaltv1.tm690))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt73058)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77287)) :::
    (forever (pass_no Eqv_v2.TM800.eqv (neg Loop4v1.TM59.nonhalt))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt80)) :::
    k13916 :::
    (forever (neg NG_v1_Part02.nonhalt12581)) :::
    (forever (pass_no EqvJoin01.TM1018.eqv (neg CTLv1.nonhalt302))) :::
    (forever (neg CTLv1.nonhalt24380)) :::
    (forever (pass_no EqvJoin01.TM348.eqv (pass_no EqvJoin01.TM1018.eqv (neg CTLv1.nonhalt302)))) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt145)) :::
    (forever (neg SOC_2_3_v2.TM143.nonhalt)) :::
    (forever (neg FractalInv.TM7.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1832.eqv (neg BLECv1.TM19.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3359.eqv (neg CTLv1.nonhalt5098))) :::
    (forever (pass_no EqvJoin03.TM3360.eqv (neg SOC_2_3_v2.TM143.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3361.eqv (pass_no EqvJoin04.TM4783.eqv (neg RRBAv1_Part01.tm129)))) :::
    (forever (neg FractalType1v2.nonhalt13)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt55)) :::
    (forever (pass_no EqvJoin04.TM4364.eqv (neg SOCv2_6x2_solved.nonhalt55))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4327.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))))) :::
    (forever (pass_no EqvJoin02.TM1833.eqv (neg RWL_mod_v3.nonhalt58260))) :::
    (forever (pass_no Eqv_Misc.TM27.eqv (pass_no Eqv_v3.TM104.eqv (neg SOC_Long49b.SOC20.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89))) :::
    (forever (pass_no Eqv_v2.TM1639.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2573.eqv) (pass_no EqvJoin02.TM1429.eqv (neg SBCv1_6x2_solved.nonhalt89)))) :::
    (forever (neg SBCv5.TM18.nonhalt)) :::
    (one (pass EqvJoin02.TM1834.eqv (at_slot (slot RWLAccHaltv3_Part01.tm155))) eq_refl) :::
    (one (pass EqvJoin02.TM1835.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm27))) eq_refl) :::
    (forever (neg SOCv2_6x2_solved.nonhalt75)) :::
    (forever (pass_no EqvJoin03.TM3363.eqv (neg SOCv2_6x2_solved.nonhalt75))) :::
    (forever (neg SOCv2_6x2_solved.nonhalt2)) :::
    (forever (pass_no EqvJoin02.TM1836.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5075.eqv) (neg SOCv2_6x2_solved.nonhalt112)))) :::
    (forever (pass_no EqvJoin04.TM4365.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5075.eqv) (neg SOCv2_6x2_solved.nonhalt112)))) :::
    (forever (pass_no EqvJoin04.TM4366.eqv (neg SOCv2_6x2_solved.nonhalt55))) :::
    (forever (pass_no EqvJoin04.TM4367.eqv (neg SOCv2_6x2_solved.nonhalt55))) :::
    (forever (pass_no EqvJoin02.TM1837.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4324.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0)))))) :::
    (forever (neg SOC_2_4_v4.TM232.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM242.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4328.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))))) :::
    (forever (neg RWL_mod_v4.nonhalt75359)) :::
    (forever (pass_no EqvJoin02.TM1838.eqv (neg RWL_mod_v4.nonhalt75359))) :::
    (forever (pass_no EqvJoin02.TM1839.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3290.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))))) :::
    (forever (pass_no Eqv_v2.TM2674.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2651.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3286.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (neg PR_BEC.TM4.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2164.eqv (neg IndBECv1.Others.nonhalt7))) :::
    (forever (neg FractalBEC.nonhalt10)) :::
    (forever (neg BECv10.TM34.nonhalt)) :::
    (one (pass Eqv_v2.TM1200.eqv (root k12672)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM25.eqv (neg SOCSSv4.TM1.nonhalt))) :::
    (forever (neg RRBAv1_Part01.tm123)) :::
    (forever (neg CounterClass2v3.nonhalt)) :::
    (forever (neg Indv4_Part03.nonhalt52)) :::
    (forever (neg CPS_LRU_v4.nonhalt68556)) :::
    (forever (pass_no EqvJoin03.TM3364.eqv (neg RWL_mod_v4.nonhalt74532))) :::
    (forever (pass_no EqvJoin02.TM1840.eqv (neg RWL_mod_v4.nonhalt74532))) :::
    (forever (pass_no EqvJoin01.TM349.eqv (neg CPS_LRU_v4.nonhalt68556))) :::
    k13968 :::
    (forever (pass_no EqvJoin04.TM5201.eqv (neg RWL_mod_v4.nonhalt65243))) :::
    (one (pos PR_SOBC.TM1.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4369.eqv) (pass_no Eqv_v2.TM1673.eqv (neg RRBAv4.tm1461)))) :::
    (forever (pass_no Eqv_v2.TM1673.eqv (neg RRBAv4.tm1461))) :::
    (forever (neg FARv1_Part01.nonhalt53)) :::
    (forever (neg Indv4_Part02.nonhalt41)) :::
    (one (pos PR_SOBL.TM1.halt) eq_refl) :::
    (one (pass EqvJoin01.TM872.eqv (pass EqvJoin03.TM3208.eqv (pass EqvJoin01.TM1014.eqv (at_slot (slot RWLAccHaltv5.tm321))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM350.eqv (neg CTLv1.nonhalt12586))) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm715)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4982.eqv (neg SOCv1_6x2_solved.nonhalt114))) :::
    (forever (pass_no EqvJoin04.TM4370.eqv (pass_no EqvJoin04.TM4982.eqv (neg SOCv1_6x2_solved.nonhalt114)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4995.eqv) (neg SOC_2_4_v3.TM93.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4993.eqv (neg SOCv1_6x2_solved.nonhalt11))) :::
    (forever (pass_no EqvJoin03.TM3365.eqv (pass_no EqvJoin04.TM4993.eqv (neg SOCv1_6x2_solved.nonhalt11)))) :::
    (forever (pass_no EqvJoin04.TM4985.eqv (neg SOC_2_4_v3.TM83.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4996.eqv (neg SOCv1_6x2_solved.nonhalt26))) :::
    (forever (pass_no EqvJoin03.TM3366.eqv (pass_no EqvJoin04.TM4996.eqv (neg SOCv1_6x2_solved.nonhalt26)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3370.eqv) (pass_no Eqv_v2.TM273.eqv (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))))) :::
    (forever (neg SOC_2_4_v3.TM88.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt200)) :::
    (forever (pass_no EqvJoin03.TM3367.eqv (neg SOCv1_6x2_solved.nonhalt200))) :::
    (forever (pass_no EqvJoin03.TM3368.eqv (pass_no EqvJoin04.TM4996.eqv (neg SOCv1_6x2_solved.nonhalt26)))) :::
    (forever (pass_no EqvJoin03.TM3369.eqv (pass_no EqvJoin04.TM4996.eqv (neg SOCv1_6x2_solved.nonhalt26)))) :::
    (forever (pass_no Eqv_v2.TM273.eqv (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt196)) :::
    (forever (pass_no EqvJoin04.TM4371.eqv (neg SOCv1_6x2_solved.nonhalt196))) :::
    (forever (neg SOC_2_4_v3.TM94.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt232)) :::
    (forever (pass_no EqvJoin04.TM4788.eqv (neg SOCv1_6x2_solved.nonhalt232))) :::
    (forever (neg SOC_2_4_v3.TM82.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4991.eqv) (neg SOCv1_6x2_solved.nonhalt11))) :::
    (forever (pass_no EqvJoin03.TM3371.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4991.eqv) (neg SOCv1_6x2_solved.nonhalt11)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4998.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4995.eqv) (neg SOC_2_4_v3.TM93.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2137.eqv (neg Sk1Class2_v2.TM8.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM351.eqv (pass_no EqvJoin03.TM3231.eqv (neg TCv1_Part01.tm166)))) :::
    (forever (pass_no EqvJoin01.TM352.eqv (pass_no EqvJoin02.TM1814.eqv (pass_no EqvJoin03.TM3232.eqv (neg TCv1_Part01.tm166))))) :::
    (forever (pass_no EqvJoin01.TM353.eqv (pass_no EqvJoin03.TM3232.eqv (neg TCv1_Part01.tm166)))) :::
    (forever (pass_no Eqv_v2.TM688.eqv (neg Sk1Class2_v2.TM8.nonhalt))) :::
    k14008 :::
    (forever (neg BMO7.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))) :::
    (forever (neg SOC_2_4_v5.TM171.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4975.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt201)) :::
    (forever (neg CPS_LRU_v4.nonhalt68873)) :::
    (forever (neg RRBAv4.tm1401)) :::
    (forever (pass_no EqvJoin01.TM1262.eqv (neg CTLv1.nonhalt19309))) :::
    (forever (pass_no EqvJoin01.TM1263.eqv (pass_no EqvJoin03.TM4100.eqv (neg CTLv1.nonhalt19309)))) :::
    (forever (neg CTLv2_Part03.nonhalt378)) :::
    (forever (neg NG_v1_Part01.nonhalt11170)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm24)) eq_refl) :::
    (forever (neg TCv1_Part01.tm188)) :::
    (forever (neg CTLv1.nonhalt21757)) :::
    (forever (pass_no EqvJoin01.TM1129.eqv (neg NG_v1_Part03.nonhalt13692))) :::
    (forever (pass_no Eqv_v2.TM163.eqv (neg SBCv2_6x2_solved.nonhalt4))) :::
    (forever (pass_no EqvJoin01.TM1098.eqv (neg NG_v1_Part04.nonhalt13726))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm22)) eq_refl) :::
    (one (pass Eqv_v2.TM872.eqv (pos SOBCv5.TM63.halt)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2351)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt48482)) :::
    (forever (pass_no EqvJoin04.TM4927.eqv (neg CGASv1.nonhalt26))) :::
    (forever (neg BECv1_6x2_solved.nonhalt24)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1929.eqv) (neg RWL_mod_v5_First.nonhalt76467))) :::
    (forever (pass_no EqvJoin01.TM1260.eqv (neg CPS_LRU_v1.nonhalt11173))) :::
    (forever (neg Indv5_Part02.nonhalt42)) :::
    (forever (neg NG_v1_Part01.nonhalt11825)) :::
    (forever (neg CTLv2_Tail.nonhalt657)) :::
    (forever (neg CTLv2_Part09.nonhalt525)) :::
    (forever (pass_no Eqv_v2.TM2415.eqv (neg BLECv2.TM4.nonhalt))) :::
    (forever (neg IndBGAS_Part01.nonhalt93)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75910)) :::
    (forever (neg LongLoopv2.TM18.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM624.eqv (neg HLv2_Part01.nonhalt41))) :::
    (forever (pass_no Eqv_v2.TM1825.eqv (pass_no EqvJoin02.TM1963.eqv (neg HLv2_Part01.nonhalt41)))) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt6)) :::
    (forever (pass_no Eqv_v2.TM1273.eqv (neg SBCv1_6x2_solved.nonhalt208))) :::
    (forever (pass_no Eqv_v2.TM1375.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1628.eqv) (pass_no EqvJoin02.TM1694.eqv (neg SBCv1_6x2_solved.nonhalt208))))) :::
    (forever (neg Indv3_Part02.nonhalt490)) :::
    (forever (pass_no Eqv_v2.TM1598.eqv (neg SBCv1_6x2_solved.nonhalt245))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt64)) :::
    (forever (neg NG_v1_Part02.nonhalt13265)) :::
    (forever (pass_no EqvJoin03.TM3372.eqv (neg NG_v1_Part02.nonhalt13265))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77254)) :::
    (forever (neg CTLv1.nonhalt20343)) :::
    (forever (neg CTLv1.nonhalt19345)) :::
    k14055 :::
    (forever (neg RWL_mod_v3.nonhalt55605)) :::
    (forever (neg CPS_LRU_v2.nonhalt37921)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76498)) :::
    (one (pos SOBCv7.TM71.halt) eq_refl) :::
    (forever (neg HLv2_Part02.nonhalt66)) :::
    (forever (neg FARv1_Part01.nonhalt32)) :::
    (forever (neg IndBGAS_Part01.nonhalt121)) :::
    (forever (pass_no EqvJoin04.TM4789.eqv (neg RRBAv1_Part01.tm129))) :::
    (forever (pass_no EqvJoin03.TM3373.eqv (pass_no EqvJoin04.TM4789.eqv (neg RRBAv1_Part01.tm129)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76815)) :::
    (one (pass EqvJoin04.TM4372.eqv (pos SOBCv7.TM71.halt)) eq_refl) :::
    (one (pos SOBCv5.TM18.halt) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4901.eqv (neg RWL_mod_v3.nonhalt58260))) :::
    (forever (pass_no EqvJoin01.TM518.eqv (neg RWL_mod_v4.nonhalt73064))) :::
    (forever (neg NG_v1_Part01.nonhalt9312)) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm15_tm16.tm16)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12112)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_Misc.TM29.eqv) (pass_no Eqv_Misc.TM30.eqv (neg Long49.Long49.nonhalt)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76515)) :::
    (forever (neg IndBGAS_Part01.nonhalt118)) :::
    (forever (neg CTLv1.nonhalt7465)) :::
    (forever (pass_no Eqv_v2.TM681.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1944.eqv) (pass_no EqvJoin04.TM4559.eqv (neg SBCv1_6x2_solved.nonhalt89))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1970.eqv) (pass_no EqvJoin02.TM1430.eqv (pass_no EqvJoin04.TM4559.eqv (neg SBCv1_6x2_solved.nonhalt89))))) :::
    (forever (neg CTLv1.nonhalt37149)) :::
    (forever (pass_no EqvJoin01.TM985.eqv (neg Indv3_Part01.nonhalt281))) :::
    (forever (neg CPS_LRU_v4.nonhalt62662)) :::
    (forever (pass_no EqvJoin02.TM1841.eqv (neg CPS_LRU_v4.nonhalt62662))) :::
    (one (pos SOBCv7.TM72.halt) eq_refl) :::
    (forever (neg SBCv6.TM7.nonhalt)) :::
    (forever (neg Loop3v2.TM35.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt80)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2181)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt124)) :::
    (one (pos SOBCv5.TM16.halt) eq_refl) :::
    (one (pos M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.M172044.halts_172044) eq_refl) :::
    (forever (pass_no EqvJoin01.TM355.eqv (neg RWL_mod_v5_Part03.nonhalt76944))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm68)) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt105)) :::
    (forever (neg CTLv1.nonhalt23148)) :::
    (forever (neg NG_v1_Part01.nonhalt10887)) :::
    (forever (pass_no EqvJoin04.TM4928.eqv (neg NG_v1_Part01.nonhalt10887))) :::
    (forever (pass_no EqvJoin01.TM356.eqv (pass_no EqvJoin04.TM4290.eqv (neg RWL_mod_v5_Part03.nonhalt76944)))) :::
    (one (pass EqvJoin03.TM3374.eqv (pos SOBCv5.TM18.halt)) eq_refl) :::
    (forever (neg CTLv1.nonhalt21932)) :::
    (forever (neg NG_v1_Part01.nonhalt11310)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm692)) eq_refl) :::
    (one (pos SOBCv5.TM14.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv9_Part02_tm31.tm31)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt75741)) :::
    (forever (pass_no EqvJoin01.TM1087.eqv (neg NG_v1_Part02.nonhalt13113))) :::
    (forever (pass_no EqvJoin01.TM1396.eqv (neg NG_v1_Part01.nonhalt9110))) :::
    (forever (neg CPS_LRU_v4.nonhalt64383)) :::
    (forever (neg NG_v1_Part02.nonhalt13172)) :::
    (forever (pass_no EqvJoin04.TM4373.eqv (neg NG_v1_Part02.nonhalt13172))) :::
    (forever (pass_no EqvJoin01.TM519.eqv (neg CTLv1.nonhalt37034))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4515.eqv) (neg CTLv1.nonhalt24302))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm105)) eq_refl) :::
    (forever (neg CTLv1.nonhalt16615)) :::
    (forever (neg HLv2_Part02.nonhalt72)) :::
    (forever (pass_no EqvJoin01.TM1147.eqv (pass_no EqvJoin01.TM1131.eqv (neg NG_v1_Part01.nonhalt11726)))) :::
    (one (pass Eqv_v2.TM1928.eqv (at_slot (slot UBRRBAHaltv1.tm58))) eq_refl) :::
    (one (pass EqvJoin03.TM3375.eqv (pass Eqv_v2.TM1928.eqv (at_slot (slot UBRRBAHaltv1.tm58)))) eq_refl) :::
    (one (pass Eqv_v3.TM472.eqv (root k12761)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4929.eqv (neg HLv2_Part02.nonhalt72))) :::
    (forever (neg NG_v1_Part01.nonhalt10580)) :::
    (forever (neg CTLv2_Part01.nonhalt20)) :::
    (one (pass Eqv_v2.TM1887.eqv (at_slot (slot RWLAccHaltv8_Part02_tm24.tm24))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3376.eqv (neg NG_v1_Part02.nonhalt13258))) :::
    (forever (neg NG_v1_Part02.nonhalt12956)) :::
    (forever (neg NG_v1_Part01.nonhalt9187)) :::
    (one (pass Eqv.TM87.eqv (pass Eqv_Misc.TM9.eqv (pass Eqv_v3.TM577.eqv (root k7512)))) eq_refl) :::
    (one (pass Eqv_Misc.TM9.eqv (pass Eqv_v3.TM577.eqv (root k7512))) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt20)) :::
    (forever (neg SOBCv8.TM6.nonhalt)) :::
    (forever (neg RWL_mod_v3.nonhalt58298)) :::
    (forever (neg CTLv1.nonhalt38039)) :::
    (forever (neg CTLv1.nonhalt39626)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt106)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1050)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12194)) :::
    (forever (pass_no EqvJoin04.TM4374.eqv (neg NG_v1_Part01.nonhalt12194))) :::
    (forever (neg TCv2_Part14.tm63)) :::
    (forever (neg SOBCv13.TM12.nonhalt)) :::
    (forever (neg FractalInv_v2.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM873.eqv (neg RWL_mod_v5_First.nonhalt75902))) :::
    (forever (neg NG_v1_Part02.nonhalt12419)) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm750)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2371.eqv (neg HLv2_Part01.nonhalt44))) :::
    (forever (pass_no Eqv_v2.TM616.eqv (neg BECv1_6x2_solved.nonhalt46))) :::
    (forever (pass_no EqvJoin01.TM950.eqv (pass_no EqvJoin02.TM1668.eqv (pass_no EqvJoin02.TM2699.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5085.eqv) (neg CPS_LRU_v4.nonhalt68750)))))) :::
    (forever (pass_no EqvJoin01.TM951.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4733.eqv) (pass_no EqvJoin02.TM2704.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340)))))) :::
    (forever (pass_no EqvJoin03.TM3377.eqv (neg RRBAv1_Part01.tm72))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1738.eqv) (pass_no Eqv.TM96.eqv (neg FARv1_Part01.nonhalt36)))) :::
    (forever (pass_no Eqv_v2.TM1408.eqv (neg FARv1_Part01.nonhalt36))) ::: nilC).
Qed.

Lemma part017
    (k16176 : Known (TM_from_str (List.nth 75 block001 "")))
    (k14246 : Known (TM_from_str (List.nth 95 block017 "")))
    (k12617 : Known (TM_from_str (List.nth 28 block024 "")))
    (k14268 : Known (TM_from_str (List.nth 117 block017 "")))
    (k14276 : Known (TM_from_str (List.nth 125 block017 "")))
    (k14287 : Known (TM_from_str (List.nth 136 block017 ""))) : Covers (List.map TM_from_str block017).
Proof.
  exact (
    (forever (neg HLv2_Part01.nonhalt6)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm217)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt46)) :::
    (forever (neg NG_v1_Part01.nonhalt11849)) :::
    (forever (pass_no EqvJoin04.TM4790.eqv (neg BECv1_6x2_solved.nonhalt46))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM846.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4351.eqv) (at_slot (slot RWLAccHaltv3_Part03.tm701)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm411)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt74842)) :::
    (forever (pass_no EqvJoin01.TM874.eqv (neg NG_v1_Part01.nonhalt9824))) :::
    (forever (pass_no EqvJoin01.TM875.eqv (neg CTLv1.nonhalt16667))) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm738)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3392.eqv) (pass_no EqvJoin01.TM1269.eqv (neg RWL_mod_v5_Part03.nonhalt76896)))) :::
    (forever (neg Loop4v4.TM20.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3378.eqv (neg NG_v1_Part02.nonhalt12419))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76344)) :::
    (forever (neg FARv1_Part01.nonhalt100)) :::
    (forever (neg CTLv1.nonhalt5542)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm16)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12388)) :::
    (forever (neg NG_v1_Part01.nonhalt11464)) :::
    (forever (pass_no EqvJoin01.TM986.eqv (neg TCv1_Part01.tm27))) :::
    (one (pass Eqv_v2.TM1154.eqv (at_slot (slot RWLAccHaltv3_Part03.tm663))) eq_refl) :::
    (forever (neg CTLv1.nonhalt24378)) :::
    (forever (pass_no EqvJoin04.TM5120.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3392.eqv) (pass_no EqvJoin01.TM1269.eqv (neg RWL_mod_v5_Part03.nonhalt76896))))) :::
    (forever (neg TCv1_Part01.tm304)) :::
    (forever (pass_no EqvJoin03.TM3379.eqv (neg TCv1_Part01.tm304))) :::
    (forever (neg NG_v1_Part01.nonhalt12224)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm19)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM266.eqv (neg SOCMisc.TM5.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2441.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4459.eqv) (neg SOC_3_3_v1.tm29)))) :::
    (forever (pass_no Eqv_v2.TM2045.eqv (pass_no EqvJoin03.TM3236.eqv (pass_no Eqv_v2.TM1088.eqv (neg SOBCv3.TM19.nonhalt))))) :::
    (forever (neg CPS_LRU_v3.nonhalt49522)) :::
    (forever (neg CTLv1.nonhalt10097)) :::
    (forever (neg SOBCv9.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM987.eqv (neg NG_v1_Part01.nonhalt8339))) :::
    (forever (pass_no Eqv_v3.TM272.eqv (pass_no Eqv_v4.TM13.eqv (neg SOMDCv3.TM1.nonhalt)))) :::
    (forever (neg NG_v1_Part02.nonhalt13025)) :::
    (forever (pass_no Eqv_v2.TM2358.eqv (neg IndSBCv1.nonhalt23))) :::
    (one (pass EqvJoin01.TM988.eqv (at_slot (slot RWLAccHaltv1.tm2162))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM989.eqv (neg TCv1_Part01.tm61))) :::
    (forever (pass_no EqvJoin01.TM1336.eqv (pass_no EqvJoin01.TM981.eqv (neg CTLv1.nonhalt39288)))) :::
    (forever (neg SBCv3.TM118.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1330.eqv (neg RWL_mod_v5_First.nonhalt76222))) :::
    (one (pos Others_v3.TM9.halt) eq_refl) :::
    (forever (neg TCv1_Part01.tm88)) :::
    (forever (pass_no EqvJoin03.TM3380.eqv (neg TCv1_Part01.tm304))) :::
    (forever (pass_no Eqv_v2.TM218.eqv (neg FARv1_Part01.nonhalt114))) :::
    (one (pos TranslatedBellv6.halt) eq_refl) :::
    (forever (neg BTCv4.TM2.nonhalt)) :::
    (forever (neg TranslatedBellv2.TM1.nonhalt)) :::
    (forever (neg SOBCv14.TM1.nonhalt)) :::
    (forever (neg FIBv3.TM2.nonhalt)) :::
    (forever (neg Indv5_Part01.nonhalt31)) :::
    (forever (neg CTLv1.nonhalt18161)) :::
    (forever (neg NG_v1_Part02.nonhalt13222)) :::
    (forever (neg NG_v1_Part01.nonhalt11246)) :::
    (forever (neg RRBAv1_Part01.tm79)) :::
    (forever (neg FractalInv.TM4.nonhalt)) :::
    (forever (neg CTLv1.nonhalt24702)) :::
    (forever (neg FractalType0.TM4.nonhalt)) :::
    (forever (neg FractalType0.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM914.eqv (neg CTLv1.nonhalt18939))) :::
    (one (pass Eqv_v2.TM261.eqv (at_slot (slot UBRRBAHaltv2.tm46))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4375.eqv (neg CTLv2_Part03.nonhalt315))) :::
    (forever (neg IndBECv1.Others.nonhalt12)) :::
    (forever (pass_no EqvJoin03.TM3381.eqv (neg RWL_mod_v5_Part03.nonhalt76955))) :::
    (forever (neg NG_v1_Part02.nonhalt12928)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm41.tm25)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM581.eqv) (neg RWL_mod_v5_Part04.nonhalt77160))) :::
    (forever (pass_no EqvJoin01.TM357.eqv (neg RWL_mod_v5_First.nonhalt76360))) :::
    (forever (neg RWLAcc_v1.nonhalt14)) :::
    (forever (neg CTLv1.nonhalt23788)) :::
    (one (pass Eqv_v2.TM995.eqv (root k16176)) eq_refl) :::
    (one (pass Eqv_v2.TM1511.eqv (at_slot (slot RRBAHaltv1_Short.tm29))) eq_refl) :::
    (forever (neg SOC_2_4_v3.TM192.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1732.eqv (pass_no EqvJoin04.TM4755.eqv (neg SOC_2_4_v3.TM195.nonhalt)))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM609.eqv) (pass EqvJoin02.TM2617.eqv (at_slot (slot RRBAHaltv1_Short.tm29)))) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM193.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM189.nonhalt)) :::
    (forever (neg SOC_2_3_v4.TM192.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM186.nonhalt)) :::
    (forever (neg SOC_2_3_v4.TM46.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12773)) :::
    (forever (pass_no Eqv_v3.TM340.eqv (neg SOC_2_3_v4.TM150.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2345.eqv (pass_no Eqv_v3.TM336.eqv (pass_no Eqv.TM65.eqv (neg SOC_2_3_v4.TM181.nonhalt))))) :::
    (forever (neg SOC_2_3_v2.TM139.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM325.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt)))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm6)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2483.eqv (pass_no Eqv_v3.TM324.eqv (pass_no Eqv_v3.TM325.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4609.eqv) (pass_no EqvJoin04.TM4542.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4540.eqv) (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))))) :::
    (forever (pass_no Eqv_v2.TM1152.eqv (neg SOC_2_4_v5.TM16.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3588.eqv) (neg SOC_2_4_v3.TM25.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM501.eqv (neg CGASv1.nonhalt21))) :::
    (forever (neg RRBAv4.tm1894)) :::
    k14246 :::
    (forever (pass_no Eqv_v3.TM459.eqv (neg SOCSSv2.TM9.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4542.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4540.eqv) (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4540.eqv) (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) :::
    (forever (pass_no EqvJoin01.TM677.eqv (neg CTLv1.nonhalt24248))) :::
    (one (pass Eqv_v2.TM2175.eqv (root k12617)) eq_refl) :::
    (forever (neg BECv7.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1880.eqv (neg SOC_2_3_v1.TM216.nonhalt))) :::
    (forever (neg SOC_2_3_v4.TM221.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1842.eqv (pass_no Eqv_v2.TM1880.eqv (neg SOC_2_3_v1.TM216.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM485.eqv (neg SOC_2_3_v1.TM195.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM185.eqv (pass_no Eqv_v3.TM186.eqv (neg SOC_2_4_v8.TM253.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM186.eqv (neg SOC_2_4_v8.TM253.nonhalt))) :::
    (forever (neg SOC_2_4_v8.TM253.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv6.tm135)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1700)) eq_refl) :::
    (forever (neg IndBECv1.BL.nonhalt8)) :::
    (forever (pass_no EqvJoin04.TM4376.eqv (neg IndBECv1.BL.nonhalt8))) :::
    (forever (neg BECv1_6x2_solved.nonhalt93)) :::
    (forever (pass_no Eqv_v2.TM2430.eqv (neg RRBAv3.tm454))) :::
    (forever (neg FARv1_Part01.nonhalt38)) :::
    (forever (neg IndBGAS_Part01.nonhalt126)) :::
    k14268 :::
    (one (pass Eqv_v4.TM26.eqv (root k14268)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2170.eqv (neg SBCv2_6x2_solved.nonhalt68))) :::
    (forever (pass_no EqvJoin01.TM678.eqv (neg NG_v1_Part03.nonhalt13440))) :::
    (forever (pass_no Eqv_v3.TM162.eqv (neg SBCv8.TM31.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2612.eqv (neg IndSBCv1.nonhalt59))) :::
    (forever (pass_no Eqv_v2.TM968.eqv (neg IndSBCv1.nonhalt56))) :::
    (forever (neg SBCv8.TM31.nonhalt)) :::
    k14276 :::
    (one (at_slot (slot RWLAccHaltv1.tm2300)) eq_refl) :::
    (forever (neg FARv2.nonhalt36)) :::
    (forever (pass_no EqvJoin04.TM4377.eqv (neg FARv2.nonhalt36))) :::
    (forever (neg NG_v1_Part01.nonhalt12008)) :::
    (forever (neg NG_v1_Part01.nonhalt11624)) :::
    (one (pass Eqv_v2.TM774.eqv (pass Eqv_v3.TM356.eqv (pass Eqv_v3.TM597.eqv (pass Eqv_v2.TM1393.eqv (pos PR_SOBL.TM1.halt))))) eq_refl) :::
    (one (pass Eqv_v2.TM1585.eqv (pass Eqv_v3.TM597.eqv (pass Eqv_v2.TM1393.eqv (pos PR_SOBL.TM1.halt)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1264.eqv (neg NG_v1_Part01.nonhalt12148))) :::
    (forever (neg NG_v1_Part02.nonhalt12592)) :::
    (forever (pass_no EqvJoin01.TM1050.eqv (neg CTLv1.nonhalt949))) :::
    k14287 :::
    (forever (pass_no EqvJoin01.TM520.eqv (neg RWL_mod_v4.nonhalt74972))) :::
    (one (at_slot (slot RWLAccHaltv5.tm415)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5178.eqv (neg NG_v1_Part01.nonhalt11790))) :::
    (forever (pass_no EqvJoin04.TM5180.eqv (neg NG_v1_Part01.nonhalt60))) :::
    (forever (neg IndBECv1._3ary.nonhalt3)) :::
    (forever (neg CTLv2_Part03.nonhalt381)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1881.eqv) (pass_no EqvJoin02.TM1405.eqv (neg CTLv2_Part08.nonhalt407)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1886.eqv) (pass_no EqvJoin02.TM1411.eqv (pass_no EqvJoin03.TM3049.eqv (pass_no EqvJoin04.TM4769.eqv (neg CTLv2_Part08.nonhalt423)))))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm145)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2519)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm26)) eq_refl) :::
    (one (pass EqvJoin03.TM3382.eqv (at_slot (slot RWLAccHaltv1.tm2519))) eq_refl) ::: nilC).
Qed.

Lemma part016
    (k12623 : Known (TM_from_str (List.nth 34 block024 "")))
    (k12871 : Known (TM_from_str (List.nth 72 block023 ""))) : Covers (List.map TM_from_str block016).
Proof.
  exact (
    (one (at_slot (slot UBRRBAHaltv2.tm15)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM952.eqv (neg NG_v1_Part01.nonhalt9146))) :::
    (forever (neg CTLv1.nonhalt18484)) :::
    (forever (neg SBCv3.TM131.nonhalt)) :::
    (forever (neg TCv1_Part01.tm184)) :::
    (forever (neg Bouncer_v2.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3383.eqv (neg NG_v1_Part02.nonhalt12470))) :::
    (one (pass Eqv_v2.TM540.eqv (root k12623)) eq_refl) :::
    (forever (neg CTLv1.nonhalt20171)) :::
    (forever (neg CTLv1.nonhalt23440)) :::
    (forever (pass_no EqvJoin01.TM1200.eqv (neg CTLv1.nonhalt22079))) :::
    (forever (pass_no EqvJoin01.TM358.eqv (neg CTLv1.nonhalt22526))) :::
    (one (pass EqvJoin01.TM953.eqv (pass EqvJoin03.TM3207.eqv (pass EqvJoin01.TM1014.eqv (at_slot (slot RWLAccHaltv5.tm321))))) eq_refl) :::
    (one (pass EqvJoin03.TM3384.eqv (at_slot (slot RWLAccHaltv3_Part01.tm114))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part08.tm698)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76786)) :::
    (forever (pass_no EqvJoin01.TM1218.eqv (neg RWL_mod_v5_First.nonhalt76497))) :::
    (forever (neg CTLv1.nonhalt22511)) :::
    (forever (neg CTLv1.nonhalt24319)) :::
    (forever (neg NG_v1_Part03.nonhalt13446)) :::
    (forever (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))) :::
    (forever (neg M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.TM1.nonhalt)) :::
    (one (pass EqvJoin03.TM3385.eqv (at_slot (slot RWLAccHaltv1.tm156))) eq_refl) :::
    (one (pass EqvJoin04.TM4378.eqv (pos CubicCupHalt_halt25.halt25)) eq_refl) :::
    (one (pass EqvJoin01.TM800.eqv (at_slot (slot RWLAccHaltv1.tm2606))) eq_refl) :::
    (one (pass EqvJoin04.TM4379.eqv (pos CubicCupHalt_halt25.halt25)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1377.eqv) (pass_no EqvJoin03.TM4107.eqv (pass_no Eqv_v2.TM2063.eqv (neg CSv1.TM20.nonhalt))))) :::
    (forever (pass_no EqvJoin03.TM3386.eqv (neg CSv1.TM4.nonhalt))) :::
    (one (pass EqvJoin01.TM801.eqv (at_slot (slot RWLAccHaltv1.tm1801))) eq_refl) :::
    (one (pass EqvJoin03.TM3387.eqv (at_slot (slot RWLAccHaltv6.tm154))) eq_refl) :::
    (one (pass EqvJoin03.TM3388.eqv (at_slot (slot RWLAccHaltv6.tm154))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2265.eqv) (pass EqvJoin03.TM3240.eqv (at_slot (slot RWLAccHaltv2_First.tm119)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM903.eqv) (pass EqvJoin03.TM3241.eqv (pass (@iff_sym _ _ EqvJoin03.TM2868.eqv) (at_slot (slot RWLAccHaltv2_First.tm113))))) eq_refl) :::
    (one (pass EqvJoin03.TM3389.eqv (at_slot (slot RWLAccHaltv2_First.tm119))) eq_refl) :::
    (one (pass EqvJoin03.TM3390.eqv (pass (@iff_sym _ _ EqvJoin03.TM2868.eqv) (at_slot (slot RWLAccHaltv2_First.tm113)))) eq_refl) :::
    (forever (neg CTLv1.nonhalt39485)) :::
    (subtree14336 tree15676) :::
    (forever (neg CPS_LRU_v3.nonhalt53261)) :::
    (forever (neg SOCSS.TM24.nonhalt)) :::
    (forever (neg RRBAv3.tm437)) :::
    (forever (neg CPS_LRU_v3.nonhalt47020)) :::
    (forever (neg CPS_LRU_v3.nonhalt48524)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4380.eqv) (neg TCv1_Part02.tm366))) :::
    (forever (neg TCv1_Part02.tm366)) :::
    (forever (neg NG_v1_Part01.nonhalt9769)) :::
    (forever (pass_no EqvJoin03.TM3391.eqv (neg CTLv1.nonhalt5098))) :::
    (forever (pass_no Eqv_v2.TM1851.eqv (neg SOC_2_3_v3.TM236.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4381.eqv (neg SOC_2_4_v3.TM8.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1269.eqv (neg RWL_mod_v5_Part03.nonhalt76896))) :::
    (one (pass EqvJoin03.TM3393.eqv (at_slot (slot RWLAccHaltv3_Part01.tm17))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM241.eqv (neg FIBv3.TM2.nonhalt))) :::
    (forever (neg Indv5_Part01.nonhalt29)) :::
    (forever (neg SOCSS.TM17.nonhalt)) :::
    (one (pass EqvJoin03.TM3394.eqv (at_slot (slot RWLAccHaltv1.tm337))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12382)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76925)) :::
    (forever (neg NG_v1_Part01.nonhalt8210)) :::
    (forever (neg RWL_mod_v4.nonhalt69327)) :::
    (forever (pass_no EqvJoin01.TM1099.eqv (neg CTLv1.nonhalt21893))) :::
    (one (pass Eqv_v2.TM524.eqv (root k12871)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt73606)) :::
    (forever (neg FARv3.nonhalt130)) :::
    (forever (neg Loop3v2.TM42.nonhalt)) :::
    (forever (neg Loop4v1.TM28.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1897.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1798.eqv) (pass_no EqvJoin01.TM1392.eqv (pass_no EqvJoin01.TM1324.eqv (neg Indv3_Part03.nonhalt912)))))) :::
    (forever (neg FIBv7.TM3.nonhalt)) :::
    (forever (neg CPS_LRU_v3.nonhalt52976)) :::
    (forever (neg Loop3v2.TM33.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1300.eqv (neg NG_v1_Part03.nonhalt13526))) :::
    (forever (pass_no EqvJoin01.TM1292.eqv (pass_no EqvJoin02.TM2359.eqv (neg NG_v1_Part03.nonhalt13526)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76980)) :::
    (forever (neg Indv3_Part03.nonhalt884)) :::
    (forever (pass_no EqvJoin01.TM521.eqv (neg CTLv1.nonhalt39724))) :::
    (forever (neg RRBAv3.tm471)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76960)) :::
    (forever (neg NG_v1_Part02.nonhalt12805)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76665)) :::
    (one (pos SOBCv5.TM56.halt) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt56247)) :::
    (forever (neg RWL_mod_v3.nonhalt53036)) :::
    (forever (neg FARv1_Part03_nonhalt151.nonhalt151)) :::
    (forever (pass_no Eqv_v4.TM1.eqv (neg FARv1_Part03_nonhalt151.nonhalt151))) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt150)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm5)) eq_refl) :::
    (forever (neg CTLv1.nonhalt11310)) :::
    (forever (pass_no EqvJoin03.TM3395.eqv (neg SBCv2_6x2_solved.nonhalt131))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm74)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4382.eqv (neg SOC_3_3_v2.TM57.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3396.eqv (neg SOC_3_3_v2.TM26.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3397.eqv) (pass_no Eqv_v2.TM91.eqv (neg SOC_3_3_v2.TM103.nonhalt)))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm55)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM91.eqv (neg SOC_3_3_v2.TM103.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1897.eqv (neg SOC_3_3_v2.TM55.nonhalt))) :::
    (forever (neg SOC_3_3_v3.TM34.nonhalt)) :::
    (forever (neg SOC_3_3_v2.TM25.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm2)) eq_refl) :::
    (one (pass EqvJoin03.TM3398.eqv (at_slot (slot RRBAHaltv1_Short.tm55))) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt517)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1759)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2016)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM242.eqv (neg SOC_3_3_v5.TM113.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3399.eqv (neg SOC_3_3_v2.TM10.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4537.eqv) (neg SOBCv3.TM26.nonhalt))) :::
    (forever (neg CTLv1.nonhalt39797)) :::
    (forever (neg IndBGAS_Part01.nonhalt72)) :::
    (forever (pass_no EqvJoin02.TM1844.eqv (neg IndBGAS_Part01.nonhalt72))) :::
    (forever (pass_no EqvJoin04.TM4383.eqv (neg IndBGAS_Part01.nonhalt72))) :::
    (forever (neg CPS_LRU_v4.nonhalt68765)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76635)) :::
    (forever (neg RWL_mod_v3.nonhalt58363)) ::: nilC).
Qed.
