From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import BB6Increment.
From BusyCoq Require BC BECv10 BECv1_6x2_solved BECv4 BECv5 BECv7.
From BusyCoq Require BECv8 BGASv2 BLECv1 BLECv2 BLECv3y BLECv3z.
From BusyCoq Require BLECv5 BLv1 BLv2 BLv3 BMO9 BTCv3.
From BusyCoq Require Bell60 BellPair BlockWords CCA3 CCA9 CCAv1.
From BusyCoq Require CGASv1 CGASv4 CPS_LRU_v1 CPS_LRU_v2 CPS_LRU_v3 CPS_LRU_v4.
From BusyCoq Require CSv1 CTLCertv1 CTLv1 CTLv2_Part01 CTLv2_Part02 CTLv2_Part03.
From BusyCoq Require CTLv2_Part06_nonhalt395 CTLv2_Part08 CTLv2_Part09 CTLv2_Part10_nonhalt570 CTLv2_Part10_nonhalt578 CTLv2_Part10_nonhalt581.
From BusyCoq Require CTLv2_Part10_nonhalt585 CTLv2_Tail ChaoticBell1Halt CounterClass1.CounterClass1 CounterClass4 CounterFinned.
From BusyCoq Require CubicCapHalt_halt14 CubicCapHalt_halt24 CubicCapHalt_halt46_halt27 CubicCapLoop CubicCapLoop_v2 CubicCupHalt_halt1.
From BusyCoq Require CubicCupHalt_halt25 CubicMachines_Cubic1718 CubicMachines_TM39 CubicMess_TM3d CubicMess_v2_Short Eqv.
From BusyCoq Require EqvJoin01 EqvJoin02 EqvJoin03 EqvJoin04 Eqv_CSv1 Eqv_F11ShieldShort.
From BusyCoq Require Eqv_Misc Eqv_Misc_v2 Eqv_R04Short Eqv_SOC23PairsShort Eqv_WordPairs Eqv_v2.
From BusyCoq Require Eqv_v3 Eqv_v4 FARv1_Only_nonhalt138 FARv1_Part01 FARv1_Part02 FARv1_Part03_nonhalt139.
From BusyCoq Require FARv1_Part03_nonhalt151 FARv1_Part04_nonhalt153 FARv2 FARv3 FARv4 FIBv2.
From BusyCoq Require FIBv6 FIBv8 FIBv8Next Fast13 FractalBEC FractalInv.
From BusyCoq Require FractalInv_v2 FractalMisc FractalType0 FractalType1v1_6x2_solved FractalType1v2 FractalType1v3.
From BusyCoq Require FractalType1v4 FractalType1v5 FractalType3 FractalType4 FractalType5v1 FractalType5v2.
From BusyCoq Require FractalType5v4 FractalType7 FractalType7v2 FractalType7v3 HLv1_native HLv2_Part01.
From BusyCoq Require HLv2_Part02 IndBECv1 IndBGAS_Part01 IndBGAS_Part02 IndHaltv1 IndHaltv2.
From BusyCoq Require IndSBCv1 Indv1 Indv3_Part01 Indv3_Part02 Indv3_Part03 Indv3_Part04.
From BusyCoq Require Indv3_Part05 Indv4_Part01 Indv4_Part02 Indv5_Part01 Indv5_Part02 Indv6.
From BusyCoq Require Indv7 Lift23 Lift43 LongAccHaltv1_Part01_tm1 LongAccHaltv1_Part01_tm12_tm14 LongAccHaltv1_Part01_tm17.
From BusyCoq Require LongAccv1_Part01_tm1 LongAccv1_Part02_tm28_tm29 LongAccv1_Part02_tm30 LongAccv1_Short LongLoopv1 LongLoopv2.
From BusyCoq Require LongLoopv3_Short LongLoopv3_TM1 LongLoopv3_TM14_TM15 Loop12 Loop3v2 Loop4Mono.
From BusyCoq Require Loop4Mono_v2 Loop4Mono_v3 Loop4SSv1 Loop4v1 Loop4v2 Loop4v3.
From BusyCoq Require Loop4v4 M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF M_1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_HHH1RE M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.
From BusyCoq Require M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RDHHH.
From BusyCoq Require M_1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RDHHH M_1RB1RE_1LC1LE_1LD1LC_1RB0LD_1RF0RB_HHH0RA NG_v1_Part01 NG_v1_Part02 NG_v1_Part03 NG_v1_Part04.
From BusyCoq Require PR115_119Dispatch PR130_138_NestedBouncer PR136Radix PR47Shared PR54Anchor PR70Mapped.
From BusyCoq Require PR96_104Shared PR_BEC PR_BellLike PR_ChaoticAckBell PR_LongTranslatedCycler PR_SOBC_v2.
From BusyCoq Require PR_SOC PR_SOMDC_Class1 PR_Sk1Class1 QuadraticMess30 RGRv1 RGRv3.
From BusyCoq Require RRBAHaltv1_Part03_tm41 RRBAHaltv1_Part03_tm62 RRBAHaltv1_Short RRBAv1_Part01 RRBAv1_Part02 RRBAv2.
From BusyCoq Require RRBAv3 RRBAv4 RRBAv5 RRBAv9 RWLAccHaltv1 RWLAccHaltv2_First.
From BusyCoq Require RWLAccHaltv2_Last RWLAccHaltv3_Only_tm769 RWLAccHaltv3_Part01 RWLAccHaltv3_Part02 RWLAccHaltv3_Part03 RWLAccHaltv3_Part04.
From BusyCoq Require RWLAccHaltv3_Part05 RWLAccHaltv3_Part07 RWLAccHaltv4_Part01 RWLAccHaltv4_Part02 RWLAccHaltv5 RWLAccHaltv6.
From BusyCoq Require RWLAccHaltv7_Part01_tm3 RWLAccHaltv7_Part01_tm43 RWLAccHaltv7_Part01_tm9_tm10 RWLAccHaltv8_Part01_tm1 RWLAccHaltv8_Part01_tm13 RWLAccHaltv8_Part01_tm15_tm15.
From BusyCoq Require RWLAccHaltv8_Part01_tm15_tm17 RWLAccHaltv8_Part01_tm18_tm18 RWLAccHaltv8_Part01_tm18_tm20 RWLAccHaltv8_Part01_tm7 RWLAccHaltv8_Part02_tm26 RWLAccHaltv8_Part02_tm27.
From BusyCoq Require RWLAccHaltv8_Part02_tm29 RWLAccHaltv9_Part02_tm28 RWLAcc_v1 RWLAcc_v2_Part01 RWL_mod_v2 RWL_mod_v3.
From BusyCoq Require RWL_mod_v4 RWL_mod_v5_First RWL_mod_v5_Part03 RWL_mod_v5_Part04 RWL_mod_v5_Part05 S18.
From BusyCoq Require S2M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LE SBCv11 SBCv12 SBCv13 SBCv1_6x2_solved SBCv2.
From BusyCoq Require SBCv2_6x2_solved SBCv3 SBCv4 SBCv5 SBCv6 SBCv7.
From BusyCoq Require SBCv8 SOBCv2 SOBCv3 SOBCv5 SOBCv7 SOBCv8.
From BusyCoq Require SOBLv1 SOC23_Halt165 SOC43_Halt13 SOC5255Group SOC8910 SOC93.
From BusyCoq Require SOCMisc SOCSS SOCSSv2 SOCSSv3 SOCSSv4 SOC_2_2.
From BusyCoq Require SOC_2_3_v1 SOC_2_3_v2 SOC_2_3_v3 SOC_2_3_v4 SOC_2_3_v5 SOC_2_4_v3.
From BusyCoq Require SOC_2_4_v4 SOC_2_4_v5 SOC_2_4_v6 SOC_2_4_v8 SOC_2_5_v1_First SOC_2_5_v1_Last.
From BusyCoq Require SOC_2_5_v2 SOC_3_3_v1 SOC_3_3_v2 SOC_3_3_v3 SOC_3_3_v4 SOC_3_3_v5.
From BusyCoq Require SOC_4_3_v1 SOC_4_4_v2 SOC_Long49b SOCv1_6x2_solved SOCv2_6x2_solved SOMDC_Class1.
From BusyCoq Require SOMDCv1 SOMDCv2 SOMDCv3 SOMDCv5 SOTCv1 Sk1Class2_v1.
From BusyCoq Require Sk1Class2_v3 Sk1Machines_TM104 Sk1Machines_v2 Sk1_106 Sk1like_TC_v1 Sk1like_TC_v2.
From BusyCoq Require SpaghettiS16FAR SqrBell Stack15 TCv1_Part01 TCv1_Part02 TCv2_Part01.
From BusyCoq Require TCv2_Part05 TetraBell TranslatedBell TranslatedBellv3 TranslatedBellv4 TranslatedBellv5.
From BusyCoq Require TranslatedBellv7 UBRRBAHaltv1 UBRRBAHaltv2.

Local Infix ":::" := S2Core.add (at level 60, right associativity).

Lemma part047
    (k8541 : Known (TM_from_str (List.nth 15 block047 "")))
    (k7485 : Known (TM_from_str (List.nth 97 block052 "")))
    (k1535 : Known (TM_from_str (List.nth 15 block099 "")))
    (k8560 : Known (TM_from_str (List.nth 34 block047 "")))
    (k8603 : Known (TM_from_str (List.nth 77 block047 "")))
    (k5206 : Known (TM_from_str (List.nth 86 block075 "")))
    (k4517 : Known (TM_from_str (List.nth 246 block079 "")))
    (k8710 : Known (TM_from_str (List.nth 184 block047 "")))
    (k8768 : Known (TM_from_str (List.nth 242 block047 "")))
    (k9443 : Known (TM_from_str (List.nth 37 block042 "")))
    (k8819 : Known (TM_from_str (List.nth 293 block047 "")))
    (k13835 : Known (TM_from_str (List.nth 148 block019 "")))
    (k8833 : Known (TM_from_str (List.nth 307 block047 ""))) : Covers (List.map TM_from_str block047).
Proof.
  exact (
    (forever (neg RWL_mod_v4.nonhalt74724)) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM119.eqv) (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1136.eqv (neg RRBAv1_Part01.tm87))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM225.eqv) (neg CPS_LRU_v4.nonhalt67931))) :::
    (forever (neg CTLv1.nonhalt23409)) :::
    (forever (neg CTLv1.nonhalt16568)) :::
    (forever (pass_no EqvJoin03.TM2818.eqv (neg CTLv1.nonhalt16568))) :::
    (forever (pass_no EqvJoin01.TM1062.eqv (neg FARv3.nonhalt209))) :::
    (forever (neg PR_SOBC_v2.TM1.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt75615)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm44)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23435)) :::
    (forever (pass_no Eqv_v2.TM355.eqv (neg IndBGAS_Part01.nonhalt58))) :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))))) eq_refl) :::
    (one (pass Eqv.TM8.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535))))) eq_refl) :::
    k8541 :::
    (forever (pass_no Eqv_Misc.TM31.eqv (neg PR_SOC.TM6.nonhalt))) :::
    (one (pass Eqv_v2.TM374.eqv (pass Eqv_Misc.TM8.eqv (pass Eqv.TM8.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1326.eqv) (pass Eqv_Misc.TM25.eqv (root k8541))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))) eq_refl) :::
    (forever (neg IndBGAS_Part02.nonhalt21)) :::
    (forever (neg PR_SOC.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1703.eqv (neg CTLv2_Part03.nonhalt365))) :::
    (forever (neg IndBGAS_Part02.nonhalt31)) :::
    (forever (neg CPS_LRU_v3.nonhalt56727)) :::
    (forever (neg NG_v1_Part02.nonhalt12842)) :::
    (forever (pass_no Eqv_v2.TM1787.eqv (neg BLECv1.TM14.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt9249)) :::
    (forever (pass_no EqvJoin03.TM2819.eqv (neg CPS_LRU_v4.nonhalt66438))) :::
    (forever (pass_no EqvJoin03.TM2820.eqv (neg CPS_LRU_v4.nonhalt66438))) :::
    (forever (pass_no EqvJoin01.TM577.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4874.eqv) (neg Indv1.nonhalt264)))) :::
    (forever (neg RWL_mod_v4.nonhalt75342)) :::
    (forever (pass_no EqvJoin01.TM484.eqv (neg CTLv1.nonhalt24547))) :::
    (forever (neg NG_v1_Part01.nonhalt12032)) :::
    k8560 :::
    (forever (neg CTLv2_Part08.nonhalt403)) :::
    (forever (pass_no Eqv_v2.TM324.eqv (neg Loop4Mono_v3.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM86.eqv (neg HLv2_Part01.nonhalt42))) :::
    (forever (neg NG_v1_Part01.nonhalt10359)) :::
    (forever (pass_no Eqv.TM30.eqv (neg FARv1_Part01.nonhalt39))) :::
    (forever (neg FARv1_Part01.nonhalt39)) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm239)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12692)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76697)) :::
    (forever (pass_no EqvJoin04.TM4746.eqv (neg RWL_mod_v5_Part03.nonhalt76697))) :::
    (forever (pass_no Eqv_v2.TM2031.eqv (neg SBCv2_6x2_solved.nonhalt182))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2142.eqv) (pass_no EqvJoin03.TM3939.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3938.eqv) (pass_no Eqv_v2.TM2159.eqv (neg SBCv2_6x2_solved.nonhalt182)))))) :::
    (forever (neg FARv1_Part01.nonhalt63)) :::
    (forever (pass_no EqvJoin03.TM2821.eqv (neg NG_v1_Part01.nonhalt11009))) :::
    (forever (pass_no EqvJoin03.TM2822.eqv (neg NG_v1_Part01.nonhalt11009))) :::
    (forever (neg NG_v1_Part01.nonhalt9194)) :::
    (forever (neg Indv1.nonhalt264)) :::
    (forever (pass_no EqvJoin01.TM578.eqv (neg NG_v1_Part01.nonhalt11668))) :::
    (forever (neg NG_v1_Part01.nonhalt11306)) :::
    (forever (neg RWL_mod_v4.nonhalt71363)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2215.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3938.eqv) (pass_no Eqv_v2.TM2159.eqv (neg SBCv2_6x2_solved.nonhalt182))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2823.eqv) (neg RWL_mod_v4.nonhalt75665))) :::
    (forever (neg RWL_mod_v4.nonhalt75665)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75925)) :::
    (forever (pass_no EqvJoin01.TM204.eqv (neg RWL_mod_v5_First.nonhalt76469))) :::
    (one (pass EqvJoin01.TM205.eqv (pass EqvJoin04.TM5040.eqv (at_slot (slot RWLAccHaltv1.tm343)))) eq_refl) :::
    (one (pass EqvJoin01.TM206.eqv (at_slot (slot RWLAccHaltv1.tm343))) eq_refl) :::
    (forever (neg Loop4Mono.TM34.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4088.eqv (neg NG_v1_Part01.nonhalt12218))) :::
    (forever (neg CPS_LRU_v4.nonhalt69092)) :::
    (forever (pass_no EqvJoin01.TM1063.eqv (neg CTLv1.nonhalt19269))) :::
    (forever (neg BGASv2.TM12.nonhalt)) :::
    (forever (neg RRBAv3.tm258)) :::
    (forever (pass_no Eqv_v2.TM383.eqv (neg SBCv2_6x2_solved.nonhalt32))) :::
    (forever (pass_no Eqv_v2.TM2544.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2535.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3637.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))))))))))) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM120.eqv) (pass (@iff_sym _ _ Eqv_v3.TM119.eqv) (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))))))) eq_refl) :::
    (one (pass Eqv.TM9.eqv (root k8541)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt113)) :::
    (forever (neg FARv1_Part01.nonhalt7)) :::
    (forever (neg RWL_mod_v2.nonhalt35375)) :::
    (forever (neg CTLv1.nonhalt18628)) :::
    (forever (pass_no EqvJoin03.TM2824.eqv (neg NG_v1_Part01.nonhalt11216))) :::
    k8603 :::
    (forever (neg NG_v1_Part01.nonhalt11857)) :::
    (forever (pass_no EqvJoin03.TM4089.eqv (neg NG_v1_Part01.nonhalt11857))) :::
    (forever (neg SOCSSv3.TM4.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM205.eqv (neg SOCSSv3.TM3.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM745.eqv (neg SBCv1_6x2_solved.nonhalt125))) :::
    (forever (pass_no Eqv_v2.TM1606.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1860.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125)))) :::
    (forever (neg SBCv5.TM17.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1183.eqv) (pass_no EqvJoin02.TM1434.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125)))))) :::
    (forever (pass_no Eqv_v2.TM280.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM142.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125))))) :::
    (forever (neg NG_v1_Part01.nonhalt11232)) :::
    (forever (pass_no EqvJoin02.TM1705.eqv (neg NG_v1_Part01.nonhalt11232))) :::
    (forever (pass_no Eqv_v2.TM818.eqv (neg M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv5.tm306)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm670)) eq_refl) :::
    (forever (neg CounterFinned.TM4.nonhalt)) :::
    (forever (neg CounterFinned.TM5.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt8270)) :::
    (one (pass Eqv_v3.TM4.eqv (pass (@iff_sym _ _ Eqv_F11ShieldShort.F11Shield.eqv) (root k5206))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_F11ShieldShort.F11Shield.eqv) (root k5206)) eq_refl) :::
    (forever (neg TranslatedBellv3.TM6.nonhalt)) :::
    (forever (neg TCv1_Part01.tm18)) :::
    (forever (pass_no EqvJoin01.TM1356.eqv (neg Indv3_Part02.nonhalt392))) :::
    (forever (pass_no EqvJoin01.TM1220.eqv (neg Indv3_Part05.nonhalt1437))) :::
    (one (pos CubicMess_TM3d.TM3d.halt) eq_refl) :::
    (forever (neg RRBAv2.tm2)) :::
    (forever (neg RRBAv2.tm4)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm40)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4875.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4874.eqv) (neg Indv1.nonhalt264)))) :::
    (forever (pass_no EqvJoin01.TM207.eqv (neg CPS_LRU_v3.nonhalt47669))) :::
    (forever (pass_no Eqv_v2.TM858.eqv (neg IndBGAS_Part01.nonhalt111))) :::
    (one (pass Eqv_v2.TM913.eqv (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1790.eqv (pass Eqv_v3.TM201.eqv (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM93.eqv (pass Eqv_v3.TM123.eqv (pass Eqv_v3.TM124.eqv (pass Eqv_v3.TM125.eqv (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))))))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535)))) eq_refl) :::
    (one (pass Eqv_v2.TM2559.eqv (pass Eqv_v3.TM127.eqv (pass Eqv_v3.TM128.eqv (pass Eqv.TM9.eqv (root k8541))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM121.eqv) (pass (@iff_sym _ _ Eqv_v3.TM120.eqv) (pass (@iff_sym _ _ Eqv_v3.TM119.eqv) (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM542.eqv (pass Eqv.TM81.eqv (pass (@iff_sym _ _ Eqv_v3.TM121.eqv) (pass (@iff_sym _ _ Eqv_v3.TM120.eqv) (pass (@iff_sym _ _ Eqv_v3.TM119.eqv) (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))))))))) eq_refl) :::
    (one (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))))))) eq_refl) :::
    (one (pass Eqv_v3.TM115.eqv (pass Eqv_v3.TM116.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535)))))) eq_refl) :::
    (one (pass Eqv_v2.TM460.eqv (pass Eqv_v3.TM128.eqv (pass Eqv.TM9.eqv (root k8541)))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1706.eqv (neg Indv1.nonhalt3060))) :::
    (forever (pass_no EqvJoin01.TM208.eqv (neg Indv1.nonhalt3060))) :::
    (forever (pass_no EqvJoin01.TM209.eqv (pass_no EqvJoin02.TM1676.eqv (pass_no EqvJoin03.TM4050.eqv (neg NG_v1_Part01.nonhalt12218))))) :::
    (forever (pass_no EqvJoin01.TM210.eqv (pass_no EqvJoin03.TM4050.eqv (neg NG_v1_Part01.nonhalt12218)))) :::
    (forever (pass_no EqvJoin01.TM211.eqv (neg NG_v1_Part02.nonhalt13234))) :::
    (forever (pass_no EqvJoin01.TM212.eqv (neg CPS_LRU_v4.nonhalt61174))) :::
    (forever (neg FractalInv.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM213.eqv (neg NG_v1_Part01.nonhalt9818))) :::
    (forever (pass_no EqvJoin01.TM214.eqv (neg NG_v1_Part02.nonhalt13259))) :::
    (forever (pass_no EqvJoin01.TM215.eqv (neg NG_v1_Part01.nonhalt12024))) :::
    (forever (pass_no EqvJoin01.TM216.eqv (pass_no EqvJoin03.TM4043.eqv (neg NG_v1_Part01.nonhalt12024)))) :::
    (forever (pass_no EqvJoin01.TM217.eqv (pass_no EqvJoin03.TM4046.eqv (neg CTLv2_Part03.nonhalt358)))) :::
    (forever (pass_no EqvJoin01.TM218.eqv (pass_no EqvJoin03.TM4047.eqv (neg CTLv2_Part03.nonhalt358)))) :::
    (forever (pass_no EqvJoin01.TM219.eqv (neg CTLv1.nonhalt16228))) :::
    (forever (pass_no EqvJoin01.TM220.eqv (neg TCv1_Part01.tm318))) :::
    (one (pos SOTCv1.TM3.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM221.eqv (neg CTLv2_Part03.nonhalt365))) :::
    (forever (pass_no Eqv_v2.TM143.eqv (neg HLv2_Part02.nonhalt59))) :::
    (forever (neg HLv2_Part02.nonhalt60)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1587.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1675.eqv) (neg HLv2_Part02.nonhalt59)))) :::
    (forever (neg HLv2_Part02.nonhalt57)) :::
    (forever (neg NG_v1_Part02.nonhalt12777)) :::
    (forever (pass_no EqvJoin03.TM2825.eqv (neg NG_v1_Part02.nonhalt12777))) :::
    (forever (neg CGASv1.nonhalt46)) :::
    (forever (neg NG_v1_Part01.nonhalt9096)) :::
    (forever (neg CPS_LRU_v4.nonhalt69113)) :::
    (forever (neg PR_BellLike.TM2.nonhalt)) :::
    (forever (neg CTLv2_Part08.nonhalt468)) :::
    (forever (neg CGASv1.nonhalt20)) :::
    (forever (pass_no Eqv_v2.TM2429.eqv (neg CGASv1.nonhalt22))) :::
    (forever (pass_no Eqv_v2.TM83.eqv (neg SBCv4.TM8.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2627.eqv) (pass_no EqvJoin02.TM1433.eqv (neg SBCv4.TM8.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM946.eqv (pass_no EqvJoin02.TM1996.eqv (neg SBCv4.TM8.nonhalt)))) :::
    (forever (neg NG_v1_Part01.nonhalt11416)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4500.eqv) (neg RWL_mod_v4.nonhalt75380))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1917.eqv) (neg RWL_mod_v4.nonhalt75394))) :::
    (forever (pass_no EqvJoin03.TM4090.eqv (neg SBCv4.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM895.eqv (neg RWL_mod_v5_First.nonhalt76336))) :::
    (forever (pass_no EqvJoin02.TM1707.eqv (neg RWL_mod_v5_First.nonhalt76467))) :::
    (forever (pass_no EqvJoin02.TM1708.eqv (neg RWL_mod_v5_First.nonhalt76467))) :::
    (forever (neg NG_v1_Part02.nonhalt13010)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76044)) :::
    (forever (pass_no Eqv_v2.TM194.eqv (neg BTCv3.TM12.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1470.eqv (pass_no EqvJoin02.TM2106.eqv (neg RRBAv5.tm904)))) :::
    (forever (pass_no EqvJoin01.TM485.eqv (pass_no EqvJoin02.TM2105.eqv (neg RRBAv5.tm904)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1595.eqv) (pass_no EqvJoin02.TM2107.eqv (neg RRBAv5.tm904)))) :::
    (forever (pass_no Eqv_v2.TM1240.eqv (pass_no EqvJoin02.TM1459.eqv (pass_no EqvJoin02.TM2106.eqv (neg RRBAv5.tm904))))) :::
    (forever (pass_no EqvJoin01.TM486.eqv (neg NG_v1_Part01.nonhalt11835))) :::
    (forever (pass_no EqvJoin01.TM1223.eqv (neg NG_v1_Part03.nonhalt13586))) :::
    (one (pass Eqv_v2.TM679.eqv (pass Eqv_v3.TM110.eqv (root k4517))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1230.eqv (pass_no EqvJoin02.TM2233.eqv (neg NG_v1_Part03.nonhalt13586)))) :::
    (forever (neg Indv3_Part04.nonhalt1170)) :::
    (forever (pass_no Eqv_v2.TM131.eqv (neg IndSBCv1.nonhalt100))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm41)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm10)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77282)) :::
    (forever (neg TCv1_Part01.tm57)) :::
    (one (at_slot (slot RWLAccHaltv1.tm530)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm80)) eq_refl) :::
    (forever (neg CTLv1.nonhalt10491)) :::
    (forever (pass_no EqvJoin01.TM222.eqv (neg NG_v1_Part02.nonhalt13036))) :::
    (forever (neg CTLv1.nonhalt20047)) :::
    (forever (neg NG_v1_Part03.nonhalt13689)) :::
    (forever (neg IndSBCv1.nonhalt100)) :::
    k8710 :::
    (forever (neg RWL_mod_v5_First.nonhalt76507)) :::
    (forever (neg SBCv7.TM14.nonhalt)) :::
    (forever (neg TCv1_Part01.tm244)) :::
    (forever (neg NG_v1_Part03.nonhalt13409)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77244)) :::
    (forever (pass_no EqvJoin03.TM2827.eqv (neg TCv1_Part01.tm244))) :::
    (forever (neg NG_v1_Part03.nonhalt13548)) :::
    (forever (neg NG_v1_Part03.nonhalt13475)) :::
    (forever (neg NG_v1_Part02.nonhalt13343)) :::
    (forever (neg NG_v1_Part03.nonhalt13494)) :::
    (forever (neg NG_v1_Part02.nonhalt13273)) :::
    (forever (pass_no EqvJoin03.TM4091.eqv (neg NG_v1_Part03.nonhalt13409))) :::
    (forever (neg Indv3_Part02.nonhalt602)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2829.eqv) (neg CPS_LRU_v4.nonhalt66533))) :::
    (forever (pass_no EqvJoin03.TM2828.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2826.eqv) (neg Indv3_Part04.nonhalt1170)))) :::
    (forever (neg NG_v1_Part01.nonhalt11807)) :::
    (forever (pass_no EqvJoin01.TM488.eqv (neg NG_v1_Part04.nonhalt13716))) :::
    (forever (pass_no EqvJoin03.TM4092.eqv (neg NG_v1_Part01.nonhalt11807))) :::
    (forever (neg NG_v1_Part02.nonhalt13249)) :::
    (forever (neg CPS_LRU_v4.nonhalt66533)) :::
    (forever (pass_no EqvJoin03.TM4093.eqv (neg NG_v1_Part02.nonhalt13249))) :::
    (forever (pass_no EqvJoin01.TM223.eqv (neg Indv3_Part04.nonhalt1170))) :::
    (forever (neg TCv1_Part01.tm6)) :::
    (forever (pass_no EqvJoin03.TM2830.eqv (pass_no EqvJoin01.TM488.eqv (neg NG_v1_Part04.nonhalt13716)))) :::
    (forever (neg NG_v1_Part03.nonhalt13677)) :::
    (forever (neg BECv10.TM33.nonhalt)) :::
    (forever (neg PR_BEC.TM2.nonhalt)) :::
    (forever (neg IndBECv1.Others.nonhalt7)) :::
    (forever (neg NG_v1_Part02.nonhalt12899)) :::
    (forever (neg SOC_4_4_v2.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM224.eqv (neg CPS_LRU_v4.nonhalt64944))) :::
    (forever (pass_no EqvJoin03.TM2831.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2832.eqv) (neg RWL_mod_v4.nonhalt65911)))) :::
    (forever (neg RWL_mod_v4.nonhalt65911)) :::
    (forever (neg NG_v1_Part03.nonhalt13559)) :::
    (forever (pass_no EqvJoin02.TM1709.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1936.eqv) (neg RWL_mod_v5_Part04.nonhalt77273)))) :::
    (forever (pass_no EqvJoin03.TM4094.eqv (neg SOC_4_4_v2.TM3.nonhalt))) :::
    (forever (neg CTLv1.nonhalt302)) :::
    (forever (neg CPS_LRU_v4.nonhalt67931)) :::
    (forever (neg CTLv1.nonhalt22815)) :::
    (forever (pass_no Eqv_v2.TM2156.eqv (neg Loop4v1.TM59.nonhalt))) :::
    (forever (neg SOCSSv4.TM1.nonhalt)) :::
    (forever (neg RRBAv1_Part02.tm166)) :::
    (forever (pass_no EqvJoin01.TM226.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1995.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1702.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM225.eqv) (neg CPS_LRU_v4.nonhalt67931)))))) :::
    (forever (pass_no EqvJoin01.TM227.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1702.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM225.eqv) (neg CPS_LRU_v4.nonhalt67931))))) :::
    (forever (neg BECv1_6x2_solved.nonhalt22)) :::
    (forever (neg CPS_LRU_v1.nonhalt16061)) :::
    (forever (neg CTLv2_Part09.nonhalt564)) :::
    (forever (neg NG_v1_Part01.nonhalt7140)) :::
    (forever (neg CTLv1.nonhalt18421)) :::
    (forever (neg CTLv1.nonhalt16496)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76783)) :::
    (forever (pass_no Eqv_v2.TM589.eqv (neg SBCv1_6x2_solved.nonhalt64))) :::
    (forever (pass_no Eqv_v2.TM2260.eqv (neg SBCv1_6x2_solved.nonhalt245))) :::
    (forever (pass_no Eqv_v3.TM227.eqv (neg FARv1_Part01.nonhalt113))) :::
    (forever (neg CPS_LRU_v4.nonhalt63363)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4976.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no EqvJoin03.TM2833.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4976.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    k8768 :::
    (forever (neg CPS_LRU_v4.nonhalt66952)) :::
    (forever (pass_no EqvJoin03.TM4095.eqv (neg RRBAv3.tm258))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))))) :::
    (forever (neg SOCv2_6x2_solved.nonhalt0)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4603.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM4168.eqv) (pass_no EqvJoin04.TM4605.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm138)) eq_refl) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm3)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76468)) :::
    (forever (neg LongLoopv2.TM22.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM257.eqv (neg SpaghettiS16FAR.SpaghettiS16.nonhalt))) :::
    (forever (neg SpaghettiS16FAR.SpaghettiS16.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM255.eqv (pass_no Eqv_v3.TM256.eqv (pass_no Eqv_v3.TM257.eqv (neg SpaghettiS16FAR.SpaghettiS16.nonhalt))))) :::
    (forever (neg TCv2_Part01.tm2)) :::
    (forever (neg BLECv1.TM14.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76781)) :::
    (one (pass EqvJoin04.TM5026.eqv (at_slot (slot RWLAccHaltv2_First.tm138))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm303)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm728)) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt523)) :::
    (forever (neg NG_v1_Part01.nonhalt11546)) :::
    (forever (pass_no EqvJoin01.TM937.eqv (neg TCv1_Part01.tm286))) :::
    (forever (neg NG_v1_Part01.nonhalt12178)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm19)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9667)) :::
    (forever (neg CPS_LRU_v3.nonhalt52341)) :::
    (forever (neg CTLv2_Part08.nonhalt492)) :::
    (forever (neg NG_v1_Part01.nonhalt10163)) :::
    (forever (neg NG_v1_Part01.nonhalt9360)) :::
    (forever (neg CTLv1.nonhalt21314)) :::
    (forever (neg CTLv1.nonhalt23203)) :::
    (forever (neg CPS_LRU_v4.nonhalt69165)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1064.eqv) (pass_no EqvJoin01.TM604.eqv (neg NG_v1_Part01.nonhalt11614)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm793)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4553.eqv (neg SOC_3_3_v1.tm40))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM85.eqv) (pass_no EqvJoin03.TM3654.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125)))))) :::
    (forever (pass_no Eqv_v2.TM1452.eqv (pass_no EqvJoin02.TM1663.eqv (pass_no EqvJoin03.TM3654.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125))))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76452)) :::
    (forever (neg CTLv1.nonhalt24559)) :::
    (forever (neg CTLv1.nonhalt11163)) :::
    (forever (pass_no EqvJoin03.TM2834.eqv (neg CTLv1.nonhalt11163))) :::
    (one (pass Eqv_v2.TM703.eqv (at_slot (slot RWLAccHaltv8_Part02_tm26.tm26))) eq_refl) :::
    (one (pass Eqv_v2.TM963.eqv (root k9443)) eq_refl) :::
    (forever (neg CTLv1.nonhalt22683)) :::
    (forever (pass_no EqvJoin03.TM2835.eqv (neg CPS_LRU_v4.nonhalt66813))) :::
    (forever (neg BGASv2.TM10.nonhalt)) :::
    (forever (neg BGASv2.TM28.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2168.eqv (neg HLv2_Part01.nonhalt32))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76686)) :::
    (forever (pass_no EqvJoin01.TM228.eqv (neg Indv3_Part04.nonhalt1307))) :::
    (forever (pass_no EqvJoin04.TM4876.eqv (neg Loop4Mono.TM28.nonhalt))) :::
    k8819 :::
    (forever (neg CTLv2_Part08.nonhalt456)) :::
    (forever (neg CTLv2_Part03.nonhalt300)) :::
    (forever (neg CTLv2_Part03.nonhalt304)) :::
    (forever (neg CTLv2_Part08.nonhalt459)) :::
    (forever (pass_no EqvJoin03.TM2836.eqv (neg BGASv2.TM12.nonhalt))) :::
    (forever (neg BGASv2.TM4.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76994)) :::
    (one (pass Eqv_v2.TM769.eqv (root k13835)) eq_refl) :::
    (one (pass Eqv_v3.TM448.eqv (pass Eqv_WordPairs.TM85.eqv (pass (@iff_sym _ _ Eqv_R04Short.R04.eqv) (root k13835)))) eq_refl) :::
    (one (pass Eqv_WordPairs.TM85.eqv (pass (@iff_sym _ _ Eqv_R04Short.R04.eqv) (root k13835))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_R04Short.R04.eqv) (root k13835)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9016)) :::
    (forever (pass_no EqvJoin03.TM4096.eqv (neg NG_v1_Part01.nonhalt11306))) :::
    k8833 :::
    (forever (neg RWL_mod_v4.nonhalt69644)) :::
    (forever (pass_no EqvJoin01.TM489.eqv (neg CTLv2_Part02.nonhalt71))) :::
    (forever (pass_no EqvJoin04.TM4510.eqv (neg CTLv1.nonhalt13477))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77240)) :::
    (forever (neg NG_v1_Part04.nonhalt13734)) :::
    (forever (pass_no EqvJoin01.TM770.eqv (neg RWL_mod_v5_First.nonhalt76113))) :::
    (forever (neg NG_v1_Part04.nonhalt13731)) :::
    (forever (pass_no EqvJoin01.TM490.eqv (neg CTLv2_Part03.nonhalt281))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76241)) :::
    (forever (neg RWL_mod_v4.nonhalt67368)) :::
    (forever (pass_no EqvJoin01.TM229.eqv (neg NG_v1_Part02.nonhalt12900))) :::
    (forever (neg NG_v1_Part01.nonhalt12248)) :::
    (one (pass Eqv_v3.TM474.eqv (pass Eqv_v3.TM475.eqv (pos PR47Shared.TM2.halt))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt73188)) :::
    (forever (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386)))) :::
    (forever (pass_no EqvJoin01.TM898.eqv (pass_no EqvJoin02.TM2238.eqv (neg CPS_LRU_v4.nonhalt67386)))) :::
    (forever (pass_no Eqv_v2.TM586.eqv (pass_no Eqv_v3.TM346.eqv (neg FARv1_Part03_nonhalt139.nonhalt140)))) :::
    (forever (pass_no EqvJoin01.TM899.eqv (pass_no EqvJoin02.TM2557.eqv (neg CPS_LRU_v4.nonhalt67386)))) :::
    (forever (pass_no EqvJoin01.TM900.eqv (pass_no EqvJoin02.TM2558.eqv (neg CPS_LRU_v4.nonhalt67386)))) :::
    (forever (pass_no EqvJoin01.TM976.eqv (neg CPS_LRU_v4.nonhalt67386))) :::
    (forever (pass_no EqvJoin01.TM977.eqv (pass_no EqvJoin02.TM2236.eqv (neg CPS_LRU_v4.nonhalt67386)))) ::: nilC).
Qed.

Lemma part046
    (k8860 : Known (TM_from_str (List.nth 5 block046 "")))
    (k8946 : Known (TM_from_str (List.nth 91 block046 ""))) : Covers (List.map TM_from_str block046).
Proof.
  exact (
    (one (pos QuadraticMess30.TM1.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM370.eqv (neg SBCv1_6x2_solved.nonhalt9))) :::
    (forever (pass_no EqvJoin03.TM4097.eqv (neg SOC_2_3_v2.TM138.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4098.eqv (pass_no EqvJoin04.TM4868.eqv (neg TCv1_Part01.tm38)))) :::
    (forever (neg NG_v1_Part02.nonhalt13012)) :::
    k8860 :::
    (one (at_slot (slot RWLAccHaltv1.tm2831)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm272)) eq_refl) :::
    (one (pass EqvJoin01.TM771.eqv (at_slot (slot RWLAccHaltv1.tm737))) eq_refl) :::
    (forever (neg RRBAv9.tm6)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2838.eqv) (pass_no EqvJoin03.TM2837.eqv (neg RRBAv9.tm6)))) :::
    (forever (pass_no EqvJoin03.TM2837.eqv (neg RRBAv9.tm6))) :::
    (forever (neg FARv4.nonhalt96)) :::
    (forever (neg CTLv1.nonhalt16595)) :::
    (forever (pass_no EqvJoin03.TM2839.eqv (neg RRBAv9.tm6))) :::
    (forever (neg BLv1.TM3.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4545.eqv) (neg CSv1.TM23.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2840.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4545.eqv) (neg CSv1.TM23.nonhalt)))) :::
    (forever (pass_no Eqv.TM109.eqv (pass_no Eqv_CSv1.Class3.TM21_13.eqv (pass_no EqvJoin03.TM2840.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4545.eqv) (neg CSv1.TM23.nonhalt)))))) :::
    (one (pass EqvJoin01.TM1079.eqv (pass EqvJoin03.TM3947.eqv (at_slot (slot RWLAccHaltv5.tm5)))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2841.eqv (neg NG_v1_Part02.nonhalt13012))) :::
    (one (pass EqvJoin03.TM4099.eqv (at_slot (slot RWLAccHaltv1.tm2831))) eq_refl) :::
    (one (pass EqvJoin03.TM2842.eqv (at_slot (slot RWLAccHaltv1.tm272))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm21)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13396)) :::
    (forever (pass_no EqvJoin01.TM579.eqv (neg TCv1_Part01.tm176))) :::
    (forever (pass_no Eqv_v2.TM321.eqv (neg BGASv2.TM24.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM606.eqv (neg BGASv2.TM27.nonhalt))) :::
    (forever (neg IndBGAS_Part02.nonhalt3)) :::
    (forever (pass_no EqvJoin01.TM938.eqv (neg Indv3_Part02.nonhalt566))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm439)) eq_refl) :::
    (one (pass Eqv_v2.TM1271.eqv (pass Eqv_Misc.TM50.eqv (root (one (pass (@iff_sym _ _ Eqv_Misc.TM50.eqv) (pos CCA3.TM1.halt)) eq_refl)))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12993)) :::
    (forever (neg CPS_LRU_v4.nonhalt68063)) :::
    (forever (neg NG_v1_Part01.nonhalt9110)) :::
    (one (pass EqvJoin01.TM1010.eqv (at_slot (slot RWLAccHaltv3_Part01.tm274))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1258.eqv (pass_no EqvJoin01.TM1160.eqv (neg TCv1_Part01.tm55)))) :::
    (one (pass Eqv_Misc.TM50.eqv (root (one (pass (@iff_sym _ _ Eqv_Misc.TM50.eqv) (pos CCA3.TM1.halt)) eq_refl))) eq_refl) :::
    (one (pass EqvJoin01.TM230.eqv (at_slot (slot RWLAccHaltv3_Part02.tm439))) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt563)) :::
    (forever (neg NG_v1_Part02.nonhalt12911)) :::
    (forever (pass_no EqvJoin03.TM2843.eqv (neg NG_v1_Part02.nonhalt12911))) :::
    (forever (pass_no EqvJoin03.TM2844.eqv (neg NG_v1_Part02.nonhalt12911))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt153)) :::
    (forever (pass_no EqvJoin01.TM231.eqv (pass_no EqvJoin04.TM4868.eqv (neg TCv1_Part01.tm38)))) :::
    (forever (pass_no EqvJoin01.TM232.eqv (neg NG_v1_Part01.nonhalt11117))) :::
    (one (pass EqvJoin01.TM233.eqv (pass EqvJoin01.TM1077.eqv (pass EqvJoin03.TM3948.eqv (at_slot (slot RWLAccHaltv5.tm5))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM234.eqv (neg Indv5_Part01.nonhalt28))) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm3)) eq_refl) :::
    (forever (neg CTLv1.nonhalt19309)) :::
    (forever (pass_no EqvJoin03.TM4100.eqv (neg CTLv1.nonhalt19309))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt139)) :::
    (forever (neg CTLv1.nonhalt18194)) :::
    (forever (pass_no EqvJoin03.TM2845.eqv (neg CTLv1.nonhalt18194))) :::
    (forever (pass_no EqvJoin03.TM2846.eqv (neg CPS_LRU_v4.nonhalt68063))) :::
    (one (pass EqvJoin04.TM5192.eqv (at_slot (slot UBRRBAHaltv1.tm20))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10629)) :::
    (forever (pass_no Eqv_v2.TM582.eqv (neg HLv2_Part02.nonhalt66))) :::
    (forever (neg CPS_LRU_v2.nonhalt38650)) :::
    (forever (pass_no EqvJoin04.TM4521.eqv (neg RWL_mod_v5_First.nonhalt76380))) :::
    (forever (pass_no EqvJoin03.TM4101.eqv (neg SOC_2_4_v3.TM5.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM235.eqv (pass_no EqvJoin01.TM490.eqv (neg CTLv2_Part03.nonhalt281)))) :::
    (forever (pass_no Eqv_v2.TM1372.eqv (neg BLECv2.TM4.nonhalt))) :::
    (forever (neg RGRv3.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm173)) eq_refl) :::
    (forever (neg CTLv2_Tail.nonhalt656)) :::
    (forever (neg NG_v1_Part01.nonhalt10380)) :::
    (forever (neg NG_v1_Part01.nonhalt11554)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77253)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1365)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75349)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76948)) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM982.eqv) (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2847.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4663.eqv) (neg SOCv1_6x2_solved.nonhalt223)))) :::
    (forever (pass_no EqvJoin03.TM2848.eqv (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386))))) :::
    (forever (pass_no EqvJoin03.TM2849.eqv (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386))))) :::
    (forever (pass_no EqvJoin03.TM2850.eqv (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386))))) :::
    (forever (pass_no EqvJoin03.TM2851.eqv (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386))))) :::
    (forever (pass_no EqvJoin03.TM2852.eqv (neg RWL_mod_v4.nonhalt73188))) :::
    (forever (pass_no EqvJoin03.TM2853.eqv (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386))))) :::
    (forever (pass_no EqvJoin03.TM2854.eqv (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386))))) :::
    (forever (pass_no EqvJoin02.TM1710.eqv (pass_no EqvJoin03.TM2849.eqv (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386)))))) :::
    (forever (pass_no EqvJoin03.TM2855.eqv (pass_no EqvJoin01.TM897.eqv (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386))))) :::
    (one (pass EqvJoin03.TM2856.eqv (pass (@iff_sym _ _ EqvJoin01.TM982.eqv) (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966))))) eq_refl) :::
    (one (pass EqvJoin04.TM5150.eqv (pass (@iff_sym _ _ EqvJoin01.TM982.eqv) (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966))))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2857.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4663.eqv) (neg SOCv1_6x2_solved.nonhalt223)))) :::
    (forever (neg IndBGAS_Part01.nonhalt116)) :::
    (forever (neg TCv1_Part01.tm263)) :::
    (one (pass EqvJoin03.TM2858.eqv (at_slot (slot RWLAccHaltv3_Part02.tm460))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm351)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2859.eqv (pass_no EqvJoin04.TM4740.eqv (pass_no EqvJoin02.TM1892.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))))) :::
    k8946 :::
    (forever (neg RWL_mod_v4.nonhalt73581)) :::
    (forever (pass_no EqvJoin01.TM1131.eqv (neg NG_v1_Part01.nonhalt11726))) :::
    (one (pass Eqv.TM49.eqv (root k8946)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10707)) :::
    (forever (neg CSv1.TM51.nonhalt)) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt140)) :::
    (forever (pass_no Eqv_v3.TM346.eqv (neg FARv1_Part03_nonhalt139.nonhalt140))) :::
    (forever (pass_no Eqv_v2.TM535.eqv (neg FractalType4.TM5.nonhalt))) :::
    (forever (neg CTLv1.nonhalt18490)) :::
    (one (pass EqvJoin02.TM1930.eqv (at_slot (slot RWLAccHaltv2_First.tm74))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt65438)) :::
    (forever (neg NG_v1_Part01.nonhalt11599)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2536)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1233.eqv) (pass_no EqvJoin01.TM517.eqv (neg CTLv2_Part03.nonhalt171)))) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4492.eqv) (pass (@iff_sym _ _ Eqv_v2.TM319.eqv) (pass EqvJoin03.TM2882.eqv (at_slot (slot RWLAccHaltv2_First.tm46))))) eq_refl) :::
    (one (pos CubicCupHalt_halt25.halt25) eq_refl) :::
    (one (pass EqvJoin03.TM4102.eqv (pos CubicCupHalt_halt25.halt25)) eq_refl) :::
    (one (pass EqvJoin03.TM2860.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94))))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2861.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4642.eqv) (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1715.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM803.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2587.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4750.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5011.eqv) (neg SOCv2_6x2_solved.nonhalt13)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1954.eqv) (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2004.eqv) (neg SOCv2_6x2_solved.nonhalt19))) :::
    (forever (pass_no Eqv_Misc_v2.TM71.eqv (neg SOC_2_5_v2.TM78.nonhalt))) :::
    (forever (neg SOC_2_5_v2.TM78.nonhalt)) :::
    (forever (neg SOC_2_5_v1_First.TM74.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5053.eqv (neg SOC_2_5_v1_First.TM74.nonhalt))) :::
    (forever (neg TCv1_Part01.tm33)) :::
    (one (pos PR136Radix.TM136.halt) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt16)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt271)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt69)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5027.eqv) (neg SOCv2_6x2_solved.nonhalt69))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt155)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt131)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt103)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5028.eqv) (neg SOCv2_6x2_solved.nonhalt103))) :::
    (forever (neg CSv1.TM50.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4103.eqv (neg CSv1.TM50.nonhalt))) :::
    (one (pass EqvJoin02.TM1711.eqv (pass EqvJoin03.TM3986.eqv (pos CubicCupHalt_halt1.halt35))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm647)) eq_refl) :::
    (forever (neg FARv2.nonhalt25)) :::
    (one (at_slot (slot RWLAccHaltv1.tm114)) eq_refl) :::
    (one (pass EqvJoin03.TM2862.eqv (at_slot (slot RWLAccHaltv1.tm114))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm771)) eq_refl) :::
    (one (pos Sk1_106.TM106.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt))) :::
    (forever (neg CSv1.TM17.nonhalt)) :::
    (forever (neg CSv1.TM12.nonhalt)) ::: nilC).
Qed.

Lemma part045
    (k9080 : Known (TM_from_str (List.nth 84 block045 "")))
    (k9151 : Known (TM_from_str (List.nth 155 block045 ""))) : Covers (List.map TM_from_str block045).
Proof.
  exact (
    (forever (neg RRBAv4.tm1790)) :::
    (forever (neg CounterClass4.TM1.nonhalt)) :::
    (forever (pass_no Eqv.TM113.eqv (neg CounterClass4.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM939.eqv (neg NG_v1_Part02.nonhalt12593))) :::
    (forever (pass_no EqvJoin01.TM1206.eqv (neg CTLv1.nonhalt21870))) :::
    (forever (neg CTLv2_Part08.nonhalt464)) :::
    (forever (neg CPS_LRU_v4.nonhalt68655)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75924)) :::
    (forever (pass_no EqvJoin02.TM1712.eqv (neg FractalType3.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM581.eqv (neg TCv1_Part01.tm323))) :::
    (forever (neg Indv3_Part03.nonhalt775)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm25)) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt92)) :::
    (forever (pass_no EqvJoin01.TM491.eqv (neg NG_v1_Part01.nonhalt9713))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77181)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77249)) :::
    (forever (neg NG_v1_Part01.nonhalt9130)) :::
    (forever (neg NG_v1_Part01.nonhalt9283)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1023)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm236)) eq_refl) :::
    (forever (neg CTLv1.nonhalt37966)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm94)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM582.eqv (neg RWL_mod_v5_First.nonhalt76518))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1281.eqv) (pass_no EqvJoin04.TM5166.eqv (pass_no EqvJoin01.TM1288.eqv (pass_no EqvJoin01.TM582.eqv (neg RWL_mod_v5_First.nonhalt76518)))))) :::
    (forever (pass_no EqvJoin02.TM1906.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))) :::
    (forever (pass_no EqvJoin04.TM4599.eqv (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) :::
    (forever (neg SOC_2_5_v2.TM34.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt241)) :::
    (forever (pass_no EqvJoin04.TM5128.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))))) :::
    (forever (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (forever (pass_no Eqv_v2.TM2094.eqv (pass_no EqvJoin03.TM3187.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))))) :::
    (forever (pass_no EqvJoin04.TM4749.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (forever (neg SOC_2_4_v4.TM218.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1955.eqv) (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4636.eqv) (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (pass_no Eqv_v2.TM940.eqv (neg SOC_2_4_v4.TM223.nonhalt))) :::
    (forever (neg SOC_2_4_v4.TM221.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1956.eqv) (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5059.eqv) (neg SOC_2_3_v1.TM78.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1210.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2942.eqv) (pass_no Eqv_v2.TM1293.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5059.eqv) (neg SOC_2_3_v1.TM78.nonhalt)))))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt135)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt37)) :::
    (forever (neg SOCSSv2.TM1.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt171)) :::
    (forever (neg SOCSSv2.TM9.nonhalt)) :::
    (forever (neg SOCSSv2.TM16.nonhalt)) :::
    (forever (neg SOCSSv2.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1713.eqv (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) :::
    (forever (neg SOC_2_5_v1_First.TM24.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4541.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4540.eqv) (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))) :::
    (forever (pass_no Eqv_v2.TM1922.eqv (neg SOC_2_5_v2.TM27.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1367.eqv (neg BLECv3y.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1946.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3397.eqv) (pass_no Eqv_v2.TM91.eqv (neg SOC_3_3_v2.TM103.nonhalt))))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm16)) eq_refl) :::
    (forever (neg SOC_3_3_v2.TM103.nonhalt)) :::
    (forever (neg SOC_3_3_v2.TM35.nonhalt)) :::
    (forever (neg SOC_3_3_v3.TM51.nonhalt)) :::
    (forever (neg SOC_3_3_v3.TM81.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm54)) eq_refl) :::
    (one (pass EqvJoin03.TM2863.eqv (at_slot (slot RRBAHaltv1_Short.tm16))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm321)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1714.eqv (pass_no EqvJoin03.TM2861.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4642.eqv) (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5011.eqv) (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM803.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2587.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (forever (pass_no EqvJoin02.TM1716.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4750.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5011.eqv) (neg SOCv2_6x2_solved.nonhalt13))))) :::
    (forever (pass_no EqvJoin02.TM1717.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1954.eqv) (neg SOCv2_6x2_solved.nonhalt13)))) :::
    (one (pass EqvJoin01.TM1294.eqv (at_slot (slot RWLAccHaltv5.tm29))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm156)) eq_refl) :::
    (one (pass Eqv_v2.TM887.eqv (pos CubicCupHalt_halt25.halt25)) eq_refl) :::
    (one (pass EqvJoin03.TM4104.eqv (pos CubicCupHalt_halt25.halt25)) eq_refl) :::
    (forever (neg CSv1.TM20.nonhalt)) :::
    (forever (neg CSv1.TM4.nonhalt)) :::
    (one (pass EqvJoin03.TM2864.eqv (at_slot (slot RWLAccHaltv1.tm156))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2325.eqv) (pass EqvJoin03.TM4102.eqv (pos CubicCupHalt_halt25.halt25))) eq_refl) :::
    (one (pass EqvJoin03.TM4105.eqv (pos CubicCupHalt_halt25.halt25)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm154)) eq_refl) :::
    (one (pass EqvJoin03.TM2865.eqv (at_slot (slot RWLAccHaltv6.tm154))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm119)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2868.eqv) (at_slot (slot RWLAccHaltv2_First.tm113))) eq_refl) :::
    (one (pass EqvJoin03.TM2866.eqv (at_slot (slot RWLAccHaltv2_First.tm119))) eq_refl) :::
    (one (pass EqvJoin03.TM2867.eqv (at_slot (slot RWLAccHaltv2_First.tm119))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm113)) eq_refl) :::
    (one (pass EqvJoin03.TM2869.eqv (at_slot (slot RWLAccHaltv2_First.tm119))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt69068)) :::
    k9080 :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM270.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2081.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2)))))) :::
    (forever (pass_no Eqv_v2.TM2369.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM844.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2079.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))))) :::
    (one (at_slot (slot RWLAccHaltv1.tm690)) eq_refl) :::
    (one (pass EqvJoin03.TM4106.eqv (at_slot (slot RWLAccHaltv1.tm690))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4368.eqv) (pass_no Eqv_v2.TM2164.eqv (neg IndBECv1.Others.nonhalt7)))) :::
    (one (pass EqvJoin03.TM2870.eqv (at_slot (slot RWLAccHaltv5.tm321))) eq_refl) :::
    (forever (neg CTLv1.nonhalt18661)) :::
    (forever (neg FARv1_Part01.nonhalt101)) :::
    (forever (neg CPS_LRU_v3.nonhalt48653)) :::
    (forever (neg BECv1_6x2_solved.nonhalt122)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2871.eqv) (neg BECv1_6x2_solved.nonhalt32))) :::
    (forever (neg BECv1_6x2_solved.nonhalt109)) :::
    (forever (neg BECv1_6x2_solved.nonhalt32)) :::
    (forever (neg BECv1_6x2_solved.nonhalt18)) :::
    (forever (neg NG_v1_Part02.nonhalt12677)) :::
    (forever (neg SOC_3_3_v2.TM104.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2503.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4458.eqv) (neg SOC_3_3_v1.tm29)))) :::
    (forever (neg SOC_3_3_v2.TM12.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4522.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5030.eqv) (pass_no EqvJoin04.TM4523.eqv (neg SOC_3_3_v2.TM12.nonhalt))))) :::
    (one (pass Eqv_Misc_v2.TM70.eqv (pos SOC_2_3_v5.TM67.halt)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM63.eqv (neg SOC_2_3_v1.TM74.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2513.eqv) (pass_no EqvJoin03.TM2943.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2942.eqv) (pass_no Eqv_v2.TM1293.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5059.eqv) (neg SOC_2_3_v1.TM78.nonhalt))))))) :::
    (forever (pass_no EqvJoin02.TM1718.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5059.eqv) (neg SOC_2_3_v1.TM78.nonhalt)))) :::
    (one (pos Lift23.TM69.halt) eq_refl) :::
    (one (pos SOC_2_3_v5.TM67.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1181.eqv (pass_no EqvJoin02.TM2104.eqv (neg SOC_2_3_v1.TM74.nonhalt)))) :::
    (one (pass Eqv_v4.TM28.eqv (pos CubicMachines_TM39.TM39.halt)) eq_refl) :::
    (one (pass EqvJoin01.TM492.eqv (at_slot (slot RWLAccHaltv1.tm1473))) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm41.tm72)) eq_refl) :::
    (one (pass Eqv_v2.TM2138.eqv (at_slot (slot RWLAccHaltv2_First.tm119))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM450.eqv) (pass (@iff_sym _ _ EqvJoin03.TM2868.eqv) (at_slot (slot RWLAccHaltv2_First.tm113)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1845.eqv) (pass EqvJoin03.TM2866.eqv (at_slot (slot RWLAccHaltv2_First.tm119)))) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt154)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt166)) :::
    (one (pass EqvJoin01.TM772.eqv (pass (@iff_sym _ _ EqvJoin02.TM1981.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (one (pass EqvJoin03.TM2872.eqv (pass EqvJoin02.TM2039.eqv (pass EqvJoin01.TM891.eqv (pass (@iff_sym _ _ EqvJoin02.TM1980.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))))) eq_refl) :::
    (one (pass EqvJoin01.TM236.eqv (at_slot (slot RWLAccHaltv1.tm647))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm11)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2526.eqv (neg CSv1.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM773.eqv (pass_no Eqv.TM111.eqv (neg CSv1.TM2.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM112.eqv) (pass_no Eqv_v2.TM2526.eqv (neg CSv1.TM2.nonhalt)))) :::
    (one (pass EqvJoin03.TM2873.eqv (at_slot (slot RWLAccHaltv2_First.tm11))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2063.eqv (neg CSv1.TM20.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4107.eqv (pass_no Eqv_v2.TM2063.eqv (neg CSv1.TM20.nonhalt)))) :::
    (one (pass Eqv_v2.TM900.eqv (pass EqvJoin02.TM1711.eqv (pass EqvJoin03.TM3986.eqv (pos CubicCupHalt_halt1.halt35)))) eq_refl) :::
    (one (pass EqvJoin03.TM4108.eqv (pos CubicCupHalt_halt1.halt35)) eq_refl) :::
    (one (pass EqvJoin02.TM1719.eqv (pass EqvJoin03.TM3986.eqv (pos CubicCupHalt_halt1.halt35))) eq_refl) :::
    (one (pos CubicCupHalt_halt1.halt21) eq_refl) :::
    (one (pass EqvJoin03.TM4109.eqv (pos CubicCupHalt_halt1.halt21)) eq_refl) :::
    (forever (neg CSv1.TM14.nonhalt)) :::
    (one (pass EqvJoin03.TM4110.eqv (pos CubicCupHalt_halt1.halt21)) eq_refl) :::
    (forever (neg CTLv1.nonhalt6190)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4948.eqv) (neg RRBAv9.tm15))) :::
    (forever (pass_no EqvJoin04.TM5096.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4948.eqv) (neg RRBAv9.tm15)))) :::
    (one (pass Eqv_v2.TM151.eqv (pos SOBCv5.TM10.halt)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))) :::
    (forever (neg SOC_2_4_v5.TM65.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt67822)) :::
    (forever (neg CPS_LRU_v4.nonhalt67545)) :::
    (forever (neg BECv1_6x2_solved.nonhalt123)) :::
    (forever (neg NG_v1_Part01.nonhalt12144)) :::
    (forever (neg CGASv1.nonhalt40)) :::
    (forever (neg TCv1_Part01.tm267)) :::
    (forever (neg CPS_LRU_v4.nonhalt67251)) :::
    (forever (pass_no EqvJoin04.TM4751.eqv (neg CPS_LRU_v4.nonhalt67251))) :::
    (forever (pass_no Eqv_v2.TM1442.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM923.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1747.eqv) (pass_no Eqv_v3.TM616.eqv (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM13.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM289.eqv) (pass_no Eqv_v3.TM615.eqv (pass_no Eqv_v3.TM616.eqv (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt))))))) :::
    (forever (pass_no Eqv_v3.TM563.eqv (neg FARv1_Part01.nonhalt69))) :::
    k9151 :::
    (forever (neg CTLv1.nonhalt24541)) ::: nilC).
Qed.

Lemma part044
    (k9156 : Known (TM_from_str (List.nth 3 block044 "")))
    (k9161 : Known (TM_from_str (List.nth 8 block044 "")))
    (k9173 : Known (TM_from_str (List.nth 20 block044 "")))
    (k9176 : Known (TM_from_str (List.nth 23 block044 "")))
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k9215 : Known (TM_from_str (List.nth 62 block044 ""))) : Covers (List.map TM_from_str block044).
Proof.
  exact (
    (forever (neg IndBECv1.Eat1Digit.nonhalt8)) :::
    (one (pass EqvJoin03.TM2874.eqv (pass (@iff_sym _ _ EqvJoin02.TM2579.eqv) (at_slot (slot RWLAccHaltv7_Part01_tm43.tm43)))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt74625)) :::
    k9156 :::
    (forever (pass_no EqvJoin03.TM4112.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4111.eqv) (neg RWL_mod_v4.nonhalt74625)))) :::
    (forever (neg TCv1_Part01.tm264)) :::
    (one (pass Eqv_v2.TM2449.eqv (pass Eqv_v4.TM12.eqv (root k9156))) eq_refl) :::
    (forever (neg TCv1_Part01.tm60)) :::
    k9161 :::
    (one (pass Eqv_v3.TM353.eqv (root k9156)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1199.eqv) (pass_no EqvJoin03.TM3570.eqv (pass_no EqvJoin01.TM1198.eqv (neg TCv1_Part01.tm264))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1193.eqv) (pass_no EqvJoin03.TM3565.eqv (pass_no EqvJoin01.TM1198.eqv (neg TCv1_Part01.tm264))))) :::
    (forever (neg TCv1_Part01.tm137)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm75)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4113.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4111.eqv) (neg RWL_mod_v4.nonhalt74625)))) :::
    (forever (pass_no Eqv_v2.TM1584.eqv (neg FARv1_Part01.nonhalt9))) :::
    (forever (neg FARv1_Part01.nonhalt115)) :::
    (forever (neg LongLoopv3_TM14_TM15.TM15.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2608.eqv (pass_no Eqv_v3.TM421.eqv (neg LongLoopv3_TM14_TM15.TM15.nonhalt)))) :::
    (one (at_slot (slot IndHaltv1.tm4758)) eq_refl) :::
    k9173 :::
    (one (pass Eqv_v3.TM635.eqv (root k9173)) eq_refl) :::
    (forever (neg CTLv1.nonhalt16786)) :::
    k9176 :::
    (forever (pass_no Eqv_v2.TM457.eqv (neg M_1RB1RE_1LC1LE_1LD1LC_1RB0LD_1RF0RB_HHH0RA.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm535)) eq_refl) :::
    (one (pass EqvJoin02.TM1720.eqv (pass EqvJoin04.TM4860.eqv (at_slot (slot RWLAccHaltv2_First.tm46)))) eq_refl) :::
    (one (pass EqvJoin02.TM1721.eqv (pass EqvJoin02.TM1974.eqv (at_slot (slot RWLAccHaltv2_First.tm46)))) eq_refl) :::
    (one (pass Eqv_v2.TM892.eqv (pass Eqv_v3.TM450.eqv (root k9151))) eq_refl) :::
    (one (pass Eqv_v3.TM606.eqv (pass Eqv_v2.TM892.eqv (pass Eqv_v3.TM450.eqv (root k9151)))) eq_refl) :::
    (forever (neg BTCv3.TM14.nonhalt)) :::
    (forever (pass_no Eqv_Misc.TM65.eqv (neg PR54Anchor.TM2.nonhalt))) :::
    (forever (neg PR54Anchor.TM2.nonhalt)) :::
    (forever (neg CSv1.TM53.nonhalt)) :::
    (forever (neg CSv1.TM52.nonhalt)) :::
    (forever (neg CTLv2_Part02.nonhalt54)) :::
    (forever (pass_no EqvJoin03.TM2875.eqv (neg RWL_mod_v5_Part03.nonhalt76968))) :::
    (forever (neg SBCv3.TM128.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt85)) :::
    (forever (pass_no EqvJoin03.TM4114.eqv (neg SBCv3.TM128.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2410)) eq_refl) :::
    (one (pos SOBCv5.TM19.halt) eq_refl) :::
    (one (pass Eqv_v2.TM993.eqv (at_slot (slot RWLAccHaltv2_First.tm29))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1801)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2606)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4115.eqv (neg Loop4v3.TM43.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2623)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4116.eqv (neg Loop4v3.TM43.nonhalt))) :::
    (forever (neg Loop4v3.TM34.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1722.eqv (neg Loop4v3.TM43.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1723.eqv (neg Loop4v3.TM43.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2017.eqv (neg CGASv1.nonhalt20))) :::
    (forever (neg FractalMisc.TM7.nonhalt)) :::
    (forever (neg CubicCapLoop_v2.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4117.eqv (neg CSv1.TM53.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4118.eqv (neg CSv1.TM52.nonhalt))) :::
    (one (pass EqvJoin01.TM237.eqv (at_slot (slot RWLAccHaltv1.tm1850))) eq_refl) :::
    (one (pass EqvJoin01.TM238.eqv (at_slot (slot RWLAccHaltv1.tm745))) eq_refl) :::
    (one (pass EqvJoin01.TM239.eqv (at_slot (slot RWLAccHaltv1.tm389))) eq_refl) :::
    (one (pass EqvJoin01.TM240.eqv (at_slot (slot RWLAccHaltv1.tm2439))) eq_refl) :::
    (one (pass EqvJoin01.TM241.eqv (pass (@iff_sym _ _ EqvJoin02.TM1983.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (forever (neg SOC_3_3_v1.tm51)) :::
    k9215 :::
    (one (pass EqvJoin03.TM2876.eqv (at_slot (slot RWLAccHaltv1.tm659))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1724.eqv (neg NG_v1_Part02.nonhalt13042))) :::
    (forever (neg FARv1_Part01.nonhalt94)) :::
    (forever (neg NG_v1_Part01.nonhalt12130)) :::
    (forever (pass_no Eqv_v2.TM981.eqv (neg Loop4Mono_v2.TM2.nonhalt))) :::
    (forever (neg CTLv2_Part03.nonhalt206)) :::
    (forever (pass_no Eqv_v2.TM1537.eqv (neg SOMDCv1.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM253.eqv (neg SOMDCv1.TM8.nonhalt))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76966)) :::
    (one (pass EqvJoin03.TM2877.eqv (pass EqvJoin01.TM463.eqv (pass EqvJoin03.TM3717.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283))))) eq_refl) :::
    (one (pass EqvJoin03.TM4119.eqv (at_slot (slot RWLAccHaltv2_First.tm33))) eq_refl) :::
    (one (pass EqvJoin02.TM1725.eqv (pos CubicCapHalt_halt24.halt24)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm38)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1092.eqv (neg RWL_mod_v4.nonhalt74724))) :::
    (forever (neg NG_v1_Part02.nonhalt12702)) :::
    (forever (neg CPS_LRU_v4.nonhalt68594)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1790)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm579)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2879.eqv (neg SOC_3_3_v1.tm51))) :::
    (forever (neg TCv1_Part01.tm199)) :::
    (forever (neg FractalType0.TM9.nonhalt)) :::
    (forever (neg FractalType0.TM10.nonhalt)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt168)) :::
    (forever (neg SOC93.TM93.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM578.eqv (neg Loop4Mono_v2.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1726.eqv (neg RWL_mod_v4.nonhalt65532))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm73)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt21)) :::
    (forever (pass_no EqvJoin03.TM4120.eqv (neg IndBECv1.Others.nonhalt20))) :::
    (forever (pass_no EqvJoin03.TM4121.eqv (neg IndBECv1.Others.nonhalt20))) :::
    (forever (pass_no EqvJoin03.TM4122.eqv (neg IndBECv1.Others.nonhalt20))) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt3)) :::
    (forever (neg IndBECv1.Others.nonhalt11)) :::
    (forever (pass_no EqvJoin03.TM4123.eqv (neg IndBECv1.Others.nonhalt11))) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt586)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm215)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM242.eqv (neg NG_v1_Part02.nonhalt12702))) :::
    (forever (pass_no EqvJoin01.TM243.eqv (neg CPS_LRU_v4.nonhalt68594))) :::
    (forever (neg PR54Anchor.TM3.nonhalt)) :::
    (forever (neg PR54Anchor.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1093.eqv (neg RWL_mod_v3.nonhalt58533))) :::
    (forever (pass_no EqvJoin03.TM2880.eqv (pass_no EqvJoin01.TM1093.eqv (neg RWL_mod_v3.nonhalt58533)))) :::
    (forever (neg NG_v1_Part01.nonhalt10626)) :::
    (forever (neg NG_v1_Part01.nonhalt12123)) :::
    (forever (neg FARv4.nonhalt28)) :::
    (forever (pass_no EqvJoin03.TM2881.eqv (neg FARv4.nonhalt28))) :::
    (forever (pass_no EqvJoin03.TM4124.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3626.eqv) (neg FARv4.nonhalt44)))) :::
    (forever (neg NG_v1_Part02.nonhalt12818)) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm7.tm8)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10085)) :::
    (forever (pass_no EqvJoin04.TM4752.eqv (neg NG_v1_Part01.nonhalt10085))) :::
    (forever (pass_no Eqv_v2.TM618.eqv (neg Loop4v1.TM32.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4125.eqv (neg Loop4v3.TM43.nonhalt))) :::
    (forever (neg Loop4v3.TM39.nonhalt)) :::
    (one (pass EqvJoin03.TM2882.eqv (at_slot (slot RWLAccHaltv2_First.tm46))) eq_refl) :::
    (one (pass EqvJoin03.TM2883.eqv (at_slot (slot RWLAccHaltv2_First.tm46))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm95)) eq_refl) :::
    (one (pass EqvJoin03.TM4126.eqv (at_slot (slot RWLAccHaltv2_First.tm95))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4877.eqv (neg NG_v1_Part01.nonhalt11194))) :::
    (forever (pass_no EqvJoin03.TM4127.eqv (pass_no EqvJoin04.TM4877.eqv (neg NG_v1_Part01.nonhalt11194)))) :::
    (forever (neg SOC_2_4_v6.TM101.nonhalt)) ::: nilC).
Qed.

Lemma part043
    (k9287 : Known (TM_from_str (List.nth 10 block043 "")))
    (k9161 : Known (TM_from_str (List.nth 8 block044 "")))
    (k9321 : Known (TM_from_str (List.nth 44 block043 "")))
    (k9323 : Known (TM_from_str (List.nth 46 block043 "")))
    (k15659 : Known (TM_from_str (List.nth 49 block005 ""))) : Covers (List.map TM_from_str block043).
Proof.
  exact (
    (forever (neg NG_v1_Part01.nonhalt12121)) :::
    (one (pass Eqv_v2.TM526.eqv (pos SOBCv5.TM19.halt)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM4128.eqv) (pos SOBCv5.TM13.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM1811.eqv (pos SOBCv5.TM17.halt)) eq_refl) :::
    (one (pos SOBCv5.TM13.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM583.eqv) (pass_no Eqv_v2.TM503.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (pass_no EqvJoin01.TM584.eqv (neg CTLv2_Part02.nonhalt54))) :::
    (forever (pass_no Eqv_v2.TM2543.eqv (pass_no EqvJoin03.TM4095.eqv (neg RRBAv3.tm258)))) :::
    (forever (neg FARv1_Part04_nonhalt153.nonhalt153)) :::
    (forever (neg FARv1_Part01.nonhalt55)) :::
    k9287 :::
    (one (pos TetraBell.TM9.halt) eq_refl) :::
    (forever (neg Indv3_Part03.nonhalt799)) :::
    (forever (neg Indv4_Part01.nonhalt3)) :::
    (forever (neg CTLv2_Part03.nonhalt306)) :::
    (forever (neg SBCv3.TM132.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM494.eqv (neg NG_v1_Part01.nonhalt12073))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2349.eqv) (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1314.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM617.eqv) (pass_no Eqv_v4.TM30.eqv (neg CounterClass1.CounterClass1.TM2.nonhalt))))) :::
    (forever (neg RWL_mod_v4.nonhalt75553)) :::
    (forever (pass_no EqvJoin03.TM2884.eqv (neg RWL_mod_v4.nonhalt75553))) :::
    (forever (neg RWL_mod_v3.nonhalt55953)) :::
    (forever (pass_no EqvJoin04.TM4600.eqv (neg RWL_mod_v3.nonhalt55953))) :::
    (forever (neg NG_v1_Part01.nonhalt11976)) :::
    (one (pos SOBCv5.TM64.halt) eq_refl) :::
    (one (pass Eqv_v2.TM2179.eqv (root k9161)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt9)) :::
    (forever (neg M_1RB1RE_1LC1LE_1LD1LC_1RB0LD_1RF0RB_HHH0RA.nonhalt)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1300.eqv) (pass EqvJoin02.TM1721.eqv (pass EqvJoin02.TM1974.eqv (at_slot (slot RWLAccHaltv2_First.tm46))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1599.eqv (neg SBCv3.TM128.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM421.eqv (neg LongLoopv3_TM14_TM15.TM15.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm528)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm166)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1467)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM962.eqv) (pass (@iff_sym _ _ EqvJoin03.TM4128.eqv) (pos SOBCv5.TM13.halt))) eq_refl) :::
    (forever (neg CTLv2_Part02.nonhalt26)) :::
    (forever (neg NG_v1_Part01.nonhalt12394)) :::
    (one (pos M_1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RDHHH.TM1.halt) eq_refl) :::
    (one (pass Eqv_v3.TM478.eqv (pass Eqv_v3.TM479.eqv (pos M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RDHHH.TM1.halt))) eq_refl) :::
    (one (pass Eqv_v3.TM479.eqv (pos M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RDHHH.TM1.halt)) eq_refl) :::
    (one (pos M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RDHHH.TM1.halt) eq_refl) :::
    (one (pos Fast13.TM13.halt) eq_refl) :::
    (forever (neg CTLv1.nonhalt6194)) :::
    (forever (neg CTLv1.nonhalt2532)) :::
    k9321 :::
    (forever (neg NG_v1_Part02.nonhalt13207)) :::
    k9323 :::
    (forever (pass_no Eqv_v2.TM2495.eqv (neg Loop4v1.TM26.nonhalt))) :::
    (forever (neg SBCv8.TM3.nonhalt)) :::
    (one (pos Bell60.Bell60.halt) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13180)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt35)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5030.eqv) (pass_no EqvJoin04.TM4523.eqv (neg SOC_3_3_v2.TM12.nonhalt)))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm39)) eq_refl) :::
    (forever (neg BlockWords.TM2.nonhalt)) :::
    (one (pass EqvJoin02.TM1727.eqv (pass Eqv_v2.TM993.eqv (at_slot (slot RWLAccHaltv2_First.tm29)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2350.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2434.eqv) (pass_no EqvJoin02.TM1768.eqv (neg SOC_2_2.TM1.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5029.eqv) (neg SOC_2_3_v2.TM57.nonhalt))) :::
    (forever (neg SOC_2_3_v2.TM57.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))) :::
    (forever (pass_no EqvJoin04.TM4754.eqv (neg SOCv1_6x2_solved.nonhalt162))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2220.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1957.eqv) (neg SOCv2_6x2_solved.nonhalt13)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1733.eqv) (pass_no EqvJoin03.TM3605.eqv (neg SOC_2_3_v1.TM211.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM975.eqv (neg SOC_2_2.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM23.eqv (pass_no EqvJoin04.TM4729.eqv (neg SOC_2_3_v1.TM74.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM843.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5029.eqv) (neg SOC_2_3_v2.TM57.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM2885.eqv (pass_no Eqv_v2.TM23.eqv (pass_no EqvJoin04.TM4729.eqv (neg SOC_2_3_v1.TM74.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM107.eqv (pass_no EqvJoin03.TM2990.eqv (neg SOC_2_4_v4.TM223.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM380.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2581.eqv) (pass_no EqvJoin02.TM2580.eqv (neg SOCv2_6x2_solved.nonhalt13))))) :::
    (forever (neg SOC_2_4_v4.TM211.nonhalt)) :::
    (forever (neg SOC_2_4_v4.TM208.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1675.eqv (neg SOC_2_3_v2.TM5.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2491.eqv (neg SOC_2_4_v4.TM206.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1048.eqv (neg SOC_2_3_v1.TM211.nonhalt))) :::
    (forever (neg FARv4.nonhalt93)) :::
    (one (pass EqvJoin01.TM940.eqv (at_slot (slot RRBAHaltv1_Short.tm86))) eq_refl) :::
    (one (pass EqvJoin03.TM2886.eqv (pass EqvJoin01.TM940.eqv (at_slot (slot RRBAHaltv1_Short.tm86)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm239)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12813)) :::
    (forever (neg NG_v1_Part02.nonhalt12527)) :::
    (forever (neg SOC_3_3_v1.tm25)) :::
    (forever (neg SOBCv3.TM19.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4523.eqv (neg SOC_3_3_v2.TM12.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2887.eqv (pass_no Eqv_v2.TM1603.eqv (neg SOC_3_3_v1.tm29)))) :::
    (forever (pass_no Eqv_v2.TM764.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5030.eqv) (pass_no EqvJoin04.TM4523.eqv (neg SOC_3_3_v2.TM12.nonhalt))))) :::
    (forever (pass_no EqvJoin04.TM4524.eqv (neg SOC_3_3_v2.TM104.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1729.eqv (pass_no EqvJoin03.TM4115.eqv (neg Loop4v3.TM43.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM4129.eqv (neg Loop4v3.TM43.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4130.eqv (neg Loop4v3.TM43.nonhalt))) :::
    (forever (neg SBCv6.TM9.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4131.eqv (neg Loop4v3.TM43.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1730.eqv (pass_no EqvJoin03.TM4116.eqv (neg Loop4v3.TM43.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM4132.eqv (neg Loop4v3.TM39.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4133.eqv (neg Loop4v3.TM39.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt11041)) :::
    (one (pass EqvJoin03.TM4134.eqv (at_slot (slot RWLAccHaltv1.tm2335))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv9_Part02_tm28.tm28)) eq_refl) :::
    (one (pass EqvJoin04.TM5189.eqv (at_slot (slot RWLAccHaltv1.tm855))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4135.eqv (pass_no Eqv_v2.TM618.eqv (neg Loop4v1.TM32.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm183)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm184)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt66019)) :::
    (one (pass EqvJoin04.TM4878.eqv (pass Eqv_v2.TM993.eqv (at_slot (slot RWLAccHaltv2_First.tm29)))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76091)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1843)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm147)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm116)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm93)) eq_refl) :::
    (one (pass Eqv_v2.TM512.eqv (pass (@iff_sym _ _ Eqv_v2.TM609.eqv) (pass EqvJoin02.TM2617.eqv (at_slot (slot RRBAHaltv1_Short.tm29))))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4755.eqv (neg SOC_2_4_v3.TM195.nonhalt))) :::
    (one (pass Eqv_v2.TM810.eqv (at_slot (slot RRBAHaltv1_Short.tm29))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2614)) eq_refl) :::
    (forever (neg BLv1.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11478)) :::
    (forever (neg TCv1_Part01.tm152)) :::
    (one (pass EqvJoin03.TM2888.eqv (at_slot (slot RWLAccHaltv2_First.tm93))) eq_refl) :::
    (forever (neg FARv2.nonhalt30)) :::
    (forever (pass_no Eqv_v2.TM1505.eqv (neg FARv2.nonhalt28))) :::
    (forever (pass_no EqvJoin01.TM585.eqv (neg TCv1_Part01.tm39))) :::
    (forever (pass_no EqvJoin02.TM1931.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1890.eqv) (neg BLECv1.TM6.nonhalt)))) :::
    (one (pass Eqv_v2.TM621.eqv (root k15659)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2889.eqv) (pass_no Eqv_v2.TM1050.eqv (pass_no EqvJoin04.TM4682.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62)))))) :::
    (forever (neg SBCv8.TM24.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1050.eqv (pass_no EqvJoin04.TM4682.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62))))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1498.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm622))) eq_refl) :::
    (one (pass Eqv_v2.TM1989.eqv (pass EqvJoin03.TM3822.eqv (at_slot (slot RWLAccHaltv3_Part02.tm622)))) eq_refl) :::
    (one (pass EqvJoin03.TM2890.eqv (pass (@iff_sym _ _ Eqv_v2.TM1498.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm622)))) eq_refl) :::
    (forever (neg CTLv1.nonhalt23807)) :::
    (forever (pass_no Eqv.TM96.eqv (neg FARv1_Part01.nonhalt36))) ::: nilC).
Qed.

Lemma part042
    (k12092 : Known (TM_from_str (List.nth 109 block027 "")))
    (k9419 : Known (TM_from_str (List.nth 13 block042 "")))
    (k9443 : Known (TM_from_str (List.nth 37 block042 "")))
    (k9488 : Known (TM_from_str (List.nth 82 block042 "")))
    (k12409 : Known (TM_from_str (List.nth 149 block025 "")))
    (k16313 : Known (TM_from_str (List.nth 212 block001 "")))
    (k9498 : Known (TM_from_str (List.nth 92 block042 "")))
    (k15835 : Known (TM_from_str (List.nth 114 block003 "")))
    (k9668 : Known (TM_from_str (List.nth 262 block042 "")))
    (k9642 : Known (TM_from_str (List.nth 236 block042 "")))
    (k9643 : Known (TM_from_str (List.nth 237 block042 "")))
    (k9664 : Known (TM_from_str (List.nth 258 block042 "")))
    (k9665 : Known (TM_from_str (List.nth 259 block042 "")))
    (k9666 : Known (TM_from_str (List.nth 260 block042 "")))
    (k1888 : Known (TM_from_str (List.nth 4 block095 "")))
    (k9688 : Known (TM_from_str (List.nth 282 block042 "")))
    (k9671 : Known (TM_from_str (List.nth 265 block042 "")))
    (k9683 : Known (TM_from_str (List.nth 277 block042 "")))
    (k9679 : Known (TM_from_str (List.nth 273 block042 "")))
    (k9680 : Known (TM_from_str (List.nth 274 block042 "")))
    (k9682 : Known (TM_from_str (List.nth 276 block042 "")))
    (k9685 : Known (TM_from_str (List.nth 279 block042 "")))
    (k9686 : Known (TM_from_str (List.nth 280 block042 "")))
    (k9687 : Known (TM_from_str (List.nth 281 block042 ""))) : Covers (List.map TM_from_str block042).
Proof.
  exact (
    (forever (neg SBCv12.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM586.eqv (neg NG_v1_Part01.nonhalt11379))) :::
    (forever (neg RRBAv1_Part01.tm86)) :::
    (forever (neg NG_v1_Part02.nonhalt13023)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1380.eqv) (pass Eqv_v3.TM627.eqv (root k12092))) eq_refl) :::
    (forever (neg CTLv1.nonhalt39394)) :::
    (forever (pass_no EqvJoin04.TM4756.eqv (neg CTLv1.nonhalt39394))) :::
    (forever (pass_no EqvJoin03.TM2891.eqv (neg CTLv1.nonhalt39394))) :::
    (one (at_slot (slot RWLAccHaltv6.tm83)) eq_refl) :::
    (forever (neg Indv6.tm331)) :::
    (one (at_slot (slot RWLAccHaltv6.tm79)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM667.eqv) (pass EqvJoin03.TM3205.eqv (at_slot (slot RWLAccHaltv6.tm39)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM666.eqv) (pass EqvJoin03.TM3204.eqv (at_slot (slot RWLAccHaltv6.tm39)))) eq_refl) :::
    k9419 :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM668.eqv) (pass EqvJoin03.TM3206.eqv (at_slot (slot RWLAccHaltv6.tm39)))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt67905)) :::
    (forever (pass_no EqvJoin01.TM587.eqv (neg RWL_mod_v4.nonhalt69199))) :::
    (forever (neg NG_v1_Part03.nonhalt13693)) :::
    (one (pass EqvJoin01.TM589.eqv (at_slot (slot RWLAccHaltv6.tm39))) eq_refl) :::
    (forever (neg CTLv1.nonhalt24248)) :::
    (forever (pass_no Eqv_v2.TM436.eqv (neg BECv1_6x2_solved.nonhalt20))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM657.eqv) (neg RWL_mod_v4.nonhalt75203))) :::
    (forever (pass_no EqvJoin01.TM590.eqv (neg CTLv1.nonhalt21462))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2892.eqv) (pass_no EqvJoin01.TM592.eqv (neg CTLv1.nonhalt22003)))) :::
    (forever (pass_no Eqv_v2.TM2404.eqv (pass_no Eqv_v3.TM596.eqv (pass_no Eqv_v2.TM2517.eqv (neg CGASv4.TM4.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM396.eqv (neg CGASv4.TM4.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM591.eqv (pass_no EqvJoin02.TM1670.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340))))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1117.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3893.eqv) (at_slot (slot UBRRBAHaltv2.tm76)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM592.eqv (neg CTLv1.nonhalt22003))) :::
    (forever (pass_no EqvJoin01.TM593.eqv (neg NG_v1_Part03.nonhalt13409))) :::
    (forever (pass_no EqvJoin01.TM594.eqv (pass_no EqvJoin01.TM1230.eqv (pass_no EqvJoin02.TM2233.eqv (neg NG_v1_Part03.nonhalt13586))))) :::
    (forever (pass_no EqvJoin01.TM595.eqv (pass_no EqvJoin01.TM1223.eqv (neg NG_v1_Part03.nonhalt13586)))) :::
    (one (pass EqvJoin01.TM596.eqv (at_slot (slot RWLAccHaltv1.tm1041))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM597.eqv (neg CTLv1.nonhalt23670))) :::
    (forever (pass_no EqvJoin01.TM598.eqv (neg CTLv1.nonhalt11163))) :::
    (forever (pass_no EqvJoin01.TM599.eqv (neg RWL_mod_v5_First.nonhalt76452))) :::
    (forever (pass_no EqvJoin01.TM600.eqv (neg CTLv1.nonhalt24559))) :::
    k9443 :::
    (forever (pass_no EqvJoin01.TM601.eqv (pass_no EqvJoin03.TM2834.eqv (neg CTLv1.nonhalt11163)))) :::
    (one (at_slot (slot RWLAccHaltv8_Part02_tm26.tm26)) eq_refl) :::
    (forever (neg CTLv1.nonhalt11998)) :::
    (forever (pass_no Eqv_v2.TM382.eqv (neg RWL_mod_v5_Part04.nonhalt77275))) :::
    (forever (pass_no EqvJoin03.TM2893.eqv (neg CTLv1.nonhalt11998))) :::
    (one (pass Eqv_v2.TM1235.eqv (at_slot (slot RWLAccHaltv8_Part02_tm27.tm27))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM207.eqv (neg IndSBCv1.nonhalt41))) :::
    (forever (neg RRBAv4.tm1595)) :::
    (forever (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1140.eqv (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt))))) :::
    (forever (pass_no Eqv.TM107.eqv (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt))))) :::
    (forever (neg FractalType1v3.TM11.nonhalt)) :::
    (forever (neg SOC_2_3_v2.TM188.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt168)) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM4140.eqv) (at_slot (slot RRBAHaltv1_Short.tm34))) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt123)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm21)) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt82)) :::
    (forever (neg SOC_2_3_v2.TM187.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt249)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt207)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt90)) :::
    (forever (pass_no EqvJoin03.TM2894.eqv (neg SOCv1_6x2_solved.nonhalt90))) :::
    (forever (pass_no EqvJoin03.TM2895.eqv (neg SOCv1_6x2_solved.nonhalt90))) :::
    (forever (pass_no EqvJoin03.TM2896.eqv (neg SOC_2_3_v2.TM187.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2897.eqv (neg SOCv1_6x2_solved.nonhalt249))) :::
    (forever (neg SOC_2_3_v2.TM190.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt153)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt243)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt150)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt256)) :::
    (forever (pass_no EqvJoin03.TM2898.eqv (neg SOCv1_6x2_solved.nonhalt249))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt184)) :::
    (one (pass EqvJoin03.TM4136.eqv (pass (@iff_sym _ _ EqvJoin03.TM4140.eqv) (at_slot (slot RRBAHaltv1_Short.tm34)))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2899.eqv (neg SOCv1_6x2_solved.nonhalt123))) :::
    (one (pass (@iff_sym _ _ Eqv_SOC23PairsShort.SOC23Pairs.eqv_141) (root k9488)) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt186)) :::
    (forever (pass_no EqvJoin03.TM2900.eqv (neg SOC_2_3_v2.TM187.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2901.eqv (neg SOCv1_6x2_solved.nonhalt249))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt192)) :::
    (forever (pass_no EqvJoin03.TM2902.eqv (neg SOCv1_6x2_solved.nonhalt243))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm172)) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt12)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt53)) :::
    k9488 :::
    (forever (neg SOCv1_6x2_solved.nonhalt6)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt260)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt93)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt33)) :::
    (forever (neg FractalInv.TM2.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm441)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_WordPairs.TM93.eqv) (pass (@iff_sym _ _ Eqv_WordPairs.TM94.eqv) (root k12409))) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm14)) eq_refl) :::
    (one (pass Eqv_v3.TM187.eqv (pass Eqv_WordPairs.TM90.eqv (root k16313))) eq_refl) :::
    k9498 :::
    (one (pass (@iff_sym _ _ Eqv_WordPairs.TM94.eqv) (root k12409)) eq_refl) :::
    (one (pass Eqv_v3.TM135.eqv (pass Eqv_WordPairs.TM97.eqv (root k9498))) eq_refl) :::
    (one (pass Eqv_WordPairs.TM97.eqv (root k9498)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm396)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm70)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt65)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm70)) eq_refl) :::
    (one (pass Eqv_WordPairs.TM90.eqv (root k16313)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm246)) eq_refl) :::
    (one (pass EqvJoin02.TM1731.eqv (at_slot (slot RWLAccHaltv3_Part03.tm691))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM435.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt)))) :::
    (one (pass EqvJoin02.TM1732.eqv (pass (@iff_sym _ _ EqvJoin02.TM2579.eqv) (at_slot (slot RWLAccHaltv7_Part01_tm43.tm43)))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM432.eqv (pass_no Eqv_v3.TM433.eqv (pass_no Eqv.TM42.eqv (pass_no Eqv.TM43.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt))))))) :::
    (one (pass EqvJoin02.TM1733.eqv (at_slot (slot RWLAccHaltv3_Part02.tm407))) eq_refl) :::
    (one (pass EqvJoin02.TM1734.eqv (pass EqvJoin02.TM1988.eqv (at_slot (slot RWLAccHaltv3_Part03.tm691)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm540)) eq_refl) :::
    (one (pass EqvJoin03.TM2903.eqv (at_slot (slot RWLAccHaltv3_Part02.tm540))) eq_refl) :::
    (one (pass EqvJoin03.TM2904.eqv (at_slot (slot RWLAccHaltv3_Part02.tm540))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76922)) :::
    (forever (pass_no Eqv_v2.TM970.eqv (neg IndSBCv1.nonhalt58))) :::
    (forever (pass_no Eqv.TM26.eqv (pass_no Eqv.TM27.eqv (neg SOC_2_3_v4.TM87.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4879.eqv) (pass_no Eqv_v2.TM2064.eqv (pass_no EqvJoin03.TM3601.eqv (pass_no Eqv_v2.TM2601.eqv (neg SOC_2_3_v2.TM95.nonhalt)))))) :::
    (one (pos SOC23_Halt165.TM165.halt) eq_refl) :::
    (one (pos SOC8910.TM10.halt) eq_refl) :::
    (forever (pass_no Eqv_v3.TM289.eqv (pass_no Eqv.TM27.eqv (neg SOC_2_3_v4.TM87.nonhalt)))) :::
    (forever (neg SOC_2_3_v4.TM173.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM234.eqv (pass_no Eqv.TM25.eqv (neg SOC_2_3_v4.TM92.nonhalt)))) :::
    (forever (pass_no Eqv.TM25.eqv (neg SOC_2_3_v4.TM92.nonhalt))) :::
    (forever (pass_no Eqv.TM27.eqv (neg SOC_2_3_v4.TM87.nonhalt))) :::
    (forever (neg TCv1_Part01.tm75)) :::
    (one (pass Eqv_v3.TM568.eqv (pos SOC23_Halt165.TM165.halt)) eq_refl) :::
    (forever (neg SOC_2_3_v3.TM146.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM288.eqv (pass_no Eqv_v3.TM289.eqv (pass_no Eqv.TM27.eqv (neg SOC_2_3_v4.TM87.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1026.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3592.eqv) (pass_no Eqv_v2.TM387.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4879.eqv) (pass_no Eqv_v2.TM2064.eqv (pass_no EqvJoin03.TM3601.eqv (pass_no Eqv_v2.TM2601.eqv (neg SOC_2_3_v2.TM95.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM1332.eqv (neg SOC_2_3_v2.TM154.nonhalt))) :::
    (forever (neg SOC_2_3_v4.TM155.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm77)) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM87.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1108.eqv (neg SOC_2_3_v2.TM95.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM650.eqv (neg SOC_3_3_v1.tm20))) :::
    (one (pass Eqv_v3.TM83.eqv (pass Eqv_v3.TM84.eqv (pos SOC_2_3_v4.TM136.halt))) eq_refl) :::
    (forever (neg LongAccv1_Part01_tm1.tm19)) :::
    (forever (pass_no Eqv_v3.TM284.eqv (pass_no Eqv_v3.TM285.eqv (pass_no Eqv_v3.TM286.eqv (neg SOC_2_3_v4.TM92.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM282.eqv (pass_no Eqv_v3.TM283.eqv (pass_no Eqv_v3.TM284.eqv (pass_no Eqv_v3.TM285.eqv (pass_no Eqv_v3.TM286.eqv (neg SOC_2_3_v4.TM92.nonhalt))))))) :::
    (forever (neg SOC_2_3_v4.TM96.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM206.eqv (neg SOC_3_3_v3.TM3.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM64.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2906.eqv) (pass_no EqvJoin03.TM2905.eqv (neg SOC_3_3_v1.tm20))))) :::
    (forever (neg SOC_2_3_v4.TM91.nonhalt)) :::
    (forever (neg SOC_2_3_v4.TM94.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM516.eqv (neg SOC_2_3_v4.TM99.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM45.eqv (neg SOC_2_3_v4.TM108.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM44.eqv (pass_no Eqv_v3.TM45.eqv (neg SOC_2_3_v4.TM108.nonhalt)))) :::
    (forever (neg SOC_2_3_v4.TM108.nonhalt)) :::
    (forever (neg LongAccv1_Part01_tm1.tm8)) :::
    (forever (pass_no EqvJoin03.TM4137.eqv (neg LongAccv1_Part01_tm1.tm8))) :::
    (forever (pass_no Eqv_v3.TM286.eqv (neg SOC_2_3_v4.TM92.nonhalt))) :::
    (forever (neg SOC_2_3_v4.TM92.nonhalt)) :::
    (forever (neg TCv1_Part02.tm362)) :::
    (forever (pass_no Eqv_v3.TM355.eqv (neg SOC_2_3_v4.TM99.nonhalt))) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm12_tm14.tm14)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM285.eqv (pass_no Eqv_v3.TM286.eqv (neg SOC_2_3_v4.TM92.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM283.eqv (pass_no Eqv_v3.TM284.eqv (pass_no Eqv_v3.TM285.eqv (pass_no Eqv_v3.TM286.eqv (neg SOC_2_3_v4.TM92.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM287.eqv (neg SOC_2_3_v4.TM87.nonhalt))) :::
    (one (pass Eqv_v3.TM267.eqv (pos SOC_2_3_v5.TM118.halt)) eq_refl) :::
    (one (pos SOC_2_3_v5.TM118.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2064.eqv (pass_no EqvJoin03.TM3601.eqv (pass_no Eqv_v2.TM2601.eqv (neg SOC_2_3_v2.TM95.nonhalt))))) :::
    (one (pos SOC_2_3_v4.TM136.halt) eq_refl) :::
    (one (pass Eqv_v3.TM84.eqv (pos SOC_2_3_v4.TM136.halt)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2905.eqv (neg SOC_3_3_v1.tm20))) :::
    (forever (pass_no Eqv_v3.TM193.eqv (neg SOCMisc.TM4.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM192.eqv (pass_no Eqv_v3.TM193.eqv (neg SOCMisc.TM4.nonhalt)))) :::
    (forever (neg SOCMisc.TM4.nonhalt)) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm9)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4881.eqv) (pass EqvJoin01.TM1161.eqv (pass EqvJoin02.TM2661.eqv (at_slot (slot RWLAccHaltv3_Part01.tm190))))) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt20)) :::
    (forever (pass_no EqvJoin03.TM2907.eqv (neg IndSBCv1.nonhalt20))) :::
    (forever (neg IndSBCv1.nonhalt19)) :::
    (forever (neg IndSBCv1.nonhalt54)) :::
    (forever (neg PR130_138_NestedBouncer.TM2.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm5)) eq_refl) :::
    (one (pass EqvJoin02.TM1735.eqv (at_slot (slot RWLAccHaltv1.tm642))) eq_refl) :::
    (one (pass EqvJoin02.TM1736.eqv (pass EqvJoin02.TM2716.eqv (at_slot (slot RWLAccHaltv1.tm642)))) eq_refl) :::
    (one (pass EqvJoin02.TM1737.eqv (at_slot (slot RWLAccHaltv1.tm467))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2326.eqv (neg RRBAv4.tm1888))) :::
    (forever (neg M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM602.eqv (neg RWL_mod_v5_First.nonhalt76336))) :::
    (forever (neg NG_v1_Part01.nonhalt10718)) :::
    (forever (neg FARv3.nonhalt220)) :::
    (forever (pass_no EqvJoin03.TM4138.eqv (neg FARv3.nonhalt220))) :::
    (forever (neg NG_v1_Part02.nonhalt12656)) :::
    (forever (pass_no EqvJoin03.TM4139.eqv (neg NG_v1_Part02.nonhalt12656))) :::
    (forever (neg NG_v1_Part04.nonhalt13736)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm499)) eq_refl) :::
    (forever (neg RWL_mod_v2.nonhalt33550)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm43)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11895)) :::
    (forever (neg NG_v1_Part02.nonhalt12706)) :::
    (forever (pass_no Eqv_v2.TM2073.eqv (neg SBCv1_6x2_solved.nonhalt39))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2198)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2454.eqv (neg SBCv1_6x2_solved.nonhalt90))) :::
    (forever (neg CTLv1.nonhalt24799)) :::
    (forever (pass_no EqvJoin03.TM2908.eqv (neg CTLv1.nonhalt24799))) :::
    (forever (neg CTLv1.nonhalt18219)) :::
    (one (pass Eqv_v2.TM406.eqv (root k15835)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt1966)) :::
    (forever (pass_no EqvJoin04.TM5191.eqv (neg NG_v1_Part01.nonhalt1966))) :::
    (forever (pass_no EqvJoin02.TM1738.eqv (neg NG_v1_Part01.nonhalt1966))) :::
    (forever (neg Indv3_Part01.nonhalt295)) :::
    (forever (neg CTLv1.nonhalt24337)) :::
    (forever (neg CTLCertv1.tm228)) :::
    (forever (pass_no EqvJoin03.TM2909.eqv (neg CTLCertv1.tm228))) :::
    (forever (neg Indv3_Part02.nonhalt612)) :::
    (forever (pass_no EqvJoin04.TM5099.eqv (neg RWL_mod_v5_First.nonhalt76105))) :::
    (forever (neg RRBAv5.tm1671)) :::
    (forever (neg FractalType1v3.TM9.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm340)) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm44)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4757.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt)))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm34)) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt204)) :::
    (forever (neg SOC_2_5_v1_First.TM48.nonhalt)) :::
    (forever (neg LongAccv1_Short.tm21)) :::
    (forever (pass_no EqvJoin03.TM4141.eqv (neg SOC_2_5_v1_First.TM48.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4142.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1347.eqv) (pass_no EqvJoin02.TM1613.eqv (pass_no Eqv_v2.TM2090.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt))))))) :::
    (forever (pass_no EqvJoin03.TM2910.eqv (neg SOCv1_6x2_solved.nonhalt204))) :::
    (forever (neg SOC_2_5_v1_First.TM47.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2911.eqv (neg SOC_2_5_v1_First.TM47.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2912.eqv (neg SOCv1_6x2_solved.nonhalt204))) :::
    (forever (neg SOC_2_5_v1_First.TM44.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2913.eqv (neg SOC_2_5_v1_First.TM44.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2914.eqv (neg SOC_2_5_v1_First.TM44.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2915.eqv (neg SOC_2_5_v1_First.TM44.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4144.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt))))) :::
    (forever (neg SOC_2_5_v1_Last.TM50.nonhalt)) :::
    (one (pos SOC_3_3_v5.TM4.halt) eq_refl) :::
    (one (pass EqvJoin03.TM2916.eqv (at_slot (slot RWLAccHaltv3_Part02.tm407))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1012.eqv (neg RWL_mod_v5_Part04.nonhalt77232))) :::
    (forever (pass_no Eqv_v2.TM1398.eqv (neg Sk1like_TC_v1.TM2.nonhalt))) :::
    (one (pass Eqv_v2.TM2407.eqv (pass Eqv_v3.TM60.eqv (pass Eqv.TM2.eqv (root k9668)))) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt49156)) :::
    k9642 :::
    k9643 :::
    (forever (neg PR_Sk1Class1.TM4.nonhalt)) :::
    (one (pass EqvJoin03.TM2918.eqv (at_slot (slot RWLAccHaltv3_Part01.tm340))) eq_refl) :::
    (one (pos CubicMachines_Cubic1718.TM18.halt) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm103)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM232.eqv (neg CounterFinned.TM12.nonhalt))) :::
    (forever (neg CounterFinned.TM12.nonhalt)) :::
    (forever (neg Indv3_Part03.nonhalt946)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm702)) eq_refl) :::
    (one (pass EqvJoin03.TM2919.eqv (at_slot (slot RWLAccHaltv3_Part03.tm702))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1185.eqv (neg NG_v1_Part01.nonhalt10220))) :::
    (forever (neg LongAccv1_Part01_tm1.tm14)) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2920.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (forever (neg TCv1_Part01.tm85)) :::
    (forever (pass_no EqvJoin04.TM4880.eqv (neg TCv1_Part01.tm85))) :::
    (forever (pass_no EqvJoin03.TM2921.eqv (pass_no EqvJoin04.TM4880.eqv (neg TCv1_Part01.tm85)))) :::
    (forever (pass_no Eqv_v2.TM1910.eqv (neg RRBAv1_Part01.tm80))) :::
    (one (pass EqvJoin03.TM2922.eqv (at_slot (slot RWLAccHaltv3_Part01.tm317))) eq_refl) :::
    (one (pass EqvJoin02.TM1739.eqv (pass EqvJoin03.TM2922.eqv (at_slot (slot RWLAccHaltv3_Part01.tm317)))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm27)) eq_refl) :::
    k9664 :::
    k9665 :::
    k9666 :::
    (forever (neg Indv6.tm82)) :::
    k9668 :::
    (one (pass Eqv_v2.TM1018.eqv (root k1888)) eq_refl) :::
    (one (pass Eqv_v3.TM53.eqv (pass Eqv_v3.TM54.eqv (pass Eqv_v3.TM55.eqv (root k9688)))) eq_refl) :::
    k9671 :::
    (forever (neg Sk1like_TC_v1.TM2.nonhalt)) :::
    (one (pass Eqv_v3.TM55.eqv (root k9688)) eq_refl) :::
    (one (pass Eqv_v3.TM56.eqv (root k9683)) eq_refl) :::
    (one (pass Eqv_v3.TM58.eqv (pass Eqv_v3.TM59.eqv (root k9642))) eq_refl) :::
    (one (pass Eqv_v3.TM59.eqv (root k9642)) eq_refl) :::
    (forever (neg Sk1like_TC_v2.TM1.nonhalt)) :::
    (one (pass Eqv.TM2.eqv (root k9668)) eq_refl) :::
    k9679 :::
    k9680 :::
    (one (pass Eqv_v3.TM57.eqv (pass Eqv_v3.TM58.eqv (pass Eqv_v3.TM59.eqv (root k9642)))) eq_refl) :::
    k9682 :::
    k9683 :::
    (one (pass Eqv_v3.TM60.eqv (pass Eqv.TM2.eqv (root k9668))) eq_refl) :::
    k9685 :::
    k9686 :::
    k9687 :::
    k9688 ::: nilC).
Qed.

Lemma part041
    (k9729 : Known (TM_from_str (List.nth 40 block041 "")))
    (k9744 : Known (TM_from_str (List.nth 55 block041 "")))
    (k9759 : Known (TM_from_str (List.nth 70 block041 "")))
    (k9764 : Known (TM_from_str (List.nth 75 block041 "")))
    (k9770 : Known (TM_from_str (List.nth 81 block041 "")))
    (k9776 : Known (TM_from_str (List.nth 87 block041 "")))
    (k9778 : Known (TM_from_str (List.nth 89 block041 "")))
    (k8541 : Known (TM_from_str (List.nth 15 block047 "")))
    (k9986 : Known (TM_from_str (List.nth 297 block041 "")))
    (k9995 : Known (TM_from_str (List.nth 306 block041 "")))
    (k10004 : Known (TM_from_str (List.nth 315 block041 "")))
    (k14714 : Known (TM_from_str (List.nth 4 block013 "")))
    (k10021 : Known (TM_from_str (List.nth 332 block041 "")))
    (k9488 : Known (TM_from_str (List.nth 82 block042 "")))
    (k15835 : Known (TM_from_str (List.nth 114 block003 ""))) : Covers (List.map TM_from_str block041).
Proof.
  exact (
    (forever (neg Indv3_Part03.nonhalt804)) :::
    (forever (neg FractalType0.TM33.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm105)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10842)) :::
    (forever (pass_no Eqv_v2.TM1231.eqv (neg SBCv2_6x2_solved.nonhalt72))) :::
    (forever (neg FractalType0.TM32.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4760.eqv (neg SOCv1_6x2_solved.nonhalt65))) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm6)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM244.eqv (neg NG_v1_Part01.nonhalt10842))) :::
    (forever (pass_no EqvJoin03.TM4145.eqv (neg NG_v1_Part01.nonhalt10842))) :::
    (forever (pass_no Eqv_v2.TM278.eqv (neg IndBECv1.Others.nonhalt4))) :::
    (forever (neg FractalBEC.nonhalt11)) :::
    (forever (neg CPS_LRU_v2.nonhalt25239)) :::
    (one (pass EqvJoin03.TM2929.eqv (at_slot (slot RWLAccHaltv3_Part01.tm64))) eq_refl) :::
    (forever (neg CounterClass1.CounterClass1.TM15.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77077)) :::
    (forever (pass_no EqvJoin03.TM2930.eqv (neg RWL_mod_v5_Part04.nonhalt77077))) :::
    (forever (neg BC.TM4.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77081)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77111)) :::
    (forever (pass_no EqvJoin03.TM2931.eqv (neg RWL_mod_v5_Part04.nonhalt77081))) :::
    (forever (neg BECv10.TM11.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2540.eqv (neg BECv5.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2624.eqv (neg BECv5.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM518.eqv (neg BECv10.TM11.nonhalt))) :::
    (forever (neg BECv1_6x2_solved.nonhalt129)) :::
    (forever (pass_no Eqv_v3.TM85.eqv (neg LongAccv1_Short.tm21))) :::
    (one (pass Eqv_v3.TM468.eqv (pos SOC_3_3_v5.TM4.halt)) eq_refl) :::
    (forever (neg FractalType1v4.TM26.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2932.eqv (neg FractalType1v4.TM26.nonhalt))) :::
    (forever (neg TCv1_Part01.tm86)) :::
    (forever (neg TCv1_Part01.tm56)) :::
    (forever (neg TCv1_Part01.tm144)) :::
    (forever (pass_no EqvJoin01.TM774.eqv (neg TCv1_Part01.tm133))) :::
    (forever (pass_no EqvJoin03.TM2933.eqv (neg TCv1_Part01.tm144))) :::
    (forever (neg IndBECv1.Others.nonhalt13)) :::
    (one (pos TetraBell.TM8.halt) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt69138)) :::
    (forever (neg RWL_mod_v2.nonhalt35775)) :::
    (forever (neg RWL_mod_v2.nonhalt32994)) :::
    k9729 :::
    (forever (neg SOC_3_3_v1.tm34)) :::
    (forever (neg RWL_mod_v2.nonhalt34604)) :::
    (forever (neg FractalMisc.TM11.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1768.eqv (neg IndBECv1.Others.nonhalt23))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM663.eqv) (pass_no EqvJoin02.TM2552.eqv (neg IndBECv1.Others.nonhalt23)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1082.eqv) (pass_no EqvJoin02.TM2553.eqv (neg IndBECv1.Others.nonhalt23)))) :::
    (forever (pass_no Eqv_v2.TM1740.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2024.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4345.eqv) (pass_no Eqv_v2.TM57.eqv (neg SOC_3_3_v1.tm2)))))) :::
    (forever (neg RWL_mod_v4.nonhalt64864)) :::
    (forever (neg RWL_mod_v4.nonhalt64316)) :::
    (forever (neg FractalType0.TM19.nonhalt)) :::
    (forever (neg RWL_mod_v3.nonhalt55711)) :::
    (forever (neg NG_v1_Part01.nonhalt8745)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm24)) eq_refl) :::
    (one (pass EqvJoin03.TM4146.eqv (at_slot (slot RRBAHaltv1_Short.tm24))) eq_refl) :::
    k9744 :::
    (one (pass Eqv_v3.TM409.eqv (pass Eqv_v3.TM410.eqv (root k9744))) eq_refl) :::
    (forever (neg SOC_2_4_v5.TM176.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4962.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))) :::
    (forever (pass_no EqvJoin02.TM1740.eqv (neg SOC_2_4_v5.TM176.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1741.eqv (pass_no EqvJoin04.TM4962.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (neg SOC_2_4_v3.TM55.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM58.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM60.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4963.eqv (neg SOCv1_6x2_solved.nonhalt281))) :::
    (forever (pass_no EqvJoin03.TM2934.eqv (pass_no EqvJoin04.TM4963.eqv (neg SOCv1_6x2_solved.nonhalt281)))) :::
    (forever (neg SOC_2_4_v5.TM47.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2935.eqv (pass_no EqvJoin04.TM4962.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (neg SOC_2_4_v3.TM51.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2936.eqv (neg SOC_2_4_v5.TM47.nonhalt))) :::
    k9759 :::
    (one (at_slot (slot RRBAHaltv1_Short.tm9)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5048.eqv (neg SOC_2_3_v2.TM187.nonhalt))) :::
    (one (pass EqvJoin02.TM1742.eqv (at_slot (slot RRBAHaltv1_Short.tm9))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1743.eqv (pass_no EqvJoin04.TM5048.eqv (neg SOC_2_3_v2.TM187.nonhalt)))) :::
    k9764 :::
    (forever (neg SOC_2_3_v3.TM31.nonhalt)) :::
    (one (pass Eqv_v2.TM2479.eqv (pass Eqv_v3.TM409.eqv (pass Eqv_v3.TM410.eqv (root k9744)))) eq_refl) :::
    (one (pass Eqv_WordPairs.TM89.eqv (root k9764)) eq_refl) :::
    (one (pass Eqv_v3.TM405.eqv (pass Eqv_WordPairs.TM89.eqv (root k9764))) eq_refl) :::
    (one (pass Eqv_v3.TM407.eqv (pass Eqv_v3.TM408.eqv (root k9770))) eq_refl) :::
    k9770 :::
    (forever (neg SOC_2_3_v2.TM25.nonhalt)) :::
    (one (pass EqvJoin03.TM2937.eqv (at_slot (slot RRBAHaltv1_Short.tm9))) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm20)) eq_refl) :::
    (one (pass Eqv_v3.TM410.eqv (root k9744)) eq_refl) :::
    (one (pass Eqv_v3.TM402.eqv (pass Eqv_v3.TM403.eqv (pass Eqv_v3.TM404.eqv (pass Eqv_v3.TM405.eqv (pass Eqv_WordPairs.TM89.eqv (root k9764)))))) eq_refl) :::
    k9776 :::
    (forever (pass_no EqvJoin03.TM2938.eqv (pass_no EqvJoin04.TM5048.eqv (neg SOC_2_3_v2.TM187.nonhalt)))) :::
    k9778 :::
    (one (pass Eqv_SOC23PairsShort.SOC23Pairs.eqv_131 (root k9776)) eq_refl) :::
    (one (pass Eqv_v3.TM406.eqv (root k9759)) eq_refl) :::
    (forever (neg SOC_2_3_v3.TM39.nonhalt)) :::
    (one (pass Eqv_v3.TM408.eqv (root k9770)) eq_refl) :::
    (one (pass Eqv_v3.TM403.eqv (pass Eqv_v3.TM404.eqv (pass Eqv_v3.TM405.eqv (pass Eqv_WordPairs.TM89.eqv (root k9764))))) eq_refl) :::
    (one (pass Eqv_v3.TM404.eqv (pass Eqv_v3.TM405.eqv (pass Eqv_WordPairs.TM89.eqv (root k9764)))) eq_refl) :::
    (forever (neg RWL_mod_v2.nonhalt35558)) :::
    (forever (pass_no EqvJoin03.TM4147.eqv (neg SOBCv3.TM21.nonhalt))) :::
    (forever (neg SOBCv3.TM24.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4148.eqv (neg SOBCv3.TM21.nonhalt))) :::
    (forever (neg SOC_3_3_v1.tm2)) :::
    (forever (pass_no Eqv_v2.TM1803.eqv (pass_no EqvJoin04.TM4926.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4345.eqv) (pass_no Eqv_v2.TM57.eqv (neg SOC_3_3_v1.tm2)))))) :::
    (forever (pass_no Eqv_v2.TM443.eqv (pass_no EqvJoin04.TM4346.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4345.eqv) (pass_no Eqv_v2.TM57.eqv (neg SOC_3_3_v1.tm2)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2024.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4345.eqv) (pass_no Eqv_v2.TM57.eqv (neg SOC_3_3_v1.tm2))))) :::
    (forever (neg CPS_LRU_v4.nonhalt67852)) :::
    (forever (pass_no EqvJoin01.TM603.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2892.eqv) (pass_no EqvJoin01.TM592.eqv (neg CTLv1.nonhalt22003))))) :::
    (forever (pass_no EqvJoin04.TM4761.eqv (pass_no EqvJoin04.TM4966.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm458)) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt321)) :::
    (forever (neg Indv3_Part02.nonhalt618)) :::
    (one (at_slot (slot RWLAccHaltv6.tm150)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm107)) eq_refl) :::
    (forever (neg RRBAv4.tm292)) :::
    (forever (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM507.eqv (pass_no Eqv_v3.TM508.eqv (pass_no Eqv_v3.TM509.eqv (pass_no Eqv_v3.TM510.eqv (neg CounterClass1.CounterClass1.TM14.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1891.eqv (pass_no Eqv_v3.TM398.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1191.eqv (pass_no Eqv_v3.TM509.eqv (pass_no Eqv_v3.TM510.eqv (neg CounterClass1.CounterClass1.TM14.nonhalt))))) :::
    (forever (neg RRBAv4.tm1157)) :::
    (forever (neg RRBAv4.tm1888)) :::
    (forever (pass_no EqvJoin03.TM4149.eqv (neg RRBAv4.tm1888))) :::
    (forever (pass_no EqvJoin02.TM1744.eqv (neg RRBAv4.tm1888))) :::
    (forever (pass_no EqvJoin04.TM4601.eqv (neg RRBAv4.tm1157))) :::
    (forever (neg RRBAv3.tm447)) :::
    (forever (neg Loop3v2.TM30.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM599.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))) :::
    (forever (neg SOC_2_3_v1.TM66.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2939.eqv) (pass_no Eqv_v2.TM1586.eqv (neg SOC_2_3_v1.TM207.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1586.eqv (neg SOC_2_3_v1.TM207.nonhalt))) :::
    (forever (neg TCv1_Part01.tm46)) :::
    (forever (pass_no EqvJoin01.TM901.eqv (neg NG_v1_Part01.nonhalt10839))) :::
    (forever (neg SOC_2_3_v1.TM77.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4175.eqv) (neg CPS_LRU_v4.nonhalt68609))) :::
    (forever (pass_no EqvJoin02.TM1745.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85)))))) :::
    (forever (neg SOC_2_4_v4.TM223.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2940.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85)))))) :::
    (forever (neg SOC_2_4_v4.TM220.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2941.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85)))))) :::
    (forever (pass_no Eqv_v2.TM1538.eqv (neg SOC_2_4_v4.TM222.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2942.eqv) (pass_no Eqv_v2.TM1293.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5059.eqv) (neg SOC_2_3_v1.TM78.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1293.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5059.eqv) (neg SOC_2_3_v1.TM78.nonhalt)))) :::
    (one (pos Lift23.TM70.halt) eq_refl) :::
    (one (pos SOC_2_3_v5.TM68.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2276)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4882.eqv) (pass_no Eqv_v2.TM2338.eqv (pass_no EqvJoin04.TM4862.eqv (neg SOC_2_3_v1.TM58.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM176.eqv (neg SOC_2_3_v1.TM66.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2943.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2942.eqv) (pass_no Eqv_v2.TM1293.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5059.eqv) (neg SOC_2_3_v1.TM78.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1435.eqv) (pass_no EqvJoin02.TM1718.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5059.eqv) (neg SOC_2_3_v1.TM78.nonhalt))))) :::
    (forever (pass_no EqvJoin03.TM4150.eqv (neg SOC_2_3_v1.TM66.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4151.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4882.eqv) (pass_no Eqv_v2.TM2338.eqv (pass_no EqvJoin04.TM4862.eqv (neg SOC_2_3_v1.TM58.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM259.eqv (neg FractalType1v2.nonhalt15))) :::
    (forever (neg RRBAv1_Part01.tm87)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))) eq_refl) :::
    (forever (neg SqrBell.TM2.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1961.eqv) (neg NG_v1_Part01.nonhalt8632))) :::
    (forever (pass_no EqvJoin03.TM2944.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85)))))) :::
    (forever (neg BECv1_6x2_solved.nonhalt48)) :::
    (forever (pass_no EqvJoin04.TM5168.eqv (neg BECv1_6x2_solved.nonhalt0))) :::
    (forever (neg M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13655)) :::
    (forever (neg BECv10.TM40.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt63467)) :::
    (forever (neg NG_v1_Part01.nonhalt11519)) :::
    (forever (pass_no EqvJoin03.TM4152.eqv (neg NG_v1_Part01.nonhalt11519))) :::
    (forever (pass_no EqvJoin01.TM902.eqv (neg NG_v1_Part01.nonhalt9576))) :::
    (forever (neg CTLv1.nonhalt24470)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm165)) eq_refl) :::
    (one (pass EqvJoin03.TM2945.eqv (at_slot (slot RWLAccHaltv2_First.tm165))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2183.eqv (neg BECv1_6x2_solved.nonhalt77))) :::
    (forever (pass_no EqvJoin03.TM2946.eqv (neg BECv1_6x2_solved.nonhalt66))) :::
    (forever (pass_no EqvJoin03.TM4154.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4153.eqv) (pass_no Eqv_v2.TM2183.eqv (neg BECv1_6x2_solved.nonhalt77))))) :::
    (forever (pass_no EqvJoin03.TM2947.eqv (neg BECv1_6x2_solved.nonhalt66))) :::
    (forever (pass_no EqvJoin03.TM4155.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4153.eqv) (pass_no Eqv_v2.TM2183.eqv (neg BECv1_6x2_solved.nonhalt77))))) :::
    (forever (pass_no EqvJoin03.TM2948.eqv (neg BECv1_6x2_solved.nonhalt66))) :::
    (forever (neg CTLv1.nonhalt24399)) :::
    (forever (pass_no EqvJoin03.TM2949.eqv (neg BECv1_6x2_solved.nonhalt66))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm258)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm1)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm308)) eq_refl) :::
    (one (pass EqvJoin03.TM2950.eqv (at_slot (slot RWLAccHaltv3_Part01.tm64))) eq_refl) :::
    (one (pass EqvJoin03.TM2951.eqv (at_slot (slot RWLAccHaltv1.tm1936))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2923.eqv) (pass EqvJoin03.TM2922.eqv (at_slot (slot RWLAccHaltv3_Part01.tm317)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4758.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2924.eqv) (pass EqvJoin03.TM2922.eqv (at_slot (slot RWLAccHaltv3_Part01.tm317)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2925.eqv) (pass EqvJoin03.TM2922.eqv (at_slot (slot RWLAccHaltv3_Part01.tm317)))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2954.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2917.eqv) (neg RWL_mod_v3.nonhalt49156)))) :::
    (forever (neg RWL_mod_v4.nonhalt64338)) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2952.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4758.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2953.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4758.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216)))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm11)) eq_refl) :::
    (one (pass EqvJoin03.TM2955.eqv (at_slot (slot RWLAccHaltv3_Part01.tm64))) eq_refl) :::
    (one (pass EqvJoin03.TM2956.eqv (at_slot (slot RWLAccHaltv1.tm1936))) eq_refl) :::
    (one (pass EqvJoin03.TM2957.eqv (at_slot (slot RWLAccHaltv3_Part02.tm407))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM569.eqv) (pass_no Eqv_v2.TM2101.eqv (neg SBCv5.TM16.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1908.eqv) (pass_no EqvJoin03.TM3305.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1077.eqv) (pass_no EqvJoin03.TM3306.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89)))))) :::
    (forever (pass_no Eqv_v2.TM369.eqv (pass_no Eqv_v3.TM586.eqv (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM303.eqv (neg CounterClass1.CounterClass1.TM4.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM629.eqv (pass_no Eqv_v2.TM2166.eqv (neg CounterClass1.CounterClass1.TM12.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM630.eqv (pass_no Eqv_v2.TM2499.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM43.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM520.eqv (pass_no Eqv.TM52.eqv (neg CounterClass1.CounterClass1.TM14.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM229.eqv (pass_no Eqv_v3.TM507.eqv (pass_no Eqv_v3.TM508.eqv (pass_no Eqv_v3.TM509.eqv (pass_no Eqv_v3.TM510.eqv (neg CounterClass1.CounterClass1.TM14.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM1561.eqv (pass_no Eqv_v4.TM20.eqv (neg CounterClass1.CounterClass1.TM9.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1715.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2512.eqv) (pass_no Eqv_v3.TM587.eqv (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))))) :::
    (forever (neg CounterClass1.CounterClass1.TM1.nonhalt)) :::
    (forever (neg CounterClass1.CounterClass1.TM3.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM31.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))) :::
    (forever (neg CounterClass1.CounterClass1.TM14.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1776.eqv (pass_no Eqv_v3.TM397.eqv (pass_no Eqv_v3.TM398.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM180.eqv (neg FractalType1v2.nonhalt14))) :::
    (forever (pass_no Eqv_v2.TM655.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM105.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM765.eqv) (pass_no Eqv_v3.TM589.eqv (pass_no Eqv_v2.TM1559.eqv (neg CounterClass1.CounterClass1.TM4.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM2166.eqv (neg CounterClass1.CounterClass1.TM12.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2499.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM216.eqv (pass_no Eqv_v3.TM398.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))) :::
    (forever (pass_no Eqv.TM52.eqv (neg CounterClass1.CounterClass1.TM14.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM509.eqv (pass_no Eqv_v3.TM510.eqv (neg CounterClass1.CounterClass1.TM14.nonhalt)))) :::
    (forever (neg CounterClass1.CounterClass1.TM9.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM294.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2124.eqv) (pass_no Eqv_v3.TM588.eqv (pass_no Eqv_v2.TM1818.eqv (pass_no Eqv_v3.TM268.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM2333.eqv (neg CounterClass1.CounterClass1.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM508.eqv (pass_no Eqv_v3.TM509.eqv (pass_no Eqv_v3.TM510.eqv (neg CounterClass1.CounterClass1.TM14.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM377.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM583.eqv) (pass_no Eqv_v2.TM503.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM510.eqv (neg CounterClass1.CounterClass1.TM14.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM712.eqv (pass_no Eqv_v3.TM399.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))) :::
    (forever (neg CTLv1.nonhalt19270)) :::
    (forever (neg SOC_2_4_v3.TM191.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12945)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm3)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2906.eqv) (pass_no EqvJoin03.TM2905.eqv (neg SOC_3_3_v1.tm20)))) :::
    (forever (neg SOC_3_3_v1.tm17)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1177.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2973.eqv) (pass_no EqvJoin03.TM2972.eqv (neg SOC_3_3_v1.tm17))))) :::
    (forever (pass_no Eqv_v2.TM1854.eqv (neg SOC_2_4_v3.TM184.nonhalt))) :::
    (one (pass Eqv_v2.TM1187.eqv (pass (@iff_sym _ _ Eqv_v2.TM609.eqv) (pass EqvJoin02.TM2617.eqv (at_slot (slot RRBAHaltv1_Short.tm29))))) eq_refl) :::
    (forever (neg SOC_2_4_v3.TM187.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM779.eqv) (pass_no EqvJoin03.TM2972.eqv (neg SOC_3_3_v1.tm17)))) :::
    (forever (pass_no EqvJoin04.TM4602.eqv (neg RWL_mod_v4.nonhalt75615))) :::
    (one (pass EqvJoin03.TM2958.eqv (at_slot (slot RWLAccHaltv3_Part02.tm540))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1480.eqv (pass_no Eqv_v3.TM260.eqv (neg SOMDC_Class1.TM0.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1746.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM2553.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2974.eqv) (pass_no EqvJoin03.TM2972.eqv (neg SOC_3_3_v1.tm17)))))) :::
    (forever (neg CTLv1.nonhalt21150)) :::
    (forever (pass_no Eqv.TM104.eqv (pass_no Eqv_v2.TM1101.eqv (neg SOC_4_3_v1.TM9.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2553.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2974.eqv) (pass_no EqvJoin03.TM2972.eqv (neg SOC_3_3_v1.tm17))))) :::
    (one (pass EqvJoin02.TM1747.eqv (at_slot (slot RWLAccHaltv3_Part02.tm371))) eq_refl) :::
    (one (pass EqvJoin02.TM1748.eqv (pass EqvJoin03.TM2903.eqv (at_slot (slot RWLAccHaltv3_Part02.tm540)))) eq_refl) :::
    (one (pass EqvJoin02.TM1749.eqv (pass EqvJoin03.TM2904.eqv (at_slot (slot RWLAccHaltv3_Part02.tm540)))) eq_refl) :::
    (forever (neg Sk1Class2_v3.TM7.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM392.eqv (neg Sk1Class2_v3.TM7.nonhalt))) :::
    (forever (neg Indv3_Part04.nonhalt1249)) :::
    (forever (neg CTLv1.nonhalt16992)) :::
    (one (pass Eqv_v2.TM112.eqv (pass Eqv_v3.TM292.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt)))) eq_refl) :::
    (one (pass Eqv_v3.TM292.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75700)) :::
    (forever (neg FractalType7v2.TM10.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1911.eqv (neg CTLv2_Part09.nonhalt536))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm447)) eq_refl) :::
    (one (pass EqvJoin03.TM4156.eqv (at_slot (slot RWLAccHaltv3_Part02.tm447))) eq_refl) :::
    (one (pass EqvJoin03.TM4157.eqv (at_slot (slot RWLAccHaltv3_Part02.tm447))) eq_refl) :::
    (one (pass EqvJoin03.TM4158.eqv (at_slot (slot RWLAccHaltv3_Part02.tm447))) eq_refl) :::
    (one (pass EqvJoin03.TM4159.eqv (at_slot (slot RWLAccHaltv3_Part02.tm447))) eq_refl) :::
    (one (pass EqvJoin03.TM4160.eqv (at_slot (slot RWLAccHaltv3_Part02.tm447))) eq_refl) :::
    (one (pass EqvJoin03.TM4161.eqv (at_slot (slot RWLAccHaltv3_Part02.tm447))) eq_refl) :::
    (one (pass EqvJoin03.TM4162.eqv (at_slot (slot RWLAccHaltv3_Part02.tm447))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM991.eqv (neg M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.TM1.nonhalt))) :::
    (forever (neg SOCSS.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4964.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))) :::
    (forever (pass_no EqvJoin03.TM4163.eqv (pass_no EqvJoin04.TM4964.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))))) :::
    (forever (neg TranslatedBellv7.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1080.eqv (neg RWL_mod_v5_First.nonhalt76047))) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm17.tm17)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12924)) :::
    (forever (neg BLECv5.TM4.nonhalt)) :::
    (forever (neg SOC_2_3_v1.TM201.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt64135)) :::
    (forever (pass_no Eqv_v3.TM212.eqv (neg SOMDC_Class1.TM41.nonhalt))) :::
    (forever (neg SOMDC_Class1.TM41.nonhalt)) :::
    (forever (neg PR_SOC.TM1.nonhalt)) :::
    (forever (neg CTLv2_Part09.nonhalt521)) :::
    (forever (neg BLECv1.TM13.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt73735)) :::
    (forever (pass_no Eqv_v3.TM88.eqv (pass_no Eqv_v3.TM89.eqv (pass_no Eqv_v3.TM90.eqv (pass_no Eqv_v3.TM91.eqv (neg SOMDC_Class1.TM51.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM89.eqv (pass_no Eqv_v3.TM90.eqv (pass_no Eqv_v3.TM91.eqv (neg SOMDC_Class1.TM51.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM37.eqv (neg LongAccv1_Part02_tm30.tm30))) :::
    (forever (pass_no EqvJoin02.TM1750.eqv (pass_no Eqv_v2.TM1787.eqv (neg BLECv1.TM14.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM2959.eqv (pass_no Eqv_v2.TM1787.eqv (neg BLECv1.TM14.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM91.eqv (neg SOMDC_Class1.TM51.nonhalt))) :::
    (forever (neg CTLv1.nonhalt23316)) :::
    (forever (neg Indv3_Part04.nonhalt994)) :::
    (forever (pass_no EqvJoin01.TM245.eqv (neg CPS_LRU_v4.nonhalt64135))) :::
    (forever (neg RRBAv1_Part01.tm68)) :::
    (forever (pass_no Eqv_v2.TM1054.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1929.eqv) (pass_no EqvJoin03.TM3224.eqv (pass_no Eqv_v2.TM250.eqv (neg RRBAv1_Part01.tm68)))))) :::
    (forever (pass_no EqvJoin02.TM1751.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5149.eqv) (neg NG_v1_Part01.nonhalt8632)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1962.eqv) (neg NG_v1_Part01.nonhalt8632))) :::
    (forever (pass_no EqvJoin02.TM1752.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))))) :::
    (forever (pass_no EqvJoin01.TM495.eqv (neg CTLv1.nonhalt24116))) :::
    (one (pass EqvJoin02.TM1753.eqv (at_slot (slot RWLAccHaltv3_Part05.tm754))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1754.eqv (neg BECv1_6x2_solved.nonhalt13))) :::
    k9986 :::
    (one (pass Eqv_v2.TM419.eqv (root k9995)) eq_refl) :::
    (forever (neg FARv4.nonhalt43)) :::
    (forever (pass_no EqvJoin04.TM5119.eqv (neg FARv4.nonhalt43))) :::
    (forever (neg NG_v1_Part01.nonhalt10282)) :::
    (forever (pass_no EqvJoin02.TM1755.eqv (pass_no EqvJoin03.TM4079.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4153.eqv) (pass_no Eqv_v2.TM2183.eqv (neg BECv1_6x2_solved.nonhalt77)))))) :::
    (forever (pass_no EqvJoin02.TM1756.eqv (pass_no EqvJoin02.TM2786.eqv (neg BECv1_6x2_solved.nonhalt66)))) :::
    (forever (pass_no EqvJoin02.TM1757.eqv (neg RWL_mod_v3.nonhalt59204))) :::
    (forever (pass_no EqvJoin04.TM5141.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))))) :::
    k9995 :::
    (one (pass Eqv_v2.TM1624.eqv (pos SOC43_Halt13.TM10.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM291.eqv (pass Eqv_v3.TM292.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt)))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2960.eqv (neg RWL_mod_v4.nonhalt73735))) :::
    (forever (neg SOMDC_Class1.TM36.nonhalt)) :::
    (forever (neg BECv1_6x2_solved.nonhalt40)) :::
    (forever (neg RWL_mod_v4.nonhalt75722)) :::
    (forever (neg SOMDC_Class1.TM52.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM156.eqv (neg SOMDC_Class1.TM52.nonhalt))) :::
    k10004 :::
    (forever (pass_no EqvJoin03.TM2961.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2762.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4946.eqv) (pass_no EqvJoin04.TM4945.eqv (neg NG_v1_Part01.nonhalt8632)))) :::
    (forever (pass_no Eqv_v3.TM90.eqv (pass_no Eqv_v3.TM91.eqv (neg SOMDC_Class1.TM51.nonhalt)))) :::
    (forever (neg SOMDC_Class1.TM51.nonhalt)) :::
    (forever (neg SOCSS.TM9.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt75306)) :::
    (forever (pass_no EqvJoin03.TM2962.eqv (neg RWL_mod_v4.nonhalt75306))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2963.eqv) (neg RWL_mod_v4.nonhalt68918))) :::
    (forever (neg SOC_3_3_v4.TM3.nonhalt)) :::
    (one (pass Eqv_v2.TM2153.eqv (pass Eqv_v2.TM2695.eqv (root k14714))) eq_refl) :::
    (one (pos SOC43_Halt13.TM10.halt) eq_refl) :::
    (one (pass Eqv_v2.TM918.eqv (pass Eqv_v3.TM291.eqv (pass Eqv_v3.TM292.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt))))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM638.eqv (neg SOC_4_3_v1.TM5.nonhalt))) :::
    (forever (pass_no Eqv.TM103.eqv (pass_no Eqv.TM104.eqv (pass_no Eqv_v2.TM1101.eqv (neg SOC_4_3_v1.TM9.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1101.eqv (neg SOC_4_3_v1.TM9.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm654)) eq_refl) :::
    k10021 :::
    (forever (neg NG_v1_Part02.nonhalt12682)) :::
    (forever (neg IndBECv1.hlin.nonhalt1)) :::
    (forever (neg IndBECv1.hlin.nonhalt6)) :::
    (one (pass EqvJoin02.TM1758.eqv (at_slot (slot RWLAccHaltv3_Part01.tm47))) eq_refl) :::
    (forever (neg SOC_Long49b.SOC20.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt68918)) :::
    (forever (pass_no EqvJoin03.TM2964.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2963.eqv) (neg RWL_mod_v4.nonhalt68918)))) :::
    (forever (neg FractalType5v4.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2965.eqv (neg FractalType5v4.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2966.eqv (neg FractalType5v4.TM1.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4168.eqv) (pass_no EqvJoin04.TM4605.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (pass_no Eqv_v2.TM208.eqv (neg IndBECv1.Others.nonhalt35))) :::
    (forever (pass_no EqvJoin03.TM4164.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4153.eqv) (pass_no Eqv_v2.TM2183.eqv (neg BECv1_6x2_solved.nonhalt77))))) :::
    (forever (pass_no EqvJoin04.TM5031.eqv (neg BECv1_6x2_solved.nonhalt66))) :::
    (forever (pass_no EqvJoin03.TM2967.eqv (neg BECv1_6x2_solved.nonhalt66))) :::
    (forever (pass_no EqvJoin03.TM2968.eqv (neg BECv1_6x2_solved.nonhalt66))) :::
    (forever (pass_no Eqv_v2.TM76.eqv (neg BECv8.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1424.eqv (neg RRBAv4.tm75))) :::
    (one (pass EqvJoin01.TM246.eqv (at_slot (slot RWLAccHaltv3_Part01.tm172))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM772.eqv (neg SOCv1_6x2_solved.nonhalt12))) :::
    (forever (neg SOC_2_3_v2.TM154.nonhalt)) :::
    (forever (neg SOC_2_3_v4.TM99.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM490.eqv (pass_no EqvJoin03.TM2907.eqv (neg IndSBCv1.nonhalt20)))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1056.eqv) (pass (@iff_sym _ _ EqvJoin03.TM4140.eqv) (at_slot (slot RRBAHaltv1_Short.tm34)))) eq_refl) :::
    (one (pass Eqv_v2.TM1983.eqv (at_slot (slot RRBAHaltv1_Short.tm21))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM137.eqv (neg SOC_2_3_v2.TM187.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1943.eqv) (pass_no EqvJoin03.TM2896.eqv (neg SOC_2_3_v2.TM187.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM286.eqv (neg SOC_2_3_v2.TM190.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2531.eqv (neg SOC_2_3_v2.TM188.nonhalt))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2202.eqv) (pass EqvJoin03.TM4136.eqv (pass (@iff_sym _ _ EqvJoin03.TM4140.eqv) (at_slot (slot RRBAHaltv1_Short.tm34))))) eq_refl) :::
    (one (pass Eqv_v2.TM1238.eqv (pass (@iff_sym _ _ Eqv_SOC23PairsShort.SOC23Pairs.eqv_141) (root k9488))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1369.eqv (pass_no EqvJoin03.TM2900.eqv (neg SOC_2_3_v2.TM187.nonhalt)))) :::
    (one (pass EqvJoin01.TM247.eqv (at_slot (slot RWLAccHaltv3_Part01.tm172))) eq_refl) :::
    (one (pass Eqv_v2.TM402.eqv (root k9488)) eq_refl) :::
    (one (pass EqvJoin01.TM248.eqv (at_slot (slot RWLAccHaltv3_Part01.tm246))) eq_refl) :::
    (one (pass EqvJoin01.TM249.eqv (at_slot (slot RWLAccHaltv3_Part02.tm441))) eq_refl) :::
    (one (pass EqvJoin01.TM250.eqv (pass EqvJoin02.TM1733.eqv (at_slot (slot RWLAccHaltv3_Part02.tm407)))) eq_refl) :::
    (one (pass EqvJoin01.TM251.eqv (at_slot (slot RWLAccHaltv3_Part02.tm540))) eq_refl) :::
    (one (pass EqvJoin01.TM252.eqv (pass EqvJoin03.TM2903.eqv (at_slot (slot RWLAccHaltv3_Part02.tm540)))) eq_refl) :::
    (one (pass EqvJoin01.TM253.eqv (pass EqvJoin03.TM2904.eqv (at_slot (slot RWLAccHaltv3_Part02.tm540)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM557.eqv (neg SBCv1_6x2_solved.nonhalt39))) :::
    (forever (pass_no Eqv_v2.TM1086.eqv (neg M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM440.eqv) (pass_no EqvJoin03.TM2909.eqv (neg CTLCertv1.tm228)))) :::
    (forever (pass_no EqvJoin01.TM254.eqv (neg CTLv1.nonhalt24337))) :::
    (one (pass EqvJoin01.TM255.eqv (at_slot (slot RWLAccHaltv1.tm2198))) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt90)) :::
    (forever (pass_no EqvJoin01.TM256.eqv (neg CTLv1.nonhalt24799))) :::
    (forever (pass_no EqvJoin01.TM257.eqv (pass_no EqvJoin03.TM2908.eqv (neg CTLv1.nonhalt24799)))) :::
    (forever (pass_no EqvJoin01.TM258.eqv (neg CTLv1.nonhalt18219))) :::
    (one (pass Eqv_v2.TM791.eqv (root k15835)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM259.eqv (pass_no EqvJoin02.TM1738.eqv (neg NG_v1_Part01.nonhalt1966)))) :::
    (forever (pass_no EqvJoin01.TM260.eqv (pass_no EqvJoin04.TM5191.eqv (neg NG_v1_Part01.nonhalt1966)))) :::
    (forever (pass_no EqvJoin01.TM261.eqv (neg NG_v1_Part01.nonhalt1966))) :::
    (forever (pass_no Eqv_v2.TM2110.eqv (neg FARv1_Part01.nonhalt104))) :::
    (one (pass EqvJoin02.TM1759.eqv (pass EqvJoin02.TM2791.eqv (at_slot (slot RWLAccHaltv3_Part01.tm64)))) eq_refl) :::
    (one (pass EqvJoin02.TM1760.eqv (pass EqvJoin02.TM2792.eqv (at_slot (slot RWLAccHaltv1.tm1936)))) eq_refl) :::
    (forever (neg Indv7.tm96)) :::
    (forever (neg FractalType1v4.TM22.nonhalt)) :::
    (forever (neg FractalType1v4.TM18.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2969.eqv (neg FractalType1v4.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2970.eqv (neg Indv7.tm96))) :::
    (forever (neg FractalType1v4.TM19.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2971.eqv (neg Indv7.tm96))) :::
    (forever (neg RRBAv4.tm718)) ::: nilC).
Qed.

Lemma part040
    (k10225 : Known (TM_from_str (List.nth 139 block040 "")))
    (k10237 : Known (TM_from_str (List.nth 151 block040 "")))
    (k2761 : Known (TM_from_str (List.nth 2 block086 "")))
    (k10289 : Known (TM_from_str (List.nth 203 block040 ""))) : Covers (List.map TM_from_str block040).
Proof.
  exact (
    (forever (pass_no Eqv_v3.TM500.eqv (pass_no Eqv_v3.TM501.eqv (neg SOC_3_3_v5.TM1.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM2972.eqv (neg SOC_3_3_v1.tm17))) :::
    (forever (neg SOCSS.TM25.nonhalt)) :::
    (forever (neg BECv7.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM499.eqv (pass_no Eqv_v3.TM500.eqv (pass_no Eqv_v3.TM501.eqv (neg SOC_3_3_v5.TM1.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM498.eqv (pass_no Eqv_v3.TM499.eqv (pass_no Eqv_v3.TM500.eqv (pass_no Eqv_v3.TM501.eqv (neg SOC_3_3_v5.TM1.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2973.eqv) (pass_no EqvJoin03.TM2972.eqv (neg SOC_3_3_v1.tm17)))) :::
    (forever (pass_no Eqv_v2.TM2424.eqv (neg SOC_3_3_v1.tm17))) :::
    (forever (pass_no EqvJoin04.TM4965.eqv (neg SOC_2_4_v8.TM245.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM240.eqv) (pass_no EqvJoin04.TM4965.eqv (neg SOC_2_4_v8.TM245.nonhalt)))) :::
    (forever (neg SOC_3_3_v5.TM1.nonhalt)) :::
    (forever (neg SOC_2_3_v1.TM217.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1761.eqv (neg SOC_2_3_v1.TM217.nonhalt))) :::
    (forever (neg SOC_2_3_v1.TM194.nonhalt)) :::
    (forever (neg BECv10.TM22.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM99.eqv (neg BECv10.TM22.nonhalt))) :::
    (forever (neg SOC_3_3_v1.tm45)) :::
    (forever (pass_no EqvJoin01.TM1331.eqv (neg Indv3_Part02.nonhalt555))) :::
    (forever (pass_no Eqv_v3.TM239.eqv (pass_no EqvJoin04.TM4965.eqv (neg SOC_2_4_v8.TM245.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4604.eqv (neg CPS_LRU_v4.nonhalt63363))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2736)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2974.eqv) (pass_no EqvJoin03.TM2972.eqv (neg SOC_3_3_v1.tm17)))) :::
    (forever (pass_no Eqv_v2.TM1718.eqv (neg BECv10.TM26.nonhalt))) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt10)) :::
    (forever (neg BECv10.TM30.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt12341)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2113)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2625.eqv (neg BECv10.TM10.nonhalt))) :::
    (forever (neg BLECv2.TM3.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM12.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM2.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM8.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM260.eqv (neg SOMDC_Class1.TM0.nonhalt))) :::
    (forever (neg SOMDC_Class1.TM0.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM259.eqv (neg SOMDC_Class1.TM12.nonhalt))) :::
    (forever (neg PR_SOMDC_Class1.TM7.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1166.eqv (pass_no Eqv_v3.TM567.eqv (pass_no Eqv_v2.TM793.eqv (neg SOMDC_Class1.TM0.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM2556.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM82.eqv) (pass_no Eqv_v3.TM567.eqv (pass_no Eqv_v2.TM793.eqv (neg SOMDC_Class1.TM0.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM258.eqv (pass_no Eqv_v3.TM259.eqv (neg SOMDC_Class1.TM12.nonhalt)))) :::
    (forever (neg LongLoopv2.TM6.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM501.eqv (neg SOC_3_3_v5.TM1.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1630.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1746.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM2553.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2974.eqv) (pass_no EqvJoin03.TM2972.eqv (neg SOC_3_3_v1.tm17))))))) :::
    (forever (neg FARv1_Part01.nonhalt51)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm598)) eq_refl) :::
    (one (pass EqvJoin02.TM1762.eqv (at_slot (slot RWLAccHaltv3_Part03.tm689))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76646)) :::
    (forever (neg NG_v1_Part02.nonhalt12868)) :::
    (forever (neg SOC_2_4_v3.TM72.nonhalt)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt74)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt120)) :::
    (forever (pass_no EqvJoin03.TM4165.eqv (neg SOCv1_6x2_solved.nonhalt120))) :::
    (forever (pass_no EqvJoin03.TM2975.eqv (neg SOC_2_4_v3.TM72.nonhalt))) :::
    (forever (neg SOCSSv2.TM3.nonhalt)) :::
    (forever (neg SOCSSv2.TM10.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM977.eqv (neg SOC_2_5_v1_Last.TM20.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM5032.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))))) :::
    (forever (neg SOC_2_5_v1_First.TM29.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4762.eqv (pass_no EqvJoin04.TM5032.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))))))) :::
    (forever (neg SOC_2_5_v2.TM28.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4166.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4168.eqv) (pass_no EqvJoin04.TM4605.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))))) :::
    (forever (neg SOC_2_5_v1_First.TM23.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1763.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4168.eqv) (pass_no EqvJoin04.TM4605.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm335)) eq_refl) :::
    (one (pos Lift43.TM14.halt) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt209)) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt11)) :::
    (one (pos Lift43.TM2.halt) eq_refl) :::
    (forever (pass_no Eqv_v3.TM389.eqv (pass_no Eqv_v3.TM390.eqv (neg Sk1Class2_v3.TM5.nonhalt)))) :::
    (forever (neg Sk1Class2_v3.TM5.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM390.eqv (neg Sk1Class2_v3.TM5.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM391.eqv (pass_no Eqv_v3.TM392.eqv (neg Sk1Class2_v3.TM7.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1611.eqv (neg Sk1Class2_v3.TM7.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2303.eqv (pass_no Eqv_v3.TM392.eqv (neg Sk1Class2_v3.TM7.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM1765.eqv (pass_no Eqv_v2.TM2454.eqv (neg SBCv1_6x2_solved.nonhalt90)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1657.eqv) (pass_no EqvJoin02.TM1750.eqv (pass_no Eqv_v2.TM1787.eqv (neg BLECv1.TM14.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1416.eqv (pass_no EqvJoin03.TM2959.eqv (pass_no Eqv_v2.TM1787.eqv (neg BLECv1.TM14.nonhalt))))) :::
    (forever (pass_no EqvJoin02.TM1766.eqv (neg RWL_mod_v5_Part03.nonhalt76781))) :::
    (forever (pass_no EqvJoin03.TM2976.eqv (neg RWL_mod_v5_Part03.nonhalt76781))) :::
    (forever (pass_no Eqv_v3.TM48.eqv (neg SOCSSv2.TM10.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2977.eqv (pass_no EqvJoin04.TM5032.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))))))) :::
    (forever (neg SOC_2_4_v5.TM161.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2978.eqv (pass_no EqvJoin04.TM4762.eqv (pass_no EqvJoin04.TM5032.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))))))) :::
    (forever (pass_no EqvJoin03.TM4167.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4168.eqv) (pass_no EqvJoin04.TM4605.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))))) :::
    (forever (pass_no EqvJoin04.TM4605.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))) :::
    (forever (neg SBCv8.TM30.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt50)) :::
    (forever (neg NG_v1_Part03.nonhalt13550)) :::
    (forever (pass_no Eqv_v2.TM1761.eqv (neg IndSBCv1.nonhalt105))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2458)) eq_refl) :::
    (forever (pass_no Eqv.TM97.eqv (neg SOMDC_Class1.TM36.nonhalt))) :::
    (one (pass Eqv_v2.TM515.eqv (pass Eqv_v3.TM86.eqv (pass Eqv_v3.TM87.eqv (at_slot (slot LongAccHaltv1_Part01_tm1.tm4))))) eq_refl) :::
    (forever (neg SOMDC_Class1.TM13.nonhalt)) :::
    (one (pass Eqv_v2.TM2184.eqv (at_slot (slot LongAccHaltv1_Part01_tm1.tm4))) eq_refl) :::
    (forever (neg PR_SOMDC_Class1.TM6.nonhalt)) :::
    (one (pass Eqv_v3.TM87.eqv (at_slot (slot LongAccHaltv1_Part01_tm1.tm4))) eq_refl) :::
    (forever (neg SOC5255Group.TM52.nonhalt)) :::
    (forever (neg BLECv3z.TM16.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part05.nonhalt77294)) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm729)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4759.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (one (pass EqvJoin02.TM1767.eqv (at_slot (slot RWLAccHaltv3_Part01.tm317))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2979.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4759.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216)))))) eq_refl) :::
    (forever (neg FractalType1v4.TM12.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4169.eqv (neg FractalType1v4.TM12.nonhalt))) :::
    (forever (neg FractalType1v4.TM23.nonhalt)) :::
    (forever (neg FractalType1v4.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4170.eqv (neg FractalType1v4.TM8.nonhalt))) :::
    (forever (neg IndBECv1.Others.nonhalt26)) :::
    (forever (pass_no EqvJoin03.TM4171.eqv (neg NG_v1_Part01.nonhalt10282))) :::
    (forever (pass_no EqvJoin01.TM262.eqv (neg NG_v1_Part01.nonhalt10282))) :::
    (forever (pass_no EqvJoin03.TM4172.eqv (neg NG_v1_Part01.nonhalt10282))) :::
    (one (pass EqvJoin03.TM4173.eqv (at_slot (slot RWLAccHaltv3_Part04.tm729))) eq_refl) :::
    (one (pass EqvJoin03.TM4174.eqv (at_slot (slot RWLAccHaltv3_Part04.tm729))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM496.eqv (neg TCv1_Part01.tm9))) :::
    (forever (neg FractalInv.TM8.nonhalt)) :::
    (forever (neg FractalInv.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1240.eqv (neg NG_v1_Part03.nonhalt13575))) :::
    (forever (neg CPS_LRU_v4.nonhalt68609)) :::
    (forever (pass_no EqvJoin01.TM1107.eqv (pass_no EqvJoin03.TM3779.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3780.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1106.eqv) (neg CPS_LRU_v4.nonhalt68609)))))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2985.eqv) (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM941.eqv (neg CPS_LRU_v3.nonhalt55299))) :::
    (forever (neg CPS_LRU_v4.nonhalt68504)) :::
    (forever (neg FractalInv.TM10.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2980.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2939.eqv) (pass_no Eqv_v2.TM1586.eqv (neg SOC_2_3_v1.TM207.nonhalt))))) :::
    (forever (neg SOC_2_2.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2981.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2939.eqv) (pass_no Eqv_v2.TM1586.eqv (neg SOC_2_3_v1.TM207.nonhalt))))) :::
    (forever (neg SOC_2_3_v4.TM212.nonhalt)) :::
    (forever (neg SOC_3_3_v1.tm44)) :::
    (forever (neg SOC_2_3_v2.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1768.eqv (neg SOC_2_2.TM1.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5049.eqv) (neg SOC_3_3_v1.tm2))) :::
    (forever (neg NG_v1_Part01.nonhalt9095)) :::
    (one (pos SOBCv5.TM51.halt) eq_refl) :::
    (one (pass EqvJoin03.TM2982.eqv (pos SOBCv5.TM51.halt)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1725.eqv) (neg FractalInv.TM9.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt73146)) :::
    (forever (neg CTLv1.nonhalt24168)) :::
    (forever (pass_no EqvJoin03.TM2983.eqv (neg CTLv1.nonhalt24168))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm73)) eq_refl) :::
    k10225 :::
    (forever (pass_no Eqv_v2.TM2167.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3941.eqv) (pass_no EqvJoin03.TM3942.eqv (neg NG_v1_Part02.nonhalt13020))))) :::
    (forever (neg NG_v1_Part01.nonhalt12256)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM263.eqv) (pass_no Eqv_v2.TM1483.eqv (neg NG_v1_Part02.nonhalt13020)))) :::
    (forever (neg IndSBCv1.nonhalt14)) :::
    (forever (neg LongLoopv2.TM17.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2466.eqv (pass_no EqvJoin04.TM4232.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26)))))) :::
    (forever (pass_no Eqv_v2.TM687.eqv (neg FIBv8Next.TM32.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt13305)) :::
    (forever (pass_no EqvJoin01.TM604.eqv (neg NG_v1_Part01.nonhalt11614))) :::
    (forever (pass_no EqvJoin01.TM1065.eqv (neg CPS_LRU_v4.nonhalt69165))) :::
    (forever (neg CTLv2_Part08.nonhalt494)) :::
    k10237 :::
    (forever (neg NG_v1_Part01.nonhalt10258)) :::
    (forever (pass_no Eqv_v2.TM144.eqv (neg FARv1_Part01.nonhalt94))) :::
    (forever (pass_no Eqv_v3.TM345.eqv (pass_no Eqv_v3.TM346.eqv (neg FARv1_Part03_nonhalt139.nonhalt140)))) :::
    (forever (neg CGASv1.nonhalt5)) :::
    (forever (neg CPS_LRU_v4.nonhalt61748)) :::
    (forever (neg CPS_LRU_v3.nonhalt45904)) :::
    (one (pass EqvJoin03.TM2984.eqv (pass (@iff_sym _ _ EqvJoin03.TM2985.eqv) (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2986.eqv) (pass_no Eqv_v2.TM1229.eqv (neg FARv3.nonhalt241)))) :::
    (forever (neg CPS_LRU_v4.nonhalt67253)) :::
    (forever (pass_no EqvJoin01.TM608.eqv (neg NG_v1_Part02.nonhalt12892))) :::
    (one (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1229.eqv (neg FARv3.nonhalt241))) :::
    (forever (pass_no EqvJoin01.TM610.eqv (pass_no EqvJoin02.TM2501.eqv (neg RWL_mod_v4.nonhalt62444)))) :::
    (forever (pass_no Eqv_v2.TM2048.eqv (pass_no Eqv_Misc.TM47.eqv (neg M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.nonhalt)))) :::
    (forever (pass_no EqvJoin01.TM611.eqv (pass_no EqvJoin03.TM3942.eqv (neg NG_v1_Part02.nonhalt13020)))) :::
    (forever (pass_no Eqv_v2.TM1483.eqv (neg NG_v1_Part02.nonhalt13020))) :::
    (forever (pass_no EqvJoin01.TM612.eqv (neg RWL_mod_v5_First.nonhalt76463))) :::
    (forever (pass_no EqvJoin01.TM613.eqv (neg RWL_mod_v4.nonhalt73884))) :::
    (forever (pass_no EqvJoin01.TM614.eqv (neg RWL_mod_v4.nonhalt61971))) :::
    (forever (pass_no EqvJoin01.TM615.eqv (neg RWL_mod_v5_Part03.nonhalt77002))) :::
    (forever (pass_no EqvJoin01.TM616.eqv (neg RWL_mod_v4.nonhalt61784))) :::
    (one (pass Eqv_v2.TM1677.eqv (root k2761)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24723)) :::
    (one (pass Eqv_v3.TM290.eqv (pass Eqv_v3.TM291.eqv (pass Eqv_v3.TM292.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt))))) eq_refl) :::
    (one (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt)) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm35)) eq_refl) :::
    (one (pass Eqv_v2.TM2298.eqv (pass Eqv_v3.TM290.eqv (pass Eqv_v3.TM291.eqv (pass Eqv_v3.TM292.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt)))))) eq_refl) :::
    (one (pass Eqv_v2.TM1785.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt))) eq_refl) :::
    (forever (neg SOC_4_3_v1.TM5.nonhalt)) :::
    (forever (neg CTLv2_Part02.nonhalt147)) :::
    (forever (neg SBCv5.TM15.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1259.eqv (neg RWL_mod_v5_First.nonhalt75868))) :::
    (forever (pass_no EqvJoin02.TM1769.eqv (pass_no Eqv_v2.TM370.eqv (neg SBCv1_6x2_solved.nonhalt9)))) :::
    (forever (pass_no EqvJoin03.TM2987.eqv (pass_no Eqv_v2.TM370.eqv (neg SBCv1_6x2_solved.nonhalt9)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt162)) :::
    (forever (pass_no EqvJoin01.TM1125.eqv (neg CTLv1.nonhalt22853))) :::
    (forever (neg IndBECv1.Others.nonhalt16)) :::
    (forever (neg SOC_3_3_v4.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM2988.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85)))))) :::
    (forever (pass_no EqvJoin01.TM264.eqv (neg CTLv1.nonhalt24723))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM313.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89))))) :::
    (forever (pass_no Eqv_v3.TM602.eqv (pass_no Eqv_v2.TM167.eqv (neg SOCMisc.TM6.nonhalt)))) :::
    (forever (neg SOC_2_4_v4.TM229.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1770.eqv) (pass_no Eqv_v2.TM1948.eqv (neg SOCv2_6x2_solved.nonhalt85)))) :::
    (one (pass EqvJoin01.TM1161.eqv (pass EqvJoin02.TM2661.eqv (at_slot (slot RWLAccHaltv3_Part01.tm190)))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9958)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM608.eqv) (pass_no EqvJoin02.TM1823.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89)))))) :::
    (forever (pass_no EqvJoin03.TM2989.eqv (pass_no Eqv_v2.TM370.eqv (neg SBCv1_6x2_solved.nonhalt9)))) :::
    (forever (neg NG_v1_Part01.nonhalt10511)) :::
    (forever (neg RWL_mod_v4.nonhalt62024)) :::
    (one (pass Eqv_v2.TM853.eqv (root k10289)) eq_refl) :::
    k10289 :::
    (one (pass EqvJoin04.TM5177.eqv (at_slot (slot RWLAccHaltv1.tm190))) eq_refl) :::
    (forever (neg SOC_2_3_v2.TM228.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2435.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2434.eqv) (pass_no EqvJoin02.TM1768.eqv (neg SOC_2_2.TM1.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM30.eqv (neg SOC_2_3_v2.TM4.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM2990.eqv (neg SOC_2_4_v4.TM223.nonhalt))) :::
    (forever (neg SOC_2_4_v4.TM204.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1948.eqv (neg SOCv2_6x2_solved.nonhalt85))) :::
    (forever (neg SOC_2_4_v4.TM210.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM167.eqv (neg SOCMisc.TM6.nonhalt))) :::
    (forever (neg SOC_2_3_v2.TM54.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm41.tm41)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2338.eqv (pass_no EqvJoin04.TM4862.eqv (neg SOC_2_3_v1.TM58.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM2991.eqv (pass_no Eqv_v2.TM2338.eqv (pass_no EqvJoin04.TM4862.eqv (neg SOC_2_3_v1.TM58.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM344.eqv (pass_no Eqv_v3.TM345.eqv (pass_no Eqv_v3.TM346.eqv (neg FARv1_Part03_nonhalt139.nonhalt140))))) :::
    (forever (pass_no Eqv_v2.TM1491.eqv (pass_no Eqv_v3.TM345.eqv (pass_no Eqv_v3.TM346.eqv (neg FARv1_Part03_nonhalt139.nonhalt140))))) :::
    (forever (neg TCv1_Part01.tm193)) :::
    (forever (neg CPS_LRU_v4.nonhalt66232)) :::
    (forever (neg CPS_LRU_v4.nonhalt68344)) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2795.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm317))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2926.eqv) (at_slot (slot UBRRBAHaltv2.tm27))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2796.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm317))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2927.eqv) (at_slot (slot UBRRBAHaltv2.tm27))) eq_refl) :::
    (one (pos BLv2.TM1.halt) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2797.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm317))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM2928.eqv) (at_slot (slot UBRRBAHaltv2.tm27))) eq_refl) :::
    (one (pass EqvJoin01.TM1144.eqv (at_slot (slot RWLAccHaltv3_Part01.tm190))) eq_refl) :::
    (one (pass EqvJoin01.TM1170.eqv (pass EqvJoin02.TM2759.eqv (at_slot (slot RWLAccHaltv3_Part01.tm190)))) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm17)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM775.eqv (neg RWL_mod_v4.nonhalt75021))) :::
    (forever (pass_no EqvJoin01.TM776.eqv (pass_no EqvJoin02.TM2623.eqv (neg RWL_mod_v4.nonhalt75021)))) :::
    (forever (pass_no Eqv_v3.TM604.eqv (neg LongLoopv2.TM16.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2085.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM458.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1605.eqv) (pass_no Eqv_v3.TM604.eqv (neg LongLoopv2.TM16.nonhalt)))))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1692.eqv) (root (forever (pass_no Eqv_v2.TM1692.eqv (neg Loop12.TM13.nonhalt))))) eq_refl) :::
    (forever (neg LongLoopv3_Short.TM12.nonhalt)) :::
    (forever (pass_no Eqv.TM99.eqv (neg LongLoopv3_TM1.TM3.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM781.eqv (neg LongLoopv2.TM17.nonhalt))) :::
    (forever (neg LongLoopv2.TM16.nonhalt)) ::: nilC).
Qed.

Lemma part039
    (k10330 : Known (TM_from_str (List.nth 3 block039 "")))
    (k1971 : Known (TM_from_str (List.nth 44 block094 ""))) : Covers (List.map TM_from_str block039).
Proof.
  exact (
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM782.eqv) (pass_no EqvJoin01.TM1375.eqv (neg CTLv1.nonhalt21132)))) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM5193.eqv) (at_slot (slot UBRRBAHaltv1.tm43))) eq_refl) :::
    (one (pass Eqv_Misc.TM1.eqv (root k10330)) eq_refl) :::
    k10330 :::
    (forever (pass_no EqvJoin01.TM777.eqv (neg NG_v1_Part02.nonhalt12911))) :::
    (forever (pass_no EqvJoin01.TM778.eqv (pass_no EqvJoin03.TM2843.eqv (neg NG_v1_Part02.nonhalt12911)))) :::
    (forever (pass_no EqvJoin01.TM779.eqv (pass_no EqvJoin03.TM2844.eqv (neg NG_v1_Part02.nonhalt12911)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM132.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM266.eqv) (pass_no Eqv_v3.TM570.eqv (neg FIBv6.TM2.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4818.eqv) (neg SBCv1_6x2_solved.nonhalt130))) :::
    (forever (pass_no EqvJoin01.TM1288.eqv (pass_no EqvJoin01.TM582.eqv (neg RWL_mod_v5_First.nonhalt76518)))) :::
    (forever (pass_no EqvJoin04.TM5166.eqv (pass_no EqvJoin01.TM1288.eqv (pass_no EqvJoin01.TM582.eqv (neg RWL_mod_v5_First.nonhalt76518))))) :::
    (forever (pass_no EqvJoin04.TM4883.eqv (neg IndBGAS_Part02.nonhalt33))) :::
    (forever (pass_no EqvJoin03.TM2992.eqv (pass_no EqvJoin04.TM4883.eqv (neg IndBGAS_Part02.nonhalt33)))) :::
    (forever (neg IndBGAS_Part02.nonhalt17)) :::
    (forever (pass_no EqvJoin03.TM2993.eqv (neg IndBGAS_Part02.nonhalt17))) :::
    (forever (neg Loop4v2.TM8.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1211.eqv (neg Loop4v2.TM9.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM903.eqv (neg CTLv1.nonhalt23374))) :::
    (forever (neg RWL_mod_v3.nonhalt59923)) :::
    (forever (pass_no Eqv_v2.TM2368.eqv (pass_no EqvJoin03.TM3111.eqv (neg SOBCv2.TM5.nonhalt)))) :::
    (forever (neg FARv4.nonhalt86)) :::
    (one (pass EqvJoin04.TM4763.eqv (at_slot (slot RWLAccHaltv3_Part02.tm375))) eq_refl) :::
    (one (pass EqvJoin01.TM617.eqv (at_slot (slot RWLAccHaltv3_Part02.tm375))) eq_refl) :::
    (one (pass EqvJoin03.TM4176.eqv (pass EqvJoin04.TM4763.eqv (at_slot (slot RWLAccHaltv3_Part02.tm375)))) eq_refl) :::
    (forever (neg BGASv2.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2994.eqv) (pass_no EqvJoin01.TM978.eqv (neg RWL_mod_v3.nonhalt56611)))) :::
    (forever (pass_no EqvJoin01.TM978.eqv (neg RWL_mod_v3.nonhalt56611))) :::
    (one (pos CubicCapHalt_halt14.halt14) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm20)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1352.eqv (neg NG_v1_Part03.nonhalt13582))) :::
    (forever (neg Loop4v1.TM5.nonhalt)) :::
    (forever (neg Loop4v1.TM25.nonhalt)) :::
    (one (pass Eqv_v2.TM2029.eqv (root k1971)) eq_refl) :::
    (forever (neg CTLv1.nonhalt2969)) :::
    (forever (neg CTLv1.nonhalt4621)) :::
    (forever (pass_no EqvJoin03.TM2995.eqv (neg CTLv1.nonhalt4621))) :::
    (forever (neg HLv2_Part02.nonhalt73)) :::
    (forever (neg NG_v1_Part01.nonhalt12070)) :::
    (forever (pass_no EqvJoin04.TM4884.eqv (neg NG_v1_Part01.nonhalt12070))) :::
    (forever (neg CTLv1.nonhalt16938)) :::
    (forever (neg CTLv1.nonhalt18508)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm102)) eq_refl) :::
    (forever (neg CTLv1.nonhalt15107)) :::
    (forever (pass_no Eqv_v2.TM116.eqv (neg SBCv1_6x2_solved.nonhalt23))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1771.eqv) (neg SBCv1_6x2_solved.nonhalt265))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt224)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt202)) :::
    (forever (pass_no EqvJoin03.TM4177.eqv (pass_no Eqv_v2.TM1370.eqv (neg SBCv1_6x2_solved.nonhalt202)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt265)) :::
    (forever (neg NG_v1_Part02.nonhalt12907)) :::
    (forever (pass_no EqvJoin04.TM4764.eqv (neg NG_v1_Part02.nonhalt12907))) :::
    (forever (pass_no EqvJoin03.TM2996.eqv (pass_no EqvJoin04.TM4764.eqv (neg NG_v1_Part02.nonhalt12907)))) :::
    (forever (neg Indv5_Part01.nonhalt3)) :::
    (forever (neg Indv3_Part01.nonhalt285)) ::: nilC).
Qed.

Lemma part038
    (k10392 : Known (TM_from_str (List.nth 11 block038 "")))
    (k10450 : Known (TM_from_str (List.nth 69 block038 "")))
    (k10451 : Known (TM_from_str (List.nth 70 block038 "")))
    (k10462 : Known (TM_from_str (List.nth 81 block038 "")))
    (k10476 : Known (TM_from_str (List.nth 95 block038 "")))
    (k10494 : Known (TM_from_str (List.nth 113 block038 "")))
    (k10495 : Known (TM_from_str (List.nth 114 block038 "")))
    (k10496 : Known (TM_from_str (List.nth 115 block038 "")))
    (k10497 : Known (TM_from_str (List.nth 116 block038 "")))
    (k1861 : Known (TM_from_str (List.nth 77 block096 "")))
    (k10508 : Known (TM_from_str (List.nth 127 block038 ""))) : Covers (List.map TM_from_str block038).
Proof.
  exact (
    (forever (pass_no EqvJoin02.TM1772.eqv (neg CPS_LRU_v4.nonhalt67100))) :::
    (forever (neg CTLv1.nonhalt18659)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm576)) eq_refl) :::
    (forever (neg TranslatedBellv4.TM1.nonhalt)) :::
    (one (pass Eqv_v2.TM1418.eqv (at_slot (slot RWLAccHaltv3_Part04.tm741))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1641)) eq_refl) :::
    (one (pass EqvJoin03.TM2997.eqv (at_slot (slot RWLAccHaltv3_Part04.tm741))) eq_refl) :::
    (one (pos BGASv2.TM14.halts) eq_refl) :::
    (forever (neg IndBGAS_Part02.nonhalt23)) :::
    (forever (pass_no Eqv_v2.TM477.eqv (neg HLv2_Part01.nonhalt42))) :::
    (forever (neg Loop4SSv1.TM5.nonhalt)) :::
    k10392 :::
    (one (at_slot (slot RWLAccHaltv1.tm2942)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1894)) eq_refl) :::
    (one (pass EqvJoin03.TM4178.eqv (at_slot (slot RWLAccHaltv1.tm2942))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13538)) :::
    (forever (neg RWL_mod_v4.nonhalt60586)) :::
    (forever (neg NG_v1_Part02.nonhalt12714)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm10)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1296.eqv (neg RWL_mod_v5_First.nonhalt76304))) :::
    (forever (pass_no EqvJoin01.TM1295.eqv (pass_no EqvJoin03.TM3856.eqv (neg RWL_mod_v5_First.nonhalt76304)))) :::
    (forever (neg Indv3_Part03.nonhalt723)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2998.eqv) (pass_no EqvJoin01.TM1268.eqv (neg Indv3_Part05.nonhalt1395)))) :::
    (forever (neg Indv3_Part03.nonhalt718)) :::
    (forever (pass_no EqvJoin01.TM1268.eqv (neg Indv3_Part05.nonhalt1395))) :::
    (forever (neg CTLv1.nonhalt24550)) :::
    (forever (neg NG_v1_Part03.nonhalt13508)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1265.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3203.eqv) (pass_no EqvJoin01.TM1253.eqv (neg NG_v1_Part03.nonhalt13508))))) :::
    (forever (neg RWL_mod_v4.nonhalt75402)) :::
    (forever (neg RWL_mod_v4.nonhalt74831)) :::
    (forever (neg CPS_LRU_v4.nonhalt69042)) :::
    (one (pass Eqv_v2.TM354.eqv (at_slot (slot UBRRBAHaltv2.tm64))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1190.eqv (pass_no EqvJoin03.TM2844.eqv (neg NG_v1_Part02.nonhalt12911)))) :::
    (forever (neg CTLv1.nonhalt39037)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm26)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm64)) eq_refl) :::
    (one (pass EqvJoin03.TM2999.eqv (pass Eqv_v2.TM354.eqv (at_slot (slot UBRRBAHaltv2.tm64)))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt69057)) :::
    (forever (neg CPS_LRU_v4.nonhalt66863)) :::
    (forever (neg FractalType5v2.nonhalt8)) :::
    (forever (pass_no EqvJoin03.TM3000.eqv (neg FractalType5v2.nonhalt8))) :::
    (forever (pass_no EqvJoin03.TM3001.eqv (neg RWL_mod_v4.nonhalt75402))) :::
    (forever (neg BGASv2.TM16.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5152.eqv (neg NG_v1_Part03.nonhalt13538))) :::
    (forever (neg CTLv1.nonhalt4182)) :::
    (forever (neg CTLv1.nonhalt2504)) :::
    (forever (pass_no EqvJoin01.TM1094.eqv (neg NG_v1_Part02.nonhalt12707))) :::
    (forever (neg TCv1_Part01.tm70)) :::
    (forever (pass_no Eqv_v2.TM996.eqv (neg FARv3.nonhalt179))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm501)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm421)) eq_refl) :::
    (one (pass EqvJoin03.TM3002.eqv (at_slot (slot RWLAccHaltv3_Part02.tm421))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm136)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24251)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76924)) :::
    (one (pos TetraBell.TM7.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm356)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm355)) eq_refl) :::
    (one (pass EqvJoin03.TM3003.eqv (at_slot (slot RWLAccHaltv5.tm355))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2428)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm7.tm7)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM497.eqv (neg NG_v1_Part01.nonhalt10475))) :::
    (forever (neg NG_v1_Part02.nonhalt12518)) :::
    (forever (pass_no EqvJoin01.TM1066.eqv (pass_no EqvJoin02.TM2751.eqv (neg NG_v1_Part02.nonhalt12707)))) :::
    (forever (pass_no EqvJoin01.TM1095.eqv (pass_no EqvJoin02.TM2752.eqv (neg NG_v1_Part02.nonhalt12707)))) :::
    (forever (pass_no EqvJoin03.TM3004.eqv (neg NG_v1_Part02.nonhalt12518))) :::
    (forever (neg LongLoopv1.TM3.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm73)) eq_refl) :::
    (forever (neg LongLoopv1.TM4.nonhalt)) :::
    k10450 :::
    k10451 :::
    (forever (pass_no Eqv_v2.TM1022.eqv (neg CTLv2_Part08.nonhalt479))) :::
    (forever (neg CTLv1.nonhalt36292)) :::
    (one (at_slot (slot RWLAccHaltv6.tm72)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4765.eqv (pass_no EqvJoin04.TM5152.eqv (neg NG_v1_Part03.nonhalt13538)))) :::
    (one (at_slot (slot RWLAccHaltv5.tm414)) eq_refl) :::
    (one (pos CubicCapHalt_halt24.halt42) eq_refl) :::
    (forever (neg Loop4SSv1.TM7.nonhalt)) :::
    (forever (neg BGASv2.TM15.nonhalt)) :::
    (forever (neg CTLv1.nonhalt21922)) :::
    (one (pos SOMDCv2.TM1.halt) eq_refl) :::
    k10462 :::
    (forever (neg CTLv2_Part03.nonhalt374)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2758)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1943.eqv (neg SOC_3_3_v1.tm40))) :::
    (forever (pass_no EqvJoin01.TM618.eqv (neg RWL_mod_v5_Part03.nonhalt76982))) :::
    (forever (neg Indv3_Part04.nonhalt1250)) :::
    (forever (neg Loop4v1.TM12.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM306.eqv (neg Loop4v1.TM25.nonhalt))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76769)) :::
    (forever (neg BECv4.TM3.nonhalt)) :::
    (forever (neg CTLv1.nonhalt18752)) :::
    (forever (neg CTLv1.nonhalt18064)) :::
    (forever (neg RWL_mod_v4.nonhalt75189)) :::
    (forever (neg CTLv1.nonhalt10764)) :::
    k10476 :::
    (forever (neg FractalType1v2.nonhalt15)) :::
    (forever (pass_no Eqv_v2.TM1109.eqv (neg FractalType1v3.TM9.nonhalt))) :::
    (forever (neg FractalType1v3.TM13.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3005.eqv (neg RWL_mod_v4.nonhalt75402))) :::
    (forever (neg TCv1_Part01.tm293)) :::
    (forever (neg RRBAv1_Part01.tm114)) :::
    (forever (neg RRBAv1_Part01.tm110)) :::
    (forever (pass_no EqvJoin03.TM3006.eqv (neg RRBAv1_Part01.tm110))) :::
    (forever (pass_no EqvJoin03.TM3007.eqv (neg TCv1_Part01.tm293))) :::
    (forever (pass_no EqvJoin02.TM1773.eqv (neg TCv1_Part01.tm293))) :::
    (forever (pass_no EqvJoin02.TM1774.eqv (neg RRBAv1_Part01.tm114))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2505.eqv) (neg NG_v1_Part01.nonhalt12334))) :::
    (forever (neg Indv5_Part01.nonhalt27)) :::
    (forever (neg CPS_LRU_v1.nonhalt11173)) :::
    (forever (neg NG_v1_Part01.nonhalt11458)) :::
    (forever (pass_no EqvJoin03.TM3008.eqv (neg NG_v1_Part01.nonhalt11458))) :::
    (forever (pass_no EqvJoin01.TM498.eqv (neg CTLv1.nonhalt36002))) :::
    k10494 :::
    k10495 :::
    k10496 :::
    k10497 :::
    (one (pos S2M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LE.TM1.halt) eq_refl) :::
    (forever (neg FIBv2.TM2.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt68854)) :::
    (forever (pass_no EqvJoin03.TM4179.eqv (neg CPS_LRU_v4.nonhalt68854))) :::
    (one (pass Eqv_v2.TM1062.eqv (root k1861)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt30)) :::
    (forever (pass_no EqvJoin04.TM4766.eqv (neg FARv1_Part01.nonhalt30))) :::
    (forever (pass_no EqvJoin01.TM1360.eqv (neg NG_v1_Part02.nonhalt12557))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1363.eqv) (pass_no EqvJoin01.TM1251.eqv (pass_no EqvJoin03.TM3983.eqv (neg NG_v1_Part02.nonhalt12557))))) :::
    (one (pass EqvJoin03.TM3009.eqv (at_slot (slot RWLAccHaltv3_Part02.tm513))) eq_refl) :::
    k10508 :::
    (forever (neg CPS_LRU_v4.nonhalt67508)) :::
    (forever (neg CTLv1.nonhalt4557)) :::
    (forever (pass_no Eqv_v2.TM1205.eqv (neg CTLv2_Tail.nonhalt632))) ::: nilC).
Qed.

Lemma part037
    (k10558 : Known (TM_from_str (List.nth 46 block037 "")))
    (k10577 : Known (TM_from_str (List.nth 65 block037 "")))
    (k13219 : Known (TM_from_str (List.nth 234 block021 "")))
    (k354 : Known (TM_from_str (List.nth 50 block119 ""))) : Covers (List.map TM_from_str block037).
Proof.
  exact (
    (forever (pass_no EqvJoin01.TM265.eqv (neg CTLv1.nonhalt4621))) :::
    (one (pass EqvJoin01.TM266.eqv (at_slot (slot RRBAHaltv1_Short.tm102))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM267.eqv (neg Indv3_Part01.nonhalt285))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt23)) :::
    (forever (pass_no Eqv_v2.TM1234.eqv (neg SBCv1_6x2_solved.nonhalt265))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2078.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1771.eqv) (neg SBCv1_6x2_solved.nonhalt265)))) :::
    (forever (pass_no EqvJoin01.TM268.eqv (neg CTLv1.nonhalt15107))) :::
    (forever (neg TCv2_Part05.tm46)) :::
    (forever (neg CTLv1.nonhalt18343)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76787)) :::
    (forever (pass_no EqvJoin03.TM3010.eqv (neg CTLv1.nonhalt15107))) :::
    (one (pos ChaoticBell1Halt.TM13.halt) eq_refl) :::
    (forever (neg RRBAv3.tm478)) :::
    (forever (pass_no EqvJoin03.TM3011.eqv (neg RRBAv3.tm478))) :::
    (forever (pass_no EqvJoin03.TM3012.eqv (neg RRBAv3.tm478))) :::
    (one (pass Eqv_v3.TM78.eqv (pos ChaoticBell1Halt.TM7.halt)) eq_refl) :::
    (one (pos ChaoticBell1Halt.TM7.halt) eq_refl) :::
    (one (pass Eqv_v3.TM77.eqv (pass Eqv_v3.TM78.eqv (pos ChaoticBell1Halt.TM7.halt))) eq_refl) :::
    (one (pass Eqv_Misc_v2.TM75.eqv (pos S2M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LE.TM1.halt)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24544)) :::
    (forever (neg RRBAv4.tm1635)) :::
    (forever (pass_no EqvJoin03.TM3013.eqv (neg RRBAv4.tm1635))) :::
    (one (pos M_1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_HHH1RE.TM137.halt) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76870)) :::
    (one (pass Eqv_v2.TM754.eqv (pos CubicMess_v2_Short.TM5b.halt)) eq_refl) :::
    (forever (neg CTLv2_Part02.nonhalt23)) :::
    (forever (neg CTLv2_Part01.nonhalt10)) :::
    (forever (neg NG_v1_Part02.nonhalt13003)) :::
    (forever (pass_no EqvJoin03.TM3015.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3014.eqv) (neg NG_v1_Part02.nonhalt13003)))) :::
    (forever (pass_no EqvJoin04.TM5067.eqv (neg NG_v1_Part01.nonhalt9512))) :::
    (forever (neg M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1004.eqv (pass_no EqvJoin02.TM1671.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1969.eqv) (pass_no EqvJoin04.TM4594.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt))))) :::
    (forever (neg NG_v1_Part01.nonhalt9271)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm137)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12960)) :::
    (forever (pass_no Eqv_v2.TM2208.eqv (neg Indv5_Part02.nonhalt44))) :::
    (forever (neg CTLv1.nonhalt18331)) :::
    (forever (neg CPS_LRU_v4.nonhalt67119)) :::
    (forever (pass_no EqvJoin02.TM1775.eqv (neg CPS_LRU_v4.nonhalt67100))) :::
    (forever (neg CubicCapLoop.CubicCapLoop.TM6.nonhalt)) :::
    (one (pos CubicCapHalt_halt46_halt27.halt27) eq_refl) :::
    (forever (neg BGASv2.TM17.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4555.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1085.eqv) (pass_no EqvJoin01.TM676.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2138.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))) :::
    (forever (pass_no Eqv_v2.TM665.eqv (neg M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA.nonhalt))) :::
    (one (pass Eqv_v2.TM954.eqv (pos Sk1Machines_TM104.TM104.halt)) eq_refl) :::
    k10558 :::
    (forever (neg CTLv1.nonhalt18282)) :::
    (forever (pass_no EqvJoin03.TM3016.eqv (neg CPS_LRU_v4.nonhalt67100))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm12)) eq_refl) :::
    (one (pass EqvJoin01.TM1162.eqv (at_slot (slot RWLAccHaltv3_Part01.tm6))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12981)) :::
    (forever (pass_no EqvJoin03.TM3017.eqv (neg NG_v1_Part02.nonhalt12981))) :::
    (forever (pass_no EqvJoin01.TM620.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3018.eqv) (pass_no EqvJoin01.TM499.eqv (neg CTLv1.nonhalt23288))))) :::
    (forever (neg CPS_LRU_v4.nonhalt64046)) :::
    (forever (pass_no EqvJoin01.TM499.eqv (neg CTLv1.nonhalt23288))) :::
    (forever (pass_no EqvJoin03.TM3019.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3018.eqv) (pass_no EqvJoin01.TM499.eqv (neg CTLv1.nonhalt23288))))) :::
    (forever (pass_no EqvJoin03.TM3020.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3018.eqv) (pass_no EqvJoin01.TM499.eqv (neg CTLv1.nonhalt23288))))) :::
    (forever (pass_no EqvJoin03.TM3021.eqv (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt))) :::
    (forever (neg CPS_LRU_v4.nonhalt67477)) :::
    (forever (pass_no EqvJoin02.TM1776.eqv (neg Loop4SSv1.TM5.nonhalt))) :::
    (forever (neg SOC_2_3_v2.TM232.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3022.eqv (neg SOC_2_3_v2.TM232.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3023.eqv (pass_no Eqv_v2.TM1004.eqv (pass_no EqvJoin02.TM1671.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM110.eqv (neg Loop4v1.TM7.nonhalt))) :::
    k10577 :::
    (forever (neg Loop4v1.TM27.nonhalt)) :::
    (forever (neg SOC_2_4_v4.TM202.nonhalt)) :::
    (forever (neg SOC_2_3_v2.TM6.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM536.eqv (neg M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3024.eqv (pass_no Eqv_v2.TM1004.eqv (pass_no EqvJoin02.TM1671.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM535.eqv (pass_no Eqv_v3.TM536.eqv (neg M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1107.eqv (neg Loop4v1.TM17.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3025.eqv (neg RWL_mod_v5_Part03.nonhalt76787))) :::
    (forever (neg CTLv1.nonhalt39630)) :::
    (forever (neg SOMDC_Class1.TM35.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4180.eqv (neg RRBAv1_Part01.tm120))) :::
    (forever (neg CTLv1.nonhalt3856)) :::
    (forever (neg SOMDC_Class1.TM15.nonhalt)) :::
    (forever (neg PR_SOMDC_Class1.TM4.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM14.nonhalt)) :::
    (forever (neg SOC5255Group.TM55.nonhalt)) :::
    (forever (neg SOMDCv3.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3026.eqv (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3027.eqv (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3028.eqv (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3029.eqv (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3030.eqv (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1777.eqv (pass_no EqvJoin03.TM3028.eqv (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM1778.eqv (pass_no EqvJoin03.TM3028.eqv (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75942)) :::
    (forever (neg TCv1_Part01.tm216)) :::
    (forever (pass_no EqvJoin03.TM3031.eqv (neg TCv1_Part01.tm216))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1797)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1317.eqv (neg NG_v1_Part01.nonhalt11122))) :::
    (forever (neg FARv1_Part02.nonhalt135)) :::
    (forever (neg NG_v1_Part03.nonhalt13600)) :::
    (forever (pass_no EqvJoin01.TM1372.eqv (neg CPS_LRU_v4.nonhalt68834))) :::
    (forever (neg CTLv1.nonhalt13087)) :::
    (forever (pass_no EqvJoin01.TM1361.eqv (pass_no EqvJoin02.TM2564.eqv (neg CPS_LRU_v4.nonhalt68834)))) :::
    (forever (neg CTLv1.nonhalt19438)) :::
    (forever (pass_no EqvJoin01.TM1325.eqv (neg NG_v1_Part02.nonhalt13105))) :::
    (forever (pass_no EqvJoin01.TM849.eqv (pass_no EqvJoin02.TM2612.eqv (neg RWL_mod_v5_First.nonhalt76318)))) :::
    (forever (pass_no EqvJoin01.TM850.eqv (neg RWL_mod_v5_First.nonhalt76318))) :::
    (forever (pass_no EqvJoin01.TM621.eqv (pass_no EqvJoin02.TM1440.eqv (neg RWL_mod_v5_First.nonhalt76318)))) :::
    (forever (pass_no Eqv_v2.TM1335.eqv (neg FARv1_Part03_nonhalt151.nonhalt152))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76680)) :::
    (forever (pass_no EqvJoin03.TM3032.eqv (neg RWL_mod_v5_First.nonhalt76680))) :::
    (forever (neg SOC_2_4_v5.TM239.nonhalt)) :::
    (one (pass Eqv_v2.TM682.eqv (root k13219)) eq_refl) :::
    (one (pass Eqv_v2.TM2038.eqv (root k354)) eq_refl) :::
    (forever (neg TCv1_Part01.tm243)) :::
    (forever (neg CPS_LRU_v4.nonhalt67858)) :::
    (forever (pass_no EqvJoin03.TM3033.eqv (neg CPS_LRU_v4.nonhalt67858))) :::
    (forever (neg Sk1Machines_v2.TM26.nonhalt)) :::
    (forever (neg IndBGAS_Part01.nonhalt91)) :::
    (forever (neg NG_v1_Part03.nonhalt13408)) :::
    (forever (pass_no EqvJoin03.TM3034.eqv (neg CPS_LRU_v4.nonhalt67858))) :::
    (forever (pass_no EqvJoin01.TM269.eqv (pass_no EqvJoin03.TM3033.eqv (neg CPS_LRU_v4.nonhalt67858)))) :::
    (forever (neg CPS_LRU_v4.nonhalt67754)) :::
    (forever (neg CTLv1.nonhalt23186)) ::: nilC).
Qed.

Lemma part036
    (k10634 : Known (TM_from_str (List.nth 1 block036 "")))
    (k1971 : Known (TM_from_str (List.nth 44 block094 "")))
    (k10679 : Known (TM_from_str (List.nth 46 block036 "")))
    (D : IncrementDecided)
    (k10755 : Known (TM_from_str (List.nth 122 block036 "")))
    (k10757 : Known (TM_from_str (List.nth 124 block036 "")))
    (k10759 : Known (TM_from_str (List.nth 126 block036 ""))) : Covers (List.map TM_from_str block036).
Proof.
  exact (
    (forever (pass_no Eqv_v2.TM2314.eqv (neg SBCv1_6x2_solved.nonhalt351))) :::
    k10634 :::
    (forever (pass_no Eqv_v2.TM58.eqv (neg PR70Mapped.nonhalt))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76308)) :::
    (forever (neg TCv1_Part01.tm80)) :::
    (forever (pass_no EqvJoin03.TM4181.eqv (neg TCv1_Part01.tm80))) :::
    (one (pass Eqv_v2.TM1998.eqv (at_slot (slot UBRRBAHaltv1.tm59))) eq_refl) :::
    (one (pass EqvJoin03.TM3035.eqv (pass Eqv_v2.TM1998.eqv (at_slot (slot UBRRBAHaltv1.tm59)))) eq_refl) :::
    (one (pass Eqv_v2.TM1130.eqv (pass Eqv_v3.TM400.eqv (root k1971))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11724)) :::
    (forever (pass_no EqvJoin03.TM3036.eqv (neg NG_v1_Part02.nonhalt12858))) :::
    (forever (neg NG_v1_Part01.nonhalt12007)) :::
    (forever (neg NG_v1_Part01.nonhalt9409)) :::
    (forever (pass_no EqvJoin03.TM3037.eqv (neg NG_v1_Part01.nonhalt9409))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1071.eqv) (pass_no EqvJoin04.TM5034.eqv (pass_no EqvJoin01.TM1068.eqv (neg NG_v1_Part01.nonhalt12007))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1070.eqv) (pass_no EqvJoin04.TM4261.eqv (pass_no EqvJoin01.TM1068.eqv (neg NG_v1_Part01.nonhalt12007))))) :::
    (one (pass EqvJoin01.TM1255.eqv (at_slot (slot RWLAccHaltv3_Part02.tm394))) eq_refl) :::
    (forever (neg PR115_119Dispatch.TM119.nonhalt)) :::
    (forever (neg Indv3_Part01.nonhalt180)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76216)) :::
    (forever (pass_no EqvJoin01.TM622.eqv (neg Indv6.tm378))) :::
    (forever (neg RWL_mod_v4.nonhalt69222)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76885)) :::
    (forever (pass_no EqvJoin03.TM3038.eqv (neg RWL_mod_v5_Part03.nonhalt76885))) :::
    (forever (neg NG_v1_Part02.nonhalt13056)) :::
    (forever (pass_no EqvJoin01.TM623.eqv (neg Indv6.tm468))) :::
    (forever (neg RWL_mod_v4.nonhalt75512)) :::
    (one (pass EqvJoin01.TM624.eqv (at_slot (slot RWLAccHaltv1.tm2124))) eq_refl) :::
    (one (pass EqvJoin01.TM625.eqv (at_slot (slot RWLAccHaltv3_Part01.tm147))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4182.eqv (neg RWL_mod_v4.nonhalt69222))) :::
    (forever (neg Loop4v2.TM24.nonhalt)) :::
    (forever (neg Loop4v2.TM61.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76271)) :::
    (forever (neg CTLv2_Tail.nonhalt621)) :::
    (forever (neg RWL_mod_v4.nonhalt74999)) :::
    (forever (neg SBCv2.nonhalt10)) :::
    (forever (neg CTLv2_Part08.nonhalt445)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2048)) eq_refl) :::
    (one (pass EqvJoin03.TM3039.eqv (at_slot (slot RWLAccHaltv1.tm2048))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1567)) eq_refl) :::
    (forever (neg Indv1.nonhalt753)) :::
    (forever (neg FractalType1v5.TM11.nonhalt)) :::
    (forever (neg M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.nonhalt)) :::
    (forever (neg RRBAv1_Part02.tm159)) :::
    (forever (pass_no EqvJoin04.TM4885.eqv (neg RRBAv1_Part02.tm159))) :::
    (forever (neg SOCSS.TM2.nonhalt)) :::
    k10679 :::
    (one (pass EqvJoin04.TM5173.eqv (at_slot (slot RWLAccHaltv1.tm2460))) eq_refl) :::
    (one (pass Eqv_v2.TM1792.eqv (at_slot (slot UBRRBAHaltv1.tm60))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM780.eqv (neg RWL_mod_v3.nonhalt56386))) :::
    (forever (pass_no EqvJoin01.TM781.eqv (neg RWL_mod_v3.nonhalt55836))) :::
    (one (pass Eqv_v2.TM375.eqv (pass EqvJoin03.TM4077.eqv (at_slot (slot UBRRBAHaltv1.tm60)))) eq_refl) :::
    (forever (neg Loop3v2.TM5.nonhalt)) :::
    (forever (neg CTLv2_Part08.nonhalt407)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2652)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm135)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm90)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm141)) eq_refl) :::
    (one (pos CubicMess_v2_Short.TM4c.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm101)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm99)) eq_refl) :::
    (one (pass EqvJoin03.TM3040.eqv (at_slot (slot RWLAccHaltv2_First.tm90))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm598)) eq_refl) :::
    (one (pass EqvJoin03.TM3041.eqv (at_slot (slot RWLAccHaltv2_First.tm135))) eq_refl) :::
    (one (pass EqvJoin02.TM1779.eqv (pass EqvJoin03.TM3040.eqv (at_slot (slot RWLAccHaltv2_First.tm90)))) eq_refl) :::
    (one (pass EqvJoin03.TM3042.eqv (at_slot (slot RWLAccHaltv2_First.tm99))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm21)) eq_refl) :::
    (one (pass Eqv_v2.TM510.eqv (at_slot (slot RWLAccHaltv2_First.tm13))) eq_refl) :::
    (one (pass Eqv_v2.TM1162.eqv (at_slot (slot RWLAccHaltv2_First.tm23))) eq_refl) :::
    (one (decided_at 2 D eq_refl) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt423)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1407.eqv) (pass_no EqvJoin03.TM3580.eqv (pass_no EqvJoin02.TM1403.eqv (neg CTLv2_Part08.nonhalt423))))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm150)) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt436)) :::
    (forever (pass_no EqvJoin03.TM3043.eqv (neg CTLv2_Part08.nonhalt436))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm174)) eq_refl) :::
    (one (pass Eqv_v2.TM1292.eqv (at_slot (slot RWLAccHaltv2_First.tm180))) eq_refl) :::
    (forever (neg Loop4v4.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4767.eqv (neg CTLv2_Part08.nonhalt407))) :::
    (forever (neg CTLv2_Part08.nonhalt438)) :::
    (one (pass EqvJoin04.TM4768.eqv (at_slot (slot RWLAccHaltv2_First.tm90))) eq_refl) :::
    (one (pass EqvJoin02.TM1780.eqv (pass EqvJoin04.TM4768.eqv (at_slot (slot RWLAccHaltv2_First.tm90)))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3044.eqv (neg Loop4v4.TM4.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1408.eqv) (pass_no EqvJoin03.TM3583.eqv (pass_no EqvJoin02.TM1406.eqv (pass_no EqvJoin04.TM4767.eqv (neg CTLv2_Part08.nonhalt407)))))) :::
    (forever (pass_no EqvJoin03.TM3045.eqv (neg CTLv2_Part08.nonhalt438))) :::
    (forever (neg Loop4v4.TM9.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3046.eqv (neg Loop4v4.TM9.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4769.eqv (neg CTLv2_Part08.nonhalt423))) :::
    (forever (pass_no EqvJoin03.TM3047.eqv (neg Loop4v4.TM9.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3048.eqv (neg Loop4v4.TM9.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3049.eqv (pass_no EqvJoin04.TM4769.eqv (neg CTLv2_Part08.nonhalt423)))) :::
    (forever (pass_no EqvJoin03.TM3050.eqv (neg Loop4v4.TM9.nonhalt))) :::
    (forever (neg CPS_LRU_v3.nonhalt47771)) :::
    (forever (neg IndBGAS_Part01.nonhalt70)) :::
    (forever (neg NG_v1_Part01.nonhalt9215)) :::
    (forever (pass_no EqvJoin03.TM3051.eqv (neg CPS_LRU_v3.nonhalt47771))) :::
    (forever (pass_no EqvJoin03.TM3052.eqv (neg CPS_LRU_v3.nonhalt47771))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77277)) :::
    (forever (neg NG_v1_Part03.nonhalt13532)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt14)) :::
    (forever (neg Indv3_Part02.nonhalt486)) :::
    (forever (pass_no EqvJoin01.TM1365.eqv (neg NG_v1_Part01.nonhalt10470))) :::
    (forever (pass_no EqvJoin03.TM3053.eqv (neg RWL_mod_v4.nonhalt74999))) :::
    (forever (pass_no EqvJoin03.TM3054.eqv (neg RWL_mod_v4.nonhalt74999))) :::
    (forever (neg IndSBCv1.nonhalt91)) :::
    (forever (neg TCv1_Part01.tm245)) :::
    (forever (neg NG_v1_Part01.nonhalt10068)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm690)) eq_refl) :::
    (forever (neg CTLv1.nonhalt16997)) :::
    (forever (neg CTLv1.nonhalt21717)) :::
    (forever (neg RWL_mod_v2.nonhalt34382)) :::
    (forever (neg CTLv1.nonhalt22499)) :::
    (forever (pass_no EqvJoin01.TM1235.eqv (neg Indv3_Part05.nonhalt1362))) :::
    (forever (pass_no EqvJoin02.TM1781.eqv (neg NG_v1_Part01.nonhalt10068))) :::
    (forever (neg CTLv1.nonhalt21559)) :::
    (forever (neg RWL_mod_v4.nonhalt67530)) :::
    (forever (neg Loop4v2.TM9.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm232)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt129)) :::
    (forever (pass_no EqvJoin03.TM3055.eqv (neg IndBGAS_Part01.nonhalt129))) :::
    (forever (neg Loop4v2.TM53.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13517)) :::
    k10755 :::
    (forever (neg FARv1_Part01.nonhalt72)) :::
    k10757 :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76975)) :::
    k10759 :::
    (forever (neg FARv1_Part01.nonhalt75)) :::
    (one (pass EqvJoin01.TM626.eqv (at_slot (slot RWLAccHaltv5.tm358))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm395)) eq_refl) :::
    (one (pos SOBCv5.TM60.halt) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76931)) :::
    (forever (neg CTLv2_Tail.nonhalt662)) :::
    (forever (neg FARv3.nonhalt248)) ::: nilC).
Qed.

Lemma part035
    (k10776 : Known (TM_from_str (List.nth 9 block035 "")))
    (k10778 : Known (TM_from_str (List.nth 11 block035 "")))
    (k10818 : Known (TM_from_str (List.nth 51 block035 "")))
    (k10820 : Known (TM_from_str (List.nth 53 block035 "")))
    (k10822 : Known (TM_from_str (List.nth 55 block035 "")))
    (k11024 : Known (TM_from_str (List.nth 257 block035 "")))
    (k10846 : Known (TM_from_str (List.nth 79 block035 "")))
    (k10919 : Known (TM_from_str (List.nth 152 block035 "")))
    (k10928 : Known (TM_from_str (List.nth 161 block035 "")))
    (k10952 : Known (TM_from_str (List.nth 185 block035 "")))
    (k10953 : Known (TM_from_str (List.nth 186 block035 "")))
    (k10965 : Known (TM_from_str (List.nth 198 block035 "")))
    (D : IncrementDecided) : Covers (List.map TM_from_str block035).
Proof.
  exact (
    (forever (pass_no EqvJoin01.TM627.eqv (neg CTLv1.nonhalt40115))) :::
    (forever (neg TCv1_Part01.tm168)) :::
    (forever (neg FARv1_Part02.nonhalt128)) :::
    (forever (pass_no EqvJoin01.TM628.eqv (neg NG_v1_Part01.nonhalt12302))) :::
    (forever (neg NG_v1_Part02.nonhalt12465)) :::
    (forever (neg RRBAv4.tm1620)) :::
    (forever (neg NG_v1_Part01.nonhalt10171)) :::
    (forever (neg NG_v1_Part01.nonhalt11487)) :::
    (one (pass Eqv_v2.TM636.eqv (pass Eqv_v3.TM530.eqv (pass Eqv_v3.TM531.eqv (root k10776)))) eq_refl) :::
    k10776 :::
    (forever (neg CTLv1.nonhalt18660)) :::
    k10778 :::
    (forever (pass_no EqvJoin02.TM1782.eqv (neg CTLv1.nonhalt18660))) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm246)) eq_refl) :::
    (one (pass Eqv_v2.TM2287.eqv (at_slot (slot UBRRBAHaltv1.tm55))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3056.eqv (neg RWL_mod_v4.nonhalt74999))) :::
    (forever (neg Loop4v4.TM25.nonhalt)) :::
    (forever (neg SBCv7.TM16.nonhalt)) :::
    (forever (neg Loop4Mono.TM33.nonhalt)) :::
    (forever (neg Loop4v2.TM52.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13711)) :::
    (forever (neg CTLv1.nonhalt18185)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt29)) :::
    (forever (pass_no EqvJoin02.TM1783.eqv (neg RWLAcc_v2_Part01.nonhalt29))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77086)) :::
    (forever (neg IndBGAS_Part01.nonhalt53)) :::
    (forever (pass_no EqvJoin03.TM3057.eqv (neg IndBGAS_Part01.nonhalt53))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1334.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1041.eqv) (neg CPS_LRU_v4.nonhalt68352)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75742)) :::
    (forever (neg CTLv2_Part03.nonhalt333)) :::
    (forever (neg CTLv2_Part03.nonhalt348)) :::
    (forever (pass_no EqvJoin03.TM4183.eqv (neg CTLv2_Part03.nonhalt348))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76869)) :::
    (forever (neg CTLv1.nonhalt11460)) :::
    (forever (pass_no EqvJoin03.TM4184.eqv (neg CTLv2_Part03.nonhalt348))) :::
    (one (pass Eqv_v3.TM531.eqv (root k10776)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24176)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3058.eqv) (neg Indv3_Part02.nonhalt559))) :::
    (forever (neg Indv3_Part02.nonhalt559)) :::
    (forever (neg Indv3_Part03.nonhalt824)) :::
    (forever (neg Indv3_Part01.nonhalt199)) :::
    (forever (pass_no EqvJoin03.TM3059.eqv (neg Indv3_Part03.nonhalt824))) :::
    (forever (neg Indv3_Part01.nonhalt203)) :::
    (forever (pass_no EqvJoin03.TM3060.eqv (neg Indv3_Part01.nonhalt199))) :::
    (forever (pass_no EqvJoin02.TM1784.eqv (pass_no EqvJoin03.TM3059.eqv (neg Indv3_Part03.nonhalt824)))) :::
    (forever (neg FARv4.nonhalt78)) :::
    (forever (pass_no Eqv.TM100.eqv (neg Loop4v4.TM25.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1881.eqv (neg Loop4v2.TM53.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm231)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13448)) :::
    (forever (neg FractalType4.TM1.nonhalt)) :::
    k10818 :::
    (forever (pass_no Eqv_v2.TM330.eqv (neg FARv1_Part01.nonhalt76))) :::
    k10820 :::
    (forever (neg FARv1_Part01.nonhalt79)) :::
    k10822 :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76799)) :::
    (one (at_slot (slot RWLAccHaltv5.tm393)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm51)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM866.eqv) (pass EqvJoin03.TM3274.eqv (pass EqvJoin01.TM863.eqv (at_slot (slot RWLAccHaltv5.tm393))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm397)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM867.eqv) (pass EqvJoin03.TM3275.eqv (pass EqvJoin01.TM863.eqv (at_slot (slot RWLAccHaltv5.tm393))))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77231)) :::
    (forever (pass_no Eqv_v2.TM337.eqv (neg CTLv2_Tail.nonhalt661))) :::
    (forever (pass_no Eqv_v2.TM983.eqv (neg FARv3.nonhalt251))) :::
    (forever (neg NG_v1_Part01.nonhalt11504)) :::
    (forever (neg CTLv1.nonhalt21259)) :::
    (forever (neg NG_v1_Part01.nonhalt11740)) :::
    (forever (neg Indv3_Part02.nonhalt584)) :::
    (forever (neg Indv3_Part05.nonhalt1475)) :::
    (forever (neg BGASv2.TM27.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1739.eqv (neg CTLv2_Part10_nonhalt570.nonhalt571))) :::
    (one (pass Eqv_v3.TM145.eqv (pass Eqv_v3.TM146.eqv (pass Eqv_v3.TM147.eqv (root k11024)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM875.eqv (neg HLv2_Part02.nonhalt66))) :::
    (forever (neg BGASv2.TM26.nonhalt)) :::
    (forever (neg FARv3.nonhalt212)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm525)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4770.eqv) (at_slot (slot RWLAccHaltv6.tm76))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm76)) eq_refl) :::
    k10846 :::
    (forever (neg RWL_mod_v5_First.nonhalt75854)) :::
    (forever (neg RWL_mod_v4.nonhalt75698)) :::
    (one (at_slot (slot RWLAccHaltv4_Part02.tm253)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3061.eqv (neg RWL_mod_v4.nonhalt75698))) :::
    (forever (neg NG_v1_Part01.nonhalt8921)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5033.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1041.eqv) (pass_no EqvJoin04.TM4503.eqv (neg IndSBCv1.nonhalt31))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1041.eqv) (pass_no EqvJoin04.TM4503.eqv (neg IndSBCv1.nonhalt31)))) :::
    (forever (neg CTLv1.nonhalt3671)) :::
    (forever (neg CGASv1.nonhalt14)) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3066.eqv) (pass Eqv_v2.TM1443.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm6)))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4185.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1041.eqv) (pass_no EqvJoin04.TM4503.eqv (neg IndSBCv1.nonhalt31))))) :::
    (one (pass EqvJoin01.TM271.eqv (pass (@iff_sym _ _ EqvJoin04.TM4770.eqv) (at_slot (slot RWLAccHaltv6.tm76)))) eq_refl) :::
    (one (pass EqvJoin01.TM272.eqv (at_slot (slot RWLAccHaltv6.tm76))) eq_refl) :::
    (one (pass EqvJoin01.TM851.eqv (at_slot (slot RWLAccHaltv1.tm1687))) eq_refl) :::
    (one (pass EqvJoin03.TM4186.eqv (pass EqvJoin01.TM851.eqv (at_slot (slot RWLAccHaltv1.tm1687)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm131)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76704)) :::
    (forever (neg RWL_mod_v4.nonhalt72462)) :::
    (forever (neg RWL_mod_v4.nonhalt69900)) :::
    (forever (neg FARv1_Part01.nonhalt71)) :::
    (one (pos BellPair.TM16.halt) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt73142)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm301)) eq_refl) :::
    (one (pass EqvJoin03.TM3062.eqv (at_slot (slot RWLAccHaltv3_Part01.tm301))) eq_refl) :::
    (forever (neg FractalMisc.TM13.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm237)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2517.eqv (neg CGASv4.TM4.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM596.eqv (pass_no Eqv_v2.TM2517.eqv (neg CGASv4.TM4.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2265)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1225.eqv (neg RWL_mod_v4.nonhalt74316))) :::
    (forever (neg NG_v1_Part02.nonhalt12787)) :::
    (forever (neg NG_v1_Part02.nonhalt12823)) :::
    (forever (neg CTLv2_Part08.nonhalt404)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1613.eqv) (pass EqvJoin02.TM2537.eqv (pass (@iff_sym _ _ EqvJoin02.TM2538.eqv) (at_slot (slot RWLAccHaltv4_Part01.tm242))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm248)) eq_refl) :::
    (one (pass Eqv_v2.TM1523.eqv (at_slot (slot RWLAccHaltv4_Part01.tm242))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt69171)) :::
    (forever (pass_no EqvJoin03.TM3063.eqv (neg RWL_mod_v4.nonhalt69171))) :::
    (forever (pass_no EqvJoin04.TM5001.eqv (neg RWL_mod_v4.nonhalt69171))) :::
    (forever (pass_no EqvJoin03.TM3064.eqv (neg RWL_mod_v4.nonhalt69171))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm433)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm893)) eq_refl) :::
    (one (pass EqvJoin03.TM4187.eqv (at_slot (slot RWLAccHaltv1.tm893))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76264)) :::
    (forever (pass_no EqvJoin01.TM1174.eqv (neg CTLv1.nonhalt23981))) :::
    (forever (pass_no Eqv_v2.TM1459.eqv (neg SBCv2.nonhalt27))) :::
    (forever (neg CTLv1.nonhalt15588)) :::
    (forever (pass_no EqvJoin03.TM4188.eqv (neg CTLv1.nonhalt15588))) :::
    (forever (pass_no EqvJoin02.TM1785.eqv (pass_no EqvJoin03.TM4188.eqv (neg CTLv1.nonhalt15588)))) :::
    (forever (neg CTLv1.nonhalt15707)) :::
    (one (at_slot (slot RWLAccHaltv6.tm146)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4189.eqv (neg CTLv1.nonhalt15707))) :::
    (one (pass EqvJoin03.TM3065.eqv (at_slot (slot RWLAccHaltv6.tm146))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm18_tm18.tm18)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm15_tm17.tm17)) eq_refl) :::
    (one (pass EqvJoin03.TM4190.eqv (at_slot (slot RWLAccHaltv8_Part01_tm18_tm18.tm18))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12477)) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm227)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm18_tm20.tm20)) eq_refl) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt12)) :::
    (forever (neg Indv7.tm140)) :::
    (forever (neg TCv1_Part01.tm37)) :::
    (forever (neg TranslatedBell.TM1.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt92)) :::
    (forever (neg CTLv1.nonhalt360)) :::
    (forever (neg CTLv1.nonhalt15160)) :::
    (forever (neg CTLv2_Part10_nonhalt570.nonhalt570)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm203)) eq_refl) :::
    (forever (neg CTLv1.nonhalt15136)) :::
    (forever (neg CTLv1.nonhalt15654)) :::
    (forever (pass_no EqvJoin03.TM4191.eqv (neg CTLv1.nonhalt15654))) :::
    (forever (neg NG_v1_Part02.nonhalt13102)) :::
    k10919 :::
    (forever (neg SOBCv8.TM1.nonhalt)) :::
    (forever (neg Indv7.tm147)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76835)) :::
    (forever (neg CTLv2_Part10_nonhalt570.nonhalt577)) :::
    (forever (neg FractalType3.TM9.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4192.eqv (neg FractalType3.TM9.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM500.eqv (neg CTLCertv1.tm279))) :::
    (forever (neg CTLv1.nonhalt23938)) :::
    k10928 :::
    (forever (pass_no Eqv_v3.TM63.eqv (pass_no Eqv_v3.TM64.eqv (neg FractalType7v2.TM13.nonhalt)))) :::
    (forever (neg FractalType7v3.TM17.nonhalt)) :::
    (forever (neg FractalType7v2.TM7.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM62.eqv (neg FractalType7.TM4.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM65.eqv (neg FractalType7v3.TM17.nonhalt))) :::
    (forever (neg FractalType7v2.TM11.nonhalt)) :::
    (forever (neg FractalType7v2.TM13.nonhalt)) :::
    (forever (neg FractalType7.TM4.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM64.eqv (neg FractalType7v2.TM13.nonhalt))) :::
    (forever (neg FractalType7.TM1.nonhalt)) :::
    (forever (neg CTLv2_Part10_nonhalt581.nonhalt584)) :::
    (forever (neg CTLv2_Part08.nonhalt477)) :::
    (forever (neg CTLv2_Part10_nonhalt581.nonhalt582)) :::
    (forever (neg CTLv2_Part08.nonhalt489)) :::
    (forever (neg CTLv2_Part08.nonhalt483)) :::
    (forever (neg CTLv2_Part10_nonhalt581.nonhalt583)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM413.eqv) (neg CTLv2_Part10_nonhalt581.nonhalt582))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM414.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM413.eqv) (neg CTLv2_Part10_nonhalt581.nonhalt582)))) :::
    (forever (neg CTLv2_Part08.nonhalt487)) :::
    (forever (neg CTLv2_Part08.nonhalt485)) :::
    (forever (neg BLv3.TM1.nonhalt)) :::
    (one (pass Eqv_v2.TM1443.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm6))) eq_refl) :::
    (one (pass Eqv_v3.TM412.eqv (root k10952)) eq_refl) :::
    k10952 :::
    k10953 :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1114.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3066.eqv) (pass Eqv_v2.TM1443.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm6))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm293)) eq_refl) :::
    (forever (neg CGASv1.nonhalt12)) :::
    (forever (neg CGASv1.nonhalt11)) :::
    (forever (pass_no EqvJoin03.TM4193.eqv (neg CGASv1.nonhalt12))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76110)) :::
    (forever (neg CGASv1.nonhalt10)) :::
    (forever (neg IndSBCv1.nonhalt45)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76033)) :::
    (forever (pass_no EqvJoin01.TM1251.eqv (pass_no EqvJoin03.TM3983.eqv (neg NG_v1_Part02.nonhalt12557)))) :::
    (forever (neg IndBGAS_Part02.nonhalt4)) :::
    k10965 :::
    (one (pass Eqv_v3.TM23.eqv (root k10965)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm217)) eq_refl) :::
    (forever (neg PR_ChaoticAckBell.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt8526)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3067.eqv) (neg NG_v1_Part02.nonhalt13154))) :::
    (forever (neg NG_v1_Part02.nonhalt13154)) :::
    (forever (pass_no EqvJoin03.TM3068.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3067.eqv) (neg NG_v1_Part02.nonhalt13154)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76444)) :::
    (one (at_slot (slot RWLAccHaltv3_Part07.tm762)) eq_refl) :::
    (one (pass EqvJoin03.TM4194.eqv (at_slot (slot RWLAccHaltv3_Part07.tm762))) eq_refl) :::
    (one (pass EqvJoin02.TM1786.eqv (pass EqvJoin03.TM4194.eqv (at_slot (slot RWLAccHaltv3_Part07.tm762)))) eq_refl) :::
    (one (pass EqvJoin03.TM4195.eqv (at_slot (slot RWLAccHaltv3_Part07.tm762))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm175)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24259)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt45)) :::
    (forever (neg RWLAcc_v1.nonhalt12)) :::
    (forever (pass_no EqvJoin03.TM3069.eqv (neg RWLAcc_v1.nonhalt12))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4538.eqv) (neg CTLv1.nonhalt39322))) :::
    (forever (pass_no EqvJoin03.TM3070.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4538.eqv) (neg CTLv1.nonhalt39322)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm693)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm948)) eq_refl) :::
    (one (pass EqvJoin03.TM3071.eqv (at_slot (slot RWLAccHaltv1.tm948))) eq_refl) :::
    (one (pass Eqv_v3.TM147.eqv (root k11024)) eq_refl) :::
    (one (pass Eqv_v3.TM146.eqv (pass Eqv_v3.TM147.eqv (root k11024))) eq_refl) :::
    (forever (neg SBCv2.nonhalt5)) :::
    (forever (neg SBCv2.nonhalt3)) :::
    (forever (pass_no EqvJoin03.TM3072.eqv (neg SBCv2.nonhalt5))) :::
    (forever (pass_no EqvJoin01.TM1252.eqv (neg NG_v1_Part02.nonhalt13013))) :::
    (forever (neg FractalMisc.TM1.nonhalt)) :::
    (forever (neg CTLv2_Tail.nonhalt618)) :::
    (forever (pass_no EqvJoin03.TM4196.eqv (neg CTLv2_Tail.nonhalt618))) :::
    (one (pass EqvJoin03.TM4197.eqv (at_slot (slot RWLAccHaltv3_Part07.tm762))) eq_refl) :::
    (one (pass EqvJoin03.TM4198.eqv (at_slot (slot RWLAccHaltv3_Part07.tm762))) eq_refl) :::
    (one (pass EqvJoin03.TM4199.eqv (at_slot (slot RWLAccHaltv3_Part07.tm762))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12372)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM153.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2538.eqv) (at_slot (slot RWLAccHaltv4_Part01.tm242)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM532.eqv) (root (one (decided_at 1 D eq_refl) eq_refl))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM61.eqv (pass_no Eqv_v3.TM62.eqv (neg FractalType7.TM4.nonhalt)))) :::
    (forever (neg CGASv1.nonhalt16)) :::
    (forever (pass_no Eqv_v2.TM478.eqv (pass_no Eqv_v3.TM395.eqv (pass_no Eqv_v3.TM396.eqv (neg CGASv4.TM4.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1449.eqv (pass_no Eqv_v3.TM396.eqv (neg CGASv4.TM4.nonhalt)))) :::
    (forever (neg Indv6.tm135)) :::
    (one (pass Eqv_v3.TM143.eqv (pass Eqv_v3.TM144.eqv (pass Eqv_v3.TM145.eqv (pass Eqv_v3.TM146.eqv (pass Eqv_v3.TM147.eqv (root k11024)))))) eq_refl) :::
    (one (pos CubicMess_v2_Short.TM6.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM273.eqv (neg RWL_mod_v4.nonhalt74999))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1175)) eq_refl) :::
    (one (pass EqvJoin03.TM3073.eqv (at_slot (slot RWLAccHaltv1.tm1175))) eq_refl) :::
    (one (pass EqvJoin03.TM4200.eqv (at_slot (slot RWLAccHaltv3_Part07.tm762))) eq_refl) :::
    (one (pass EqvJoin04.TM4201.eqv (at_slot (slot RWLAccHaltv3_Part07.tm762))) eq_refl) :::
    (one (pass EqvJoin03.TM3074.eqv (at_slot (slot RWLAccHaltv1.tm1175))) eq_refl) :::
    (one (pass EqvJoin03.TM3075.eqv (at_slot (slot RWLAccHaltv1.tm1175))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Only_tm769.tm769)) eq_refl) :::
    (one (pass Eqv_v2.TM33.eqv (pass (@iff_sym _ _ Eqv_v2.TM154.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2229.eqv) (pass Eqv_v2.TM1741.eqv (at_slot (slot RWLAccHaltv3_Only_tm769.tm769)))))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm18)) eq_refl) :::
    (one (pass Eqv_v2.TM2275.eqv (at_slot (slot RWLAccHaltv3_Part02.tm659))) eq_refl) :::
    (forever (neg CTLv1.nonhalt24277)) :::
    (one (pass EqvJoin03.TM3076.eqv (pos SOBCv3.TM7.halt)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm519)) eq_refl) :::
    k11024 :::
    (forever (neg Indv4_Part02.nonhalt17)) :::
    (forever (neg TCv1_Part01.tm7)) :::
    (forever (neg TCv1_Part01.tm257)) :::
    (forever (pass_no Eqv_v2.TM2186.eqv (neg Loop4Mono.TM41.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1278.eqv) (neg CPS_LRU_v4.nonhalt60081))) :::
    (one (pos M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF.TM1.halt) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt62763)) :::
    (forever (pass_no EqvJoin04.TM5145.eqv (neg RWL_mod_v5_Part03.nonhalt76814))) :::
    (one (pos CCAv1.TM1.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm324)) eq_refl) :::
    (one (pass EqvJoin03.TM3077.eqv (at_slot (slot RWLAccHaltv3_Part01.tm324))) eq_refl) :::
    (one (pass EqvJoin04.TM4771.eqv (at_slot (slot RWLAccHaltv3_Part01.tm324))) eq_refl) :::
    (one (pass EqvJoin03.TM3078.eqv (pass EqvJoin04.TM4771.eqv (at_slot (slot RWLAccHaltv3_Part01.tm324)))) eq_refl) :::
    (one (pass EqvJoin03.TM3079.eqv (pass EqvJoin04.TM4771.eqv (at_slot (slot RWLAccHaltv3_Part01.tm324)))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm61)) eq_refl) :::
    (forever (neg TCv1_Part02.tm356)) :::
    (forever (neg TranslatedBellv5.TM1.nonhalt)) :::
    (one (pass Eqv_v3.TM144.eqv (pass Eqv_v3.TM145.eqv (pass Eqv_v3.TM146.eqv (pass Eqv_v3.TM147.eqv (root k11024))))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3080.eqv (neg SBCv2.nonhalt5))) :::
    (forever (neg FARv1_Part02.nonhalt129)) :::
    (forever (neg CTLv1.nonhalt20220)) :::
    (one (at_slot (slot RWLAccHaltv8_Part02_tm29.tm29)) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt198)) :::
    (forever (pass_no EqvJoin04.TM4202.eqv (neg CTLv2_Part03.nonhalt198))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt26)) ::: nilC).
Qed.

Lemma part034
    (k11064 : Known (TM_from_str (List.nth 14 block034 "")))
    (k11074 : Known (TM_from_str (List.nth 24 block034 "")))
    (k11150 : Known (TM_from_str (List.nth 100 block034 "")))
    (k11151 : Known (TM_from_str (List.nth 101 block034 "")))
    (k11153 : Known (TM_from_str (List.nth 103 block034 "")))
    (k11155 : Known (TM_from_str (List.nth 105 block034 "")))
    (k11205 : Known (TM_from_str (List.nth 155 block034 "")))
    (k11209 : Known (TM_from_str (List.nth 159 block034 "")))
    (k11227 : Known (TM_from_str (List.nth 177 block034 "")))
    (k5206 : Known (TM_from_str (List.nth 86 block075 "")))
    (k14835 : Known (TM_from_str (List.nth 125 block013 "")))
    (k12684 : Known (TM_from_str (List.nth 95 block024 "")))
    (k11335 : Known (TM_from_str (List.nth 285 block034 "")))
    (k11337 : Known (TM_from_str (List.nth 287 block034 "")))
    (k11341 : Known (TM_from_str (List.nth 291 block034 "")))
    (k11346 : Known (TM_from_str (List.nth 296 block034 "")))
    (k10451 : Known (TM_from_str (List.nth 70 block038 "")))
    (k10776 : Known (TM_from_str (List.nth 9 block035 ""))) : Covers (List.map TM_from_str block034).
Proof.
  exact (
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3100.eqv) (neg RWL_mod_v5_Part04.nonhalt77088))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm58)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm490)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1375.eqv (neg CTLv1.nonhalt21132))) :::
    (forever (neg NG_v1_Part01.nonhalt8090)) :::
    (one (pos SOBCv7.TM74.halt) eq_refl) :::
    (one (pass EqvJoin03.TM3081.eqv (at_slot (slot RWLAccHaltv2_First.tm58))) eq_refl) :::
    (forever (neg HLv1_native.nonhalt7)) :::
    (forever (neg PR_SOC.TM5.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM38.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM3.eqv (neg SOMDC_Class1.TM38.nonhalt))) :::
    (forever (neg SOMDC_Class1.TM53.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM2.eqv (neg SOMDC_Class1.TM53.nonhalt))) :::
    (forever (neg PR_SOMDC_Class1.TM5.nonhalt)) :::
    k11064 :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm521)) eq_refl) :::
    (one (pass EqvJoin04.TM4203.eqv (at_slot (slot RWLAccHaltv3_Part02.tm521))) eq_refl) :::
    (forever (neg SOBCv2.TM6.nonhalt)) :::
    (forever (neg TCv1_Part01.tm345)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm443)) eq_refl) :::
    (one (pass EqvJoin03.TM3082.eqv (at_slot (slot RWLAccHaltv3_Part02.tm443))) eq_refl) :::
    (forever (neg FractalMisc.TM12.nonhalt)) :::
    (one (pos SOBCv7.TM75.halt) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm75)) eq_refl) :::
    k11074 :::
    (forever (neg CTLv1.nonhalt23443)) :::
    (forever (neg NG_v1_Part02.nonhalt12843)) :::
    (forever (neg CTLv1.nonhalt12163)) :::
    (forever (neg CTLv1.nonhalt11635)) :::
    (forever (neg NG_v1_Part01.nonhalt12280)) :::
    (one (pass Eqv_v2.TM1155.eqv (pass Eqv_v3.TM235.eqv (pass Eqv_v3.TM236.eqv (pos SOTCv1.TM5.halt)))) eq_refl) :::
    (forever (neg CTLv2_Tail.nonhalt616)) :::
    (forever (neg NG_v1_Part01.nonhalt11294)) :::
    (forever (pass_no EqvJoin03.TM3083.eqv (neg SOBCv2.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3084.eqv (neg SOBCv2.TM6.nonhalt))) :::
    (forever (neg CTLv1.nonhalt9667)) :::
    (forever (neg RWL_mod_v2.nonhalt33553)) :::
    (forever (neg NG_v1_Part03.nonhalt13640)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm9_tm10.tm10)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt74478)) :::
    (forever (neg Loop4v4.TM24.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76282)) :::
    (one (pos SOTCv1.TM5.halt) eq_refl) :::
    (one (pass Eqv_v3.TM235.eqv (pass Eqv_v3.TM236.eqv (pos SOTCv1.TM5.halt))) eq_refl) :::
    (forever (neg TCv1_Part01.tm303)) :::
    (forever (neg SOMDCv5.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt10307)) :::
    (forever (pass_no Eqv_v2.TM434.eqv (pass_no EqvJoin02.TM2056.eqv (neg SBCv3.TM94.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM41.eqv) (pass_no EqvJoin02.TM2088.eqv (neg SBCv3.TM94.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2410.eqv) (pass_no EqvJoin02.TM2055.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1312.eqv) (pass_no EqvJoin02.TM2092.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))))))) :::
    (forever (pass_no Eqv_v2.TM2219.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3093.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1644.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3094.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM549.eqv) (pass_no EqvJoin04.TM4440.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1572.eqv) (pass_no EqvJoin04.TM4442.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))) :::
    (one (pass EqvJoin03.TM3085.eqv (pos SOBCv7.TM75.halt)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt66772)) :::
    (forever (neg CTLv2_Part09.nonhalt527)) :::
    (forever (neg FractalType1v2.nonhalt14)) :::
    (forever (neg CTLv1.nonhalt21075)) :::
    (forever (pass_no EqvJoin03.TM3086.eqv (neg NG_v1_Part01.nonhalt10305))) :::
    (forever (neg NG_v1_Part02.nonhalt12615)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1996)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68637)) :::
    (forever (neg NG_v1_Part02.nonhalt12836)) :::
    (forever (pass_no EqvJoin02.TM1787.eqv (neg NG_v1_Part02.nonhalt12836))) :::
    (forever (neg RWL_mod_v4.nonhalt73458)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3087.eqv) (neg RWL_mod_v4.nonhalt75335))) :::
    (forever (neg RWL_mod_v4.nonhalt75335)) :::
    (forever (pass_no EqvJoin01.TM274.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3087.eqv) (neg RWL_mod_v4.nonhalt75335)))) :::
    (forever (pass_no EqvJoin01.TM275.eqv (pass_no EqvJoin02.TM1787.eqv (neg NG_v1_Part02.nonhalt12836)))) :::
    (forever (neg TCv1_Part01.tm313)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77280)) :::
    (forever (pass_no EqvJoin01.TM1186.eqv (neg CTLv2_Tail.nonhalt641))) :::
    (forever (neg TCv1_Part01.tm171)) :::
    (forever (neg RWL_mod_v4.nonhalt67302)) :::
    (forever (pass_no EqvJoin01.TM276.eqv (neg NG_v1_Part02.nonhalt12836))) :::
    (forever (neg NG_v1_Part02.nonhalt13059)) :::
    (one (pos CCA9.TM28.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1022)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1318.eqv (neg Indv7.tm4))) :::
    (one (pass EqvJoin01.TM1357.eqv (at_slot (slot RWLAccHaltv5.tm411))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm368)) eq_refl) :::
    (one (pass Eqv_v2.TM472.eqv (pos SOBLv1.TM1.halt)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM277.eqv (pass_no EqvJoin02.TM1781.eqv (neg NG_v1_Part01.nonhalt10068)))) :::
    (forever (pass_no EqvJoin01.TM278.eqv (pass_no EqvJoin03.TM3053.eqv (neg RWL_mod_v4.nonhalt74999)))) :::
    (forever (pass_no EqvJoin01.TM279.eqv (pass_no EqvJoin03.TM3054.eqv (neg RWL_mod_v4.nonhalt74999)))) :::
    (forever (pass_no EqvJoin01.TM280.eqv (neg NG_v1_Part01.nonhalt10068))) :::
    (one (pass Eqv_v2.TM391.eqv (at_slot (slot RWLAccHaltv3_Part03.tm690))) eq_refl) :::
    (forever (neg PR_LongTranslatedCycler.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1636.eqv (neg S18.TM1.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt13051)) :::
    (forever (neg CTLv2_Tail.nonhalt658)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76276)) :::
    (forever (neg CTLv1.nonhalt12651)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm59)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm9)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13320)) :::
    (forever (neg NG_v1_Part02.nonhalt13306)) :::
    (one (pass EqvJoin04.TM4204.eqv (pos SOBCv7.TM74.halt)) eq_refl) :::
    k11150 :::
    k11151 :::
    (one (pass EqvJoin04.TM4886.eqv (pos SOBCv7.TM74.halt)) eq_refl) :::
    k11153 :::
    (forever (pass_no EqvJoin04.TM4205.eqv (neg CPS_LRU_v4.nonhalt66772))) :::
    k11155 :::
    (forever (neg FARv1_Part01.nonhalt57)) :::
    (one (at_slot (slot RWLAccHaltv5.tm307)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12627)) :::
    (one (pass EqvJoin02.TM1788.eqv (at_slot (slot RWLAccHaltv3_Part03.tm690))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm145)) eq_refl) :::
    (forever (neg SOC_4_4_v2.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3088.eqv (neg SOC_4_4_v2.TM1.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt71705)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm27)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12461)) :::
    (forever (pass_no EqvJoin01.TM281.eqv (neg RWL_mod_v4.nonhalt74478))) :::
    (forever (neg Sk1Class2_v1.TM4.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt75670)) :::
    (one (pos SOBCv8.TM15.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1037.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM486.eqv) (pass_no EqvJoin02.TM2090.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3089.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM587.eqv (pass_no EqvJoin02.TM2091.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1436.eqv) (pass_no EqvJoin02.TM2057.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))))))) :::
    (forever (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3091.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3092.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no EqvJoin02.TM1789.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5086.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM2410.eqv) (pass_no EqvJoin02.TM2055.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))))))))) :::
    (forever (pass_no Eqv_v2.TM1674.eqv (pass_no EqvJoin02.TM1453.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4652.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1428.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2410.eqv) (pass_no EqvJoin02.TM2055.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))))) :::
    (forever (pass_no Eqv_v2.TM1379.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1312.eqv) (pass_no EqvJoin02.TM2092.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3093.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3094.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (forever (neg NG_v1_Part02.nonhalt12630)) :::
    (forever (pass_no Eqv_v2.TM849.eqv (neg SBCv3.TM103.nonhalt))) :::
    (forever (neg CPS_LRU_v4.nonhalt62552)) :::
    (forever (pass_no EqvJoin01.TM282.eqv (neg NG_v1_Part02.nonhalt12615))) :::
    (forever (pass_no EqvJoin04.TM4206.eqv (neg NG_v1_Part02.nonhalt12630))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1272.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4652.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))) :::
    (one (pass Eqv_v2.TM291.eqv (pos BECv10.TM5.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM2006.eqv (pass Eqv_v3.TM558.eqv (pos BECv10.TM5.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM1591.eqv (pass (@iff_sym _ _ Eqv_v2.TM248.eqv) (pass Eqv_v3.TM605.eqv (pos BECv10.TM5.halt)))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4208.eqv) (neg CPS_LRU_v3.nonhalt55611))) :::
    (forever (pass_no EqvJoin04.TM4207.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4208.eqv) (neg CPS_LRU_v3.nonhalt55611)))) :::
    (forever (neg CPS_LRU_v3.nonhalt55611)) :::
    (forever (pass_no EqvJoin04.TM4772.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4208.eqv) (neg CPS_LRU_v3.nonhalt55611)))) :::
    (forever (neg CPS_LRU_v3.nonhalt59959)) :::
    (forever (neg Loop4Mono.TM25.nonhalt)) :::
    (forever (neg SBCv6.TM20.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM501.eqv (neg RWL_mod_v4.nonhalt75699))) :::
    (forever (pass_no EqvJoin01.TM502.eqv (pass_no EqvJoin04.TM4567.eqv (neg CTLv1.nonhalt24116)))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm28)) eq_refl) :::
    k11205 :::
    (one (pass EqvJoin03.TM3095.eqv (pos SOBCv3.TM6.halt)) eq_refl) :::
    (one (pass EqvJoin01.TM629.eqv (pass EqvJoin02.TM2113.eqv (at_slot (slot RWLAccHaltv3_Part02.tm612)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1209.eqv (neg CTLv2_Part08.nonhalt503))) :::
    k11209 :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5101.eqv) (pass_no Eqv_v2.TM1020.eqv (neg CTLv2_Part08.nonhalt503))))) :::
    (forever (pass_no EqvJoin01.TM904.eqv (pass_no EqvJoin02.TM2127.eqv (neg RWL_mod_v5_Part04.nonhalt77161)))) :::
    (one (pass EqvJoin03.TM3096.eqv (pos SOBCv3.TM6.halt)) eq_refl) :::
    (one (pass EqvJoin01.TM630.eqv (pass EqvJoin02.TM2110.eqv (at_slot (slot RWLAccHaltv3_Part02.tm612)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm63)) eq_refl) :::
    (forever (neg CTLv1.nonhalt6848)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77012)) :::
    (forever (neg CTLv1.nonhalt22185)) :::
    (one (pass EqvJoin04.TM4209.eqv (at_slot (slot RWLAccHaltv3_Part02.tm519))) eq_refl) :::
    (one (pass EqvJoin03.TM3097.eqv (pos SOBCv3.TM7.halt)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm510)) eq_refl) :::
    (one (pass EqvJoin04.TM4210.eqv (at_slot (slot RWLAccHaltv3_Part02.tm510))) eq_refl) :::
    (one (pass EqvJoin03.TM3098.eqv (pos SOBCv3.TM7.halt)) eq_refl) :::
    (one (pass EqvJoin04.TM4211.eqv (at_slot (slot RWLAccHaltv3_Part02.tm510))) eq_refl) :::
    (forever (neg Indv3_Part04.nonhalt1051)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm504)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM283.eqv (neg Indv3_Part04.nonhalt1051))) :::
    k11227 :::
    (forever (neg CTLv2_Tail.nonhalt644)) :::
    (forever (neg CTLv2_Tail.nonhalt646)) :::
    (forever (neg CTLv2_Tail.nonhalt647)) :::
    (forever (neg CTLv1.nonhalt195)) :::
    (forever (neg CTLv2_Part02.nonhalt56)) :::
    (forever (neg CTLv2_Tail.nonhalt655)) :::
    (forever (neg CTLv1.nonhalt24145)) :::
    (forever (neg CTLv2_Part02.nonhalt59)) :::
    (forever (neg CTLv2_Tail.nonhalt650)) :::
    (forever (neg CTLv2_Tail.nonhalt645)) :::
    (forever (neg CTLv2_Tail.nonhalt651)) :::
    (forever (neg CTLv2_Tail.nonhalt654)) :::
    (forever (neg CTLv2_Part02.nonhalt57)) :::
    (forever (neg CTLv2_Tail.nonhalt643)) :::
    (forever (neg CTLv2_Part02.nonhalt60)) :::
    (forever (neg CTLv2_Tail.nonhalt649)) :::
    (forever (neg NG_v1_Part02.nonhalt12904)) :::
    (forever (neg CTLv2_Part02.nonhalt67)) :::
    (forever (neg CTLv2_Part02.nonhalt63)) :::
    (forever (neg LongAccv1_Short.tm26)) :::
    (forever (pass_no EqvJoin01.TM942.eqv (neg IndBGAS_Part01.nonhalt65))) :::
    (forever (pass_no Eqv_v3.TM254.eqv (neg LongAccv1_Part02_tm28_tm29.tm29))) :::
    (forever (neg LongAccv1_Part02_tm28_tm29.tm29)) :::
    (one (pass EqvJoin01.TM1167.eqv (at_slot (slot RWLAccHaltv6.tm105))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1157)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm852)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm584)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM284.eqv (neg NG_v1_Part02.nonhalt12465))) :::
    (one (pass EqvJoin03.TM3099.eqv (at_slot (slot RWLAccHaltv1.tm584))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77285)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76539)) :::
    (forever (pass_no EqvJoin01.TM1027.eqv (pass_no EqvJoin02.TM2645.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112)))))) :::
    (forever (neg CTLv1.nonhalt18740)) :::
    (forever (pass_no EqvJoin01.TM1276.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM887.eqv) (pass_no EqvJoin01.TM922.eqv (neg NG_v1_Part01.nonhalt10899))))) :::
    (forever (pass_no EqvJoin01.TM1056.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76109)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77088)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75841)) :::
    (forever (pass_no Eqv_v2.TM2050.eqv (neg Loop4v1.TM33.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM285.eqv (pass_no EqvJoin03.TM3056.eqv (neg RWL_mod_v4.nonhalt74999)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3101.eqv) (neg SBCv2_6x2_solved.nonhalt82))) :::
    (forever (pass_no EqvJoin04.TM4534.eqv (neg SBCv2_6x2_solved.nonhalt60))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt86)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt82)) :::
    (forever (neg CTLv1.nonhalt24520)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77283)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm322)) eq_refl) :::
    (forever (neg TCv1_Part01.tm296)) :::
    (forever (neg CTLv2_Part03.nonhalt330)) :::
    (forever (pass_no Eqv_v2.TM339.eqv (neg BTCv3.TM12.nonhalt))) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM74.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM52.eqv) (pass Eqv_Misc.TM53.eqv (pass Eqv_v3.TM4.eqv (pass (@iff_sym _ _ Eqv_F11ShieldShort.F11Shield.eqv) (root k5206)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM52.eqv) (pass Eqv_Misc.TM53.eqv (pass Eqv_v3.TM4.eqv (pass (@iff_sym _ _ Eqv_F11ShieldShort.F11Shield.eqv) (root k5206))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM285.eqv) (root (one (pass Eqv_v2.TM285.eqv (pos Stack15.TM15.halt)) eq_refl))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM631.eqv (neg Indv1.nonhalt962))) :::
    (forever (neg CTLv1.nonhalt20151)) :::
    (forever (pass_no EqvJoin01.TM632.eqv (pass_no EqvJoin03.TM3630.eqv (neg Indv1.nonhalt962)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76756)) :::
    (forever (neg NG_v1_Part03.nonhalt13419)) :::
    (forever (neg NG_v1_Part01.nonhalt10714)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77288)) :::
    (forever (pass_no EqvJoin01.TM286.eqv (pass_no EqvJoin03.TM4184.eqv (neg CTLv2_Part03.nonhalt348)))) :::
    (forever (neg Indv3_Part03.nonhalt631)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76003)) :::
    (forever (pass_no Eqv_v2.TM2366.eqv (neg Indv5_Part01.nonhalt30))) :::
    (forever (pass_no EqvJoin01.TM633.eqv (neg Indv3_Part04.nonhalt1142))) :::
    (forever (neg BGASv2.TM22.nonhalt)) :::
    (forever (neg BGASv2.TM29.nonhalt)) :::
    (forever (neg Indv1.nonhalt823)) :::
    (forever (pass_no Eqv_v2.TM584.eqv (neg HLv2_Part01.nonhalt32))) :::
    (forever (neg IndBGAS_Part01.nonhalt71)) :::
    (one (pass EqvJoin04.TM4212.eqv (at_slot (slot RWLAccHaltv3_Part02.tm519))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77227)) :::
    (one (pos CCA9.TM29.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm407)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12982)) :::
    (forever (neg NG_v1_Part01.nonhalt11281)) :::
    (forever (neg NG_v1_Part02.nonhalt13140)) :::
    (forever (pass_no EqvJoin04.TM5097.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3118.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1795.eqv) (neg CPS_LRU_v4.nonhalt68294))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3102.eqv) (neg RWL_mod_v5_Part04.nonhalt77227))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3103.eqv) (neg RWL_mod_v5_Part04.nonhalt77227))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm8)) eq_refl) :::
    (one (pos SOBCv5.TM10.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1008)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4214.eqv (neg NG_v1_Part01.nonhalt11439))) :::
    (forever (neg SBCv8.TM5.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11564)) :::
    (one (at_slot (slot IndHaltv2.tm100)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12361)) :::
    (one (pass Eqv_Misc.TM57.eqv (root k14835)) eq_refl) :::
    (forever (neg IndBECv1.hlin.nonhalt5)) :::
    (forever (neg CTLv1.nonhalt14724)) :::
    (one (at_slot (slot RWLAccHaltv5.tm376)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm353)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt69255)) :::
    (forever (neg Indv6.tm295)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm196)) eq_refl) :::
    (one (pass Eqv_v2.TM1142.eqv (root k12684)) eq_refl) :::
    (one (pass EqvJoin03.TM3107.eqv (at_slot (slot RWLAccHaltv5.tm376))) eq_refl) :::
    (one (pass EqvJoin03.TM3108.eqv (at_slot (slot RWLAccHaltv5.tm376))) eq_refl) :::
    (one (pass EqvJoin03.TM3109.eqv (at_slot (slot RWLAccHaltv5.tm376))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM287.eqv) (pass_no EqvJoin01.TM635.eqv (pass_no EqvJoin03.TM2893.eqv (neg CTLv1.nonhalt11998))))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77275)) :::
    (forever (pass_no EqvJoin01.TM634.eqv (neg CTLv1.nonhalt11998))) :::
    (forever (pass_no EqvJoin01.TM635.eqv (pass_no EqvJoin03.TM2893.eqv (neg CTLv1.nonhalt11998)))) :::
    (one (at_slot (slot RWLAccHaltv8_Part02_tm27.tm27)) eq_refl) :::
    (forever (neg FractalType1v3.TM12.nonhalt)) :::
    (forever (neg FractalType1v3.TM14.nonhalt)) :::
    k11335 :::
    (forever (pass_no Eqv_v2.TM353.eqv (neg Loop4v1.TM59.nonhalt))) :::
    k11337 :::
    (forever (neg Loop4v4.TM23.nonhalt)) :::
    (one (pos TetraBell.TM2.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM905.eqv (neg CTLv1.nonhalt18113))) :::
    k11341 :::
    (forever (neg Loop4SSv1.TM8.nonhalt)) :::
    (forever (neg LongLoopv1.TM1.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm40)) eq_refl) :::
    (forever (neg LongLoopv1.TM2.nonhalt)) :::
    k11346 :::
    (forever (neg CTLv1.nonhalt33935)) :::
    (one (pass Eqv_v2.TM747.eqv (root k10451)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt45942)) :::
    (forever (neg CTLv1.nonhalt22384)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76785)) :::
    (forever (neg SOBCv2.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3110.eqv (neg SOBCv2.TM5.nonhalt))) :::
    (forever (neg NG_v1_Part03.nonhalt13614)) :::
    (forever (pass_no EqvJoin03.TM3111.eqv (neg SOBCv2.TM5.nonhalt))) :::
    (one (pos CCA9.TM30.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm806)) eq_refl) :::
    (forever (neg CTLv2_Part02.nonhalt40)) :::
    (forever (pass_no EqvJoin04.TM4215.eqv (neg CTLv2_Part02.nonhalt40))) :::
    (forever (pass_no EqvJoin01.TM1267.eqv (pass_no EqvJoin03.TM4023.eqv (neg CTLv1.nonhalt24428)))) :::
    (forever (pass_no EqvJoin01.TM1272.eqv (neg CTLv1.nonhalt24428))) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM860.eqv) (pass EqvJoin03.TM3263.eqv (pass (@iff_sym _ _ EqvJoin03.TM3262.eqv) (at_slot (slot RWLAccHaltv6.tm60))))) eq_refl) :::
    (forever (neg Loop4v1.TM59.nonhalt)) :::
    (one (pos TetraBell.TM4.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm371)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm13.tm14)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm15_tm15.tm15)) eq_refl) :::
    (one (pass Eqv_v2.TM1151.eqv (at_slot (slot RWLAccHaltv8_Part01_tm1.tm1))) eq_refl) :::
    (one (pass Eqv_v2.TM2015.eqv (pass (@iff_sym _ _ EqvJoin03.TM3273.eqv) (pass Eqv_v2.TM634.eqv (at_slot (slot RWLAccHaltv8_Part01_tm15_tm15.tm15))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm402)) eq_refl) :::
    (forever (neg Loop3v2.TM39.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm230)) eq_refl) :::
    (one (pass EqvJoin01.TM288.eqv (at_slot (slot RWLAccHaltv5.tm402))) eq_refl) :::
    (one (pass EqvJoin03.TM3112.eqv (at_slot (slot RWLAccHaltv4_Part01.tm230))) eq_refl) :::
    (forever (neg CTLv2_Part10_nonhalt578.nonhalt579)) :::
    (forever (neg CPS_LRU_v4.nonhalt64090)) :::
    (forever (neg Sk1Class2_v1.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt13216)) :::
    (one (pass EqvJoin03.TM3113.eqv (at_slot (slot RWLAccHaltv4_Part01.tm230))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1901.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4527.eqv) (neg FARv4.nonhalt19)))) :::
    (forever (pass_no EqvJoin02.TM1792.eqv (pass_no EqvJoin02.TM1901.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4527.eqv) (neg FARv4.nonhalt19))))) :::
    (forever (pass_no EqvJoin02.TM1793.eqv (pass_no EqvJoin02.TM1901.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4527.eqv) (neg FARv4.nonhalt19))))) :::
    (forever (neg SOCSS.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM636.eqv (neg RWL_mod_v5_First.nonhalt76690))) :::
    (one (pass Eqv_v3.TM529.eqv (pass Eqv_v3.TM530.eqv (pass Eqv_v3.TM531.eqv (root k10776)))) eq_refl) :::
    (one (pass Eqv_v2.TM1105.eqv (root k10776)) eq_refl) :::
    (one (pass Eqv_v3.TM530.eqv (pass Eqv_v3.TM531.eqv (root k10776))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt75913)) :::
    (forever (neg RWL_mod_v2.nonhalt31573)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm607)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4216.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm607))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4219.eqv (neg CTLv2_Part03.nonhalt198))) ::: nilC).
Qed.

Lemma part033
    (k863 : Known (TM_from_str (List.nth 51 block107 ""))) : Covers (List.map TM_from_str block033).
Proof.
  exact (
    (forever (neg CPS_LRU_v4.nonhalt64298)) :::
    (forever (neg Indv3_Part01.nonhalt167)) :::
    (forever (pass_no EqvJoin01.TM289.eqv (neg RWL_mod_v5_First.nonhalt76003))) :::
    (forever (pass_no EqvJoin01.TM290.eqv (neg Indv3_Part03.nonhalt631))) :::
    (forever (neg NG_v1_Part01.nonhalt9160)) :::
    (forever (pass_no EqvJoin01.TM291.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3058.eqv) (neg Indv3_Part02.nonhalt559)))) :::
    (forever (pass_no EqvJoin01.TM292.eqv (neg Indv3_Part02.nonhalt559))) :::
    (forever (pass_no EqvJoin01.TM293.eqv (neg Indv3_Part03.nonhalt824))) :::
    (forever (pass_no EqvJoin01.TM294.eqv (neg Indv3_Part01.nonhalt199))) :::
    (forever (pass_no EqvJoin01.TM295.eqv (pass_no EqvJoin02.TM1784.eqv (pass_no EqvJoin03.TM3059.eqv (neg Indv3_Part03.nonhalt824))))) :::
    (forever (pass_no EqvJoin01.TM296.eqv (neg Indv3_Part01.nonhalt203))) :::
    (forever (pass_no EqvJoin01.TM297.eqv (pass_no EqvJoin03.TM3060.eqv (neg Indv3_Part01.nonhalt199)))) :::
    (forever (pass_no EqvJoin01.TM298.eqv (pass_no EqvJoin03.TM3059.eqv (neg Indv3_Part03.nonhalt824)))) :::
    (forever (neg Indv5_Part01.nonhalt30)) :::
    (forever (neg CTLv1.nonhalt19679)) :::
    (forever (pass_no EqvJoin03.TM3114.eqv (pass_no EqvJoin04.TM5097.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3118.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1795.eqv) (neg CPS_LRU_v4.nonhalt68294)))))) :::
    (forever (neg M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt12134)) :::
    (forever (neg NG_v1_Part02.nonhalt13064)) :::
    (forever (neg NG_v1_Part02.nonhalt13272)) :::
    (forever (neg NG_v1_Part02.nonhalt13381)) :::
    (forever (neg NG_v1_Part01.nonhalt12115)) :::
    (one (pass EqvJoin02.TM1794.eqv (at_slot (slot UBRRBAHaltv2.tm8))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13132)) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4213.eqv) (at_slot (slot UBRRBAHaltv2.tm8))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68726)) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4217.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm607))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4218.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm607))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4220.eqv) (neg CPS_LRU_v4.nonhalt68726))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4773.eqv) (neg NG_v1_Part01.nonhalt12115))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm54)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11604)) :::
    (forever (neg NG_v1_Part02.nonhalt13121)) :::
    (forever (neg NG_v1_Part02.nonhalt13302)) :::
    (forever (neg CPS_LRU_v4.nonhalt68587)) :::
    (forever (neg NG_v1_Part01.nonhalt11968)) :::
    (forever (neg NG_v1_Part03.nonhalt13481)) :::
    (forever (neg NG_v1_Part02.nonhalt13347)) :::
    (forever (neg NG_v1_Part03.nonhalt13474)) :::
    (forever (neg NG_v1_Part02.nonhalt13248)) :::
    (forever (neg NG_v1_Part01.nonhalt11602)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1795.eqv) (neg CPS_LRU_v4.nonhalt68294))) :::
    (forever (neg NG_v1_Part02.nonhalt13345)) :::
    (forever (neg NG_v1_Part02.nonhalt13313)) :::
    (forever (pass_no EqvJoin01.TM299.eqv (neg NG_v1_Part02.nonhalt12982))) :::
    (forever (neg CPS_LRU_v4.nonhalt68294)) :::
    (forever (neg NG_v1_Part01.nonhalt11998)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3119.eqv) (neg NG_v1_Part02.nonhalt13313))) :::
    (forever (neg RWL_mod_v4.nonhalt69802)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3115.eqv) (neg NG_v1_Part01.nonhalt12134))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3104.eqv) (neg RWL_mod_v5_Part04.nonhalt77227))) :::
    (forever (neg CPS_LRU_v4.nonhalt68997)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3120.eqv) (neg NG_v1_Part02.nonhalt13313))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3117.eqv) (neg NG_v1_Part03.nonhalt13481))) :::
    (forever (neg NG_v1_Part03.nonhalt13423)) :::
    (forever (neg NG_v1_Part02.nonhalt13356)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3106.eqv) (neg NG_v1_Part01.nonhalt11281))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1791.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3102.eqv) (neg RWL_mod_v5_Part04.nonhalt77227)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3105.eqv) (neg RWL_mod_v5_Part04.nonhalt77227))) :::
    (forever (neg NG_v1_Part01.nonhalt12287)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3116.eqv) (neg NG_v1_Part01.nonhalt12134))) :::
    (forever (pass_no EqvJoin01.TM300.eqv (neg NG_v1_Part01.nonhalt11281))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4888.eqv) (neg NG_v1_Part02.nonhalt13313))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4887.eqv) (neg NG_v1_Part03.nonhalt13481))) :::
    (forever (neg NG_v1_Part02.nonhalt13378)) :::
    (forever (pass_no EqvJoin02.TM1796.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3120.eqv) (neg NG_v1_Part02.nonhalt13313)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3118.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1795.eqv) (neg CPS_LRU_v4.nonhalt68294)))) :::
    (forever (neg CTLv2_Part06_nonhalt395.nonhalt395)) :::
    (one (pass EqvJoin03.TM3121.eqv (at_slot (slot RWLAccHaltv1.tm741))) eq_refl) :::
    (one (pass EqvJoin01.TM301.eqv (at_slot (slot RWLAccHaltv1.tm741))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4221.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM612.eqv) (neg CSv1.TM11.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3122.eqv (neg RWL_mod_v5_First.nonhalt76277))) :::
    (forever (neg NG_v1_Part02.nonhalt12948)) :::
    (forever (pass_no EqvJoin04.TM4222.eqv (neg RRBAv4.tm1638))) :::
    (forever (pass_no Eqv_v2.TM6.eqv (neg BECv1_6x2_solved.nonhalt8))) :::
    (forever (neg FARv2.nonhalt15)) :::
    (forever (pass_no EqvJoin03.TM3123.eqv (neg RWL_mod_v5_First.nonhalt76680))) :::
    (forever (pass_no EqvJoin03.TM3124.eqv (neg RWL_mod_v5_First.nonhalt76680))) :::
    (forever (pass_no EqvJoin04.TM4223.eqv (neg RWL_mod_v5_Part03.nonhalt76902))) :::
    (forever (neg IndBGAS_Part02.nonhalt8)) :::
    (one (pass EqvJoin03.TM3125.eqv (at_slot (slot RRBAHaltv1_Short.tm80))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3126.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4948.eqv) (neg RRBAv9.tm15)))) :::
    (forever (neg SOC_2_4_v3.TM128.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3127.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (one (pass Eqv_v3.TM465.eqv (pass Eqv_v3.TM466.eqv (root k863))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3128.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (forever (pass_no EqvJoin03.TM3129.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM288.eqv) (pass_no EqvJoin02.TM2599.eqv (pass_no Eqv_v2.TM1683.eqv (neg CTLv2_Tail.nonhalt615))))) :::
    (forever (pass_no EqvJoin04.TM4224.eqv (neg NG_v1_Part01.nonhalt9920))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM594.eqv) (pass_no Eqv_v2.TM1695.eqv (pass_no Eqv.TM65.eqv (neg SOC_2_3_v4.TM181.nonhalt))))) :::
    (forever (pass_no EqvJoin01.TM783.eqv (neg CPS_LRU_v3.nonhalt56727))) :::
    (forever (pass_no Eqv_v2.TM1485.eqv (neg SOC_2_4_v3.TM134.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3130.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8))))) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm190)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23636)) :::
    (forever (pass_no EqvJoin03.TM3131.eqv (neg RWL_mod_v4.nonhalt67466))) :::
    (forever (pass_no EqvJoin03.TM3132.eqv (neg CTLv1.nonhalt22320))) :::
    (forever (neg FARv3.nonhalt208)) ::: nilC).
Qed.

Lemma part032
    (k11503 : Known (TM_from_str (List.nth 11 block032 "")))
    (k6514 : Known (TM_from_str (List.nth 47 block060 ""))) : Covers (List.map TM_from_str block032).
Proof.
  exact (
    (forever (neg CTLv1.nonhalt9402)) :::
    (forever (pass_no EqvJoin01.TM503.eqv (neg RRBAv5.tm904))) :::
    (forever (pass_no EqvJoin01.TM504.eqv (pass_no EqvJoin02.TM1964.eqv (neg RRBAv5.tm904)))) :::
    (forever (pass_no EqvJoin01.TM302.eqv (neg CTLv2_Part03.nonhalt358))) :::
    (forever (pass_no Eqv_v3.TM347.eqv (neg FARv1_Part01.nonhalt18))) :::
    (forever (neg FARv1_Part01.nonhalt18)) :::
    (one (pass EqvJoin03.TM3133.eqv (pass (@iff_sym _ _ EqvJoin03.TM2985.eqv) (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628))))) eq_refl) :::
    (one (pass EqvJoin03.TM3134.eqv (pass (@iff_sym _ _ EqvJoin03.TM2985.eqv) (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM505.eqv (pass_no EqvJoin02.TM2108.eqv (neg RRBAv5.tm904)))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm94)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt7)) :::
    k11503 :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76955)) :::
    (forever (neg NG_v1_Part03.nonhalt13585)) :::
    (forever (pass_no EqvJoin01.TM1367.eqv (neg NG_v1_Part02.nonhalt13211))) :::
    (forever (pass_no EqvJoin02.TM1415.eqv (pass_no EqvJoin01.TM1356.eqv (neg Indv3_Part02.nonhalt392)))) :::
    (forever (neg FractalInv_v2.TM5.nonhalt)) :::
    (one (pass Eqv_v2.TM661.eqv (root k6514)) eq_refl) :::
    (forever (neg CTLv1.nonhalt36852)) :::
    (forever (neg IndBGAS_Part01.nonhalt47)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm259)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3136.eqv) (pass EqvJoin03.TM3135.eqv (at_slot (slot RWLAccHaltv3_Part01.tm259)))) eq_refl) :::
    (one (pass EqvJoin03.TM3135.eqv (at_slot (slot RWLAccHaltv3_Part01.tm259))) eq_refl) :::
    (one (pass EqvJoin03.TM3137.eqv (at_slot (slot RWLAccHaltv3_Part01.tm259))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10663)) :::
    (forever (neg NG_v1_Part01.nonhalt11999)) :::
    (forever (neg Indv6.tm210)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76941)) :::
    (forever (pass_no EqvJoin03.TM3138.eqv (neg CPS_LRU_v4.nonhalt69072))) :::
    (forever (pass_no EqvJoin03.TM3139.eqv (neg CPS_LRU_v4.nonhalt69072))) :::
    (forever (pass_no EqvJoin01.TM639.eqv (neg RWL_mod_v5_First.nonhalt76122))) :::
    (forever (pass_no EqvJoin01.TM303.eqv (neg CTLv1.nonhalt18477))) :::
    (forever (pass_no EqvJoin01.TM304.eqv (pass_no EqvJoin02.TM2632.eqv (neg CTLv1.nonhalt18477)))) :::
    (forever (neg NG_v1_Part01.nonhalt11441)) :::
    (forever (neg RWL_mod_v4.nonhalt69231)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm41)) eq_refl) :::
    (one (pass EqvJoin03.TM3140.eqv (at_slot (slot UBRRBAHaltv2.tm41))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13583)) :::
    (forever (pass_no EqvJoin01.TM305.eqv (neg RWL_mod_v5_First.nonhalt75870))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76316)) :::
    (forever (pass_no EqvJoin03.TM3141.eqv (neg RWL_mod_v5_First.nonhalt76316))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2687)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23465)) :::
    (forever (pass_no EqvJoin03.TM3142.eqv (neg RWL_mod_v5_First.nonhalt76316))) :::
    (forever (neg BLECv1.TM21.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4225.eqv (neg SOC_3_3_v1.tm46))) :::
    (forever (pass_no Eqv_v2.TM560.eqv (neg SOC_3_3_v1.tm46))) :::
    (one (pass EqvJoin01.TM640.eqv (at_slot (slot RWLAccHaltv1.tm797))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM477.eqv (neg SBCv11.TM10c0.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM506.eqv (neg TCv1_Part01.tm349))) :::
    (forever (neg NG_v1_Part03.nonhalt13578)) :::
    (forever (pass_no Eqv_v2.TM2464.eqv (pass_no EqvJoin04.TM4864.eqv (neg BLECv1.TM6.nonhalt)))) :::
    (forever (neg CTLv1.nonhalt15365)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM314.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1622.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1940.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26))))))) :::
    (forever (neg CPS_LRU_v4.nonhalt62505)) :::
    (forever (pass_no EqvJoin03.TM3143.eqv (neg CPS_LRU_v4.nonhalt62505))) :::
    (forever (neg NG_v1_Part01.nonhalt8110)) :::
    (forever (pass_no EqvJoin04.TM4226.eqv (pass_no EqvJoin01.TM506.eqv (neg TCv1_Part01.tm349)))) :::
    (forever (pass_no EqvJoin04.TM4227.eqv (pass_no EqvJoin01.TM506.eqv (neg TCv1_Part01.tm349)))) :::
    (forever (neg SBCv7.TM8.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt15)) :::
    (forever (neg SBCv7.TM25.nonhalt)) :::
    (forever (neg SBCv11.TM10c0.nonhalt)) :::
    (forever (neg SBCv7.TM24.nonhalt)) :::
    (forever (neg SBCv7.TM12.nonhalt)) :::
    (forever (neg SBCv7.TM23.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4228.eqv (neg IndSBCv1.nonhalt15))) :::
    (forever (pass_no EqvJoin04.TM4229.eqv (neg SBCv7.TM24.nonhalt))) :::
    (forever (neg SBCv11.TM10c1.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4230.eqv (neg SBCv7.TM25.nonhalt))) :::
    (forever (neg SBCv7.TM7.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4231.eqv (neg IndSBCv1.nonhalt15))) :::
    (forever (neg FARv1_Only_nonhalt138.nonhalt138)) :::
    (forever (neg FIBv8.TM27.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM7.eqv (neg SBCv13.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3144.eqv (neg SBCv7.TM8.nonhalt))) :::
    (forever (neg SBCv11.TM10c2.nonhalt)) :::
    (forever (neg SBCv7.TM36.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt37)) :::
    (forever (neg SBCv7.TM6.nonhalt)) :::
    (forever (neg SBCv7.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4232.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26))))) :::
    (forever (neg SBCv7.TM20.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3145.eqv (neg SBCv7.TM8.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26))) :::
    (forever (pass_no EqvJoin04.TM4234.eqv (neg SBCv7.TM20.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM545.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1940.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26)))))) :::
    (forever (pass_no Eqv_v3.TM476.eqv (neg SBCv11.TM10c2.nonhalt))) :::
    (forever (neg SBCv11.TM10d.nonhalt)) :::
    (forever (neg CTLv1.nonhalt10640)) ::: nilC).
Qed.
