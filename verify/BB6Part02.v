From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import BB6Increment.
From BusyCoq Require BC BECv10 BECv1_6x2_solved BECv4 BECv6 BGSB.
From BusyCoq Require BLECv1 BLECv3 BLv1 BLv2 BTCv3 CCA3.
From BusyCoq Require CCA9 CGASv1 CGASv2 CPS_LRU_v3 CPS_LRU_v4 CSv1.
From BusyCoq Require CSv2 CTLCertv1 CTLv1 CTLv2_Part01 CTLv2_Part02 CTLv2_Part03.
From BusyCoq Require CTLv2_Part04 CTLv2_Part05 CTLv2_Part08 CTLv2_Part09 CTLv2_Part10_nonhalt570 CTLv2_Part10_nonhalt578.
From BusyCoq Require CTLv2_Part10_nonhalt585 CTLv2_Tail ChaoticFractalOthers_v1_Fast_Shift CounterClass1.CounterClass1 CounterClass3v1 CounterClass3v2.
From BusyCoq Require CounterFinned Cubic50 CubicCapHalt_halt13 CubicCapHalt_halt46_halt46 CubicCapLoop CubicCupHalt_halt1.
From BusyCoq Require CubicMachines_Cubic1718 CubicMess_v2_Short Eqv EqvJoin01 EqvJoin02 EqvJoin03.
From BusyCoq Require EqvJoin04 Eqv_F11ShieldShort Eqv_Misc Eqv_Misc_v2 Eqv_RegularPairs Eqv_WordPairs.
From BusyCoq Require Eqv_v2 Eqv_v3 Eqv_v4 FARv1_Part01 FARv1_Part02 FARv1_Part03_nonhalt139.
From BusyCoq Require FARv2 FARv3 FARv4 FIB FIBv5 FIBv7.
From BusyCoq Require Fast23 FractalBEC FractalMisc FractalType0 FractalType1v1_6x2_solved FractalType1v2.
From BusyCoq Require FractalType1v3 FractalType1v4 FractalType1v5 FractalType2 FractalType5v1 FractalType5v2.
From BusyCoq Require FractalType7v2 FractalType7v3 HLv1_native HLv2_Part01 HLv3 Halt_1RB1LB_1RC0RD.
From BusyCoq Require IndBECv1 IndBGAS_Part01 IndBGAS_Part02 IndSBCv1 Indv1 Indv3_Part01.
From BusyCoq Require Indv3_Part02 Indv3_Part03 Indv3_Part04 Indv3_Part05 Indv4_Part01 Indv4_Part02.
From BusyCoq Require Indv4_Part03 Indv5_Part01 Indv5_Part02 Indv6 Indv7 InfiniteRect_v1.
From BusyCoq Require LMv2 LongAccHaltv1_Part01_tm1 LongAccHaltv1_Part01_tm11 LongAccHaltv1_Part01_tm12_tm12 LongAccHaltv1_Part01_tm17 LongAccv1_Part01_tm1.
From BusyCoq Require LongLoopv1 LongLoopv2 LongLoopv3_Short LongLoopv3_TM1 LongLoopv3_TM4 LongLoopv3_TM6.
From BusyCoq Require LongLoopv3_TM7 Loop11 Loop3v2 Loop4Mono Loop4Mono_v2 Loop4Mono_v3.
From BusyCoq Require Loop4Mono_v4 Loop4SSv1 Loop4v1 Loop4v4 M_1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1LAHHH M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.
From BusyCoq Require M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.
From BusyCoq Require M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF M_1RBHHH_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA NG_v1_Part01 NG_v1_Part02.
From BusyCoq Require NG_v1_Part03 NG_v1_Part04 Others_v2 PR143_145BEC PR144Loop4Mono PR64Counter.
From BusyCoq Require PR72_73Check PR_BellLike PR_ChaoticAckBell PR_ChaoticBell4 PR_LongTranslatedCycler_Siblings PR_Loop4Mono.
From BusyCoq Require PR_SBC PR_Sk1Class1 QuadraticMess30 Queue20 RRBAHaltv1_Part03_tm62 RRBAHaltv1_Short.
From BusyCoq Require RRBAv1_Part01 RRBAv1_Part02 RRBAv2 RRBAv3 RRBAv4 RRBAv5.
From BusyCoq Require RWLAccHaltv1 RWLAccHaltv2_First RWLAccHaltv2_Last RWLAccHaltv3_Only_tm769 RWLAccHaltv3_Part01 RWLAccHaltv3_Part02.
From BusyCoq Require RWLAccHaltv3_Part03 RWLAccHaltv3_Part04 RWLAccHaltv3_Part05 RWLAccHaltv3_Part08 RWLAccHaltv4_Part02 RWLAccHaltv5.
From BusyCoq Require RWLAccHaltv6 RWLAccHaltv7_Part01_tm29 RWLAccHaltv7_Part01_tm3 RWLAccHaltv7_Part02_tm24 RWLAccHaltv8_Part01_tm13 RWLAccHaltv8_Part01_tm3_tm3.
From BusyCoq Require RWLAccHaltv8_Part01_tm3_tm4 RWLAccHaltv8_Part01_tm5_tm5 RWLAccHaltv8_Part01_tm9_tm10 RWLAccHaltv9_Part01_tm16_tm16 RWLAccHaltv9_Part02_tm32 RWLAccHaltv9_Short.
From BusyCoq Require RWLAcc_v2_Part01 RWL_mod_v2 RWL_mod_v3 RWL_mod_v4 RWL_mod_v5_First RWL_mod_v5_Part03.
From BusyCoq Require RWL_mod_v5_Part04 RWL_mod_v5_Part05 Rewrite106 S2M_1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RBHHH SBCv10 SBCv1_6x2_solved.
From BusyCoq Require SBCv2 SBCv2_6x2_solved SBCv3 SBCv4 SBCv5 SBCv6.
From BusyCoq Require SBCv6a SBCv7 SBCv8 SBCv9 SOBC157 SOBCv3.
From BusyCoq Require SOC6 SOCSSv3 SOC_2_3_v1 SOC_2_3_v2 SOC_2_3_v4 SOC_2_3_v5.
From BusyCoq Require SOC_2_4_v3 SOC_2_4_v4 SOC_2_4_v7 SOC_2_4_v8 SOC_3_3_v2 SOC_3_3_v3.
From BusyCoq Require SOC_4_4 SOCv1_6x2_solved SOCv2_6x2_solved SOMDCv1 SOMDCv10 SOMDCv2.
From BusyCoq Require SOMDCv4 SOMDCv6 Sk17 Sk1Machines_v2 Sk1like_TC_v1 SqrBell.
From BusyCoq Require SqrtSk17Like SqrtSk17Like_v4 SqrtSk17Like_v5 TCv1_Part01 TCv2_Part01 TCv2_Part03.
From BusyCoq Require TCv2_Part05 TCv2_Part06 TCv3 TetraBell TranslatedBell UBRRBAHaltv1.
From BusyCoq Require UBRRBAHaltv2.

Local Infix ":::" := S2Core.add (at level 60, right associativity).

Lemma part095
    (k1888 : Known (TM_from_str (List.nth 4 block095 "")))
    (k9682 : Known (TM_from_str (List.nth 276 block042 "")))
    (D : IncrementDecided)
    (k12203 : Known (TM_from_str (List.nth 84 block026 ""))) : Covers (List.map TM_from_str block095).
Proof.
  exact (
    (forever (neg FractalType1v5.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM414.eqv (neg CTLv1.nonhalt2486))) :::
    (forever (pass_no EqvJoin01.TM415.eqv (pass_no EqvJoin04.TM5013.eqv (neg CTLv1.nonhalt2486)))) :::
    (forever (pass_no EqvJoin01.TM416.eqv (pass_no EqvJoin02.TM1989.eqv (neg CTLv1.nonhalt2486)))) :::
    k1888 :::
    (one (pass Eqv_v2.TM731.eqv (root k9682)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77110)) :::
    (one (pass Eqv_v2.TM82.eqv (pass (@iff_sym _ _ Eqv_v2.TM532.eqv) (root (one (decided_at 1 D eq_refl) eq_refl)))) eq_refl) :::
    (subtree1892 k12203) :::
    (forever (neg NG_v1_Part03.nonhalt13646)) :::
    (forever (neg CPS_LRU_v3.nonhalt58252)) :::
    (forever (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM200.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4271.eqv) (pass_no Eqv_v2.TM2468.eqv (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37)))))) :::
    (forever (pass_no Eqv_v2.TM701.eqv (pass_no EqvJoin04.TM4272.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4271.eqv) (pass_no Eqv_v2.TM2468.eqv (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37))))))) :::
    (forever (pass_no Eqv_v2.TM2119.eqv (pass_no EqvJoin04.TM4273.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4271.eqv) (pass_no Eqv_v2.TM2468.eqv (pass_no EqvJoin04.TM5156.eqv (neg FractalType1v1_6x2_solved.nonhalt37))))))) :::
    (forever (pass_no Eqv_v2.TM1445.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM753.eqv) (pass_no EqvJoin04.TM5023.eqv (neg BECv1_6x2_solved.nonhalt84))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm612)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3718.eqv (neg SBCv4.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM493.eqv (neg HLv2_Part01.nonhalt50))) :::
    (one (pass EqvJoin02.TM2110.eqv (at_slot (slot RWLAccHaltv3_Part02.tm612))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2111.eqv (neg SBCv2_6x2_solved.nonhalt33))) :::
    (forever (pass_no EqvJoin02.TM2112.eqv (neg SBCv2_6x2_solved.nonhalt33))) :::
    (one (pass EqvJoin02.TM2113.eqv (at_slot (slot RWLAccHaltv3_Part02.tm612))) eq_refl) :::
    (forever (neg SBCv2_6x2_solved.nonhalt182)) :::
    (forever (pass_no Eqv_v2.TM498.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2142.eqv) (pass_no EqvJoin03.TM3939.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3938.eqv) (pass_no Eqv_v2.TM2159.eqv (neg SBCv2_6x2_solved.nonhalt182))))))) :::
    (forever (neg NG_v1_Part02.nonhalt12664)) :::
    (forever (pass_no Eqv_v2.TM126.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2215.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3938.eqv) (pass_no Eqv_v2.TM2159.eqv (neg SBCv2_6x2_solved.nonhalt182)))))) :::
    (forever (neg NG_v1_Part01.nonhalt11569)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76698)) :::
    (forever (neg IndBGAS_Part01.nonhalt90)) :::
    (one (pass Eqv_v2.TM2077.eqv (at_slot (slot RWLAccHaltv7_Part01_tm29.tm35))) eq_refl) :::
    (one (pass EqvJoin03.TM3719.eqv (at_slot (slot RRBAHaltv1_Part03_tm62.tm32))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm744)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm38)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv9_Part01_tm16_tm16.tm16)) eq_refl) :::
    (forever (neg Loop4Mono.TM28.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2116.eqv) (neg NG_v1_Part02.nonhalt12746))) :::
    (forever (neg NG_v1_Part02.nonhalt12746)) :::
    (forever (neg BECv4.TM4.nonhalt)) :::
    (one (pass EqvJoin02.TM1460.eqv (at_slot (slot RWLAccHaltv9_Short.tm5))) eq_refl) :::
    (one (pass Eqv_v2.TM1333.eqv (pass (@iff_sym _ _ EqvJoin02.TM1679.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2534.eqv) (pass EqvJoin03.TM3680.eqv (at_slot (slot RWLAccHaltv9_Short.tm5)))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm64)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1936)) eq_refl) ::: nilC).
Qed.

Lemma part094
    (k1947 : Known (TM_from_str (List.nth 20 block094 "")))
    (k1971 : Known (TM_from_str (List.nth 44 block094 "")))
    (k1975 : Known (TM_from_str (List.nth 48 block094 "")))
    (k1981 : Known (TM_from_str (List.nth 54 block094 "")))
    (D : IncrementDecided) : Covers (List.map TM_from_str block094).
Proof.
  exact (
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2790.eqv) (pass_no Eqv_v2.TM2353.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2603.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1621.eqv) (neg SBCv2_6x2_solved.nonhalt4)))))) :::
    (one (at_slot (slot RWLAccHaltv9_Part02_tm32.tm32)) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt506)) :::
    (forever (neg NG_v1_Part01.nonhalt12285)) :::
    (forever (neg NG_v1_Part02.nonhalt12992)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75880)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75955)) :::
    (forever (pass_no EqvJoin03.TM3720.eqv (neg RWL_mod_v5_First.nonhalt75880))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76049)) :::
    (forever (pass_no EqvJoin02.TM2117.eqv (neg RWL_mod_v5_First.nonhalt75955))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75933)) :::
    (forever (pass_no EqvJoin02.TM2118.eqv (neg RWL_mod_v5_First.nonhalt75955))) :::
    (forever (neg CTLv1.nonhalt22320)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75860)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1754)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2119.eqv (neg RWL_mod_v5_First.nonhalt75860))) :::
    (forever (pass_no Eqv_v2.TM1844.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM588.eqv) (pass_no EqvJoin02.TM1425.eqv (neg SOBCv3.TM16.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM611.eqv (pass_no Eqv_v3.TM490.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))))))) :::
    (forever (pass_no EqvJoin01.TM534.eqv (neg Indv6.tm95))) :::
    (forever (neg Indv6.tm438)) :::
    k1947 :::
    (one (pass Eqv_v3.TM519.eqv (root k1947)) eq_refl) :::
    (forever (neg CTLv1.nonhalt15502)) :::
    (forever (neg SBCv6.TM15.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3721.eqv (neg SBCv6.TM15.nonhalt))) :::
    (forever (neg SBCv6.TM21.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt60627)) :::
    (forever (neg BECv1_6x2_solved.nonhalt6)) :::
    (forever (neg CTLv1.nonhalt9865)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2120.eqv) (neg FARv3.nonhalt219))) :::
    (forever (neg FARv3.nonhalt219)) :::
    (forever (pass_no EqvJoin02.TM2121.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2120.eqv) (neg FARv3.nonhalt219)))) :::
    (forever (neg NG_v1_Part02.nonhalt12977)) :::
    (forever (neg CTLv2_Part09.nonhalt507)) :::
    (forever (neg CTLv2_Part09.nonhalt509)) :::
    (forever (pass_no EqvJoin02.TM2122.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2120.eqv) (neg FARv3.nonhalt219)))) :::
    (forever (neg CTLv2_Part03.nonhalt212)) :::
    (forever (pass_no EqvJoin02.TM2123.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2120.eqv) (neg FARv3.nonhalt219)))) :::
    (forever (neg RRBAv3.tm248)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4456.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1891.eqv) (neg NG_v1_Part02.nonhalt12531)))) :::
    (forever (pass_no EqvJoin02.TM2124.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2120.eqv) (neg FARv3.nonhalt219)))) :::
    (forever (neg RRBAv4.tm142)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm160)) eq_refl) :::
    (forever (neg RRBAv4.tm556)) :::
    k1971 :::
    (forever (neg PR_Sk1Class1.TM1.nonhalt)) :::
    (one (pass Eqv_v3.TM400.eqv (root k1971)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24771)) :::
    k1975 :::
    (one (at_slot (slot RRBAHaltv1_Short.tm74)) eq_refl) :::
    (one (pass Eqv_Misc.TM2.eqv (root k1975)) eq_refl) :::
    (one (pass Eqv_v3.TM514.eqv (pass Eqv_Misc.TM2.eqv (root k1975))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM417.eqv (neg NG_v1_Part01.nonhalt11336))) :::
    (forever (pass_no EqvJoin03.TM3722.eqv (pass_no EqvJoin01.TM417.eqv (neg NG_v1_Part01.nonhalt11336)))) :::
    k1981 :::
    (forever (neg IndBGAS_Part01.nonhalt88)) :::
    (forever (neg NG_v1_Part03.nonhalt13657)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1216)) eq_refl) :::
    (one (pass EqvJoin03.TM3723.eqv (at_slot (slot RWLAccHaltv1.tm1216))) eq_refl) :::
    (forever (neg NG_v1_Part04.nonhalt13712)) :::
    (forever (pass_no EqvJoin02.TM2125.eqv (neg NG_v1_Part04.nonhalt13712))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm454)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt72463)) :::
    (forever (neg FARv3.nonhalt190)) :::
    (forever (neg NG_v1_Part01.nonhalt9576)) :::
    (forever (pass_no EqvJoin03.TM3724.eqv (neg NG_v1_Part01.nonhalt9576))) :::
    (forever (pass_no EqvJoin03.TM3725.eqv (neg NG_v1_Part01.nonhalt9576))) :::
    (forever (neg TCv1_Part01.tm20)) :::
    (forever (neg NG_v1_Part01.nonhalt8160)) :::
    (forever (neg NG_v1_Part01.nonhalt12229)) :::
    (forever (pass_no EqvJoin01.TM20.eqv (neg NG_v1_Part01.nonhalt11130))) :::
    (forever (pass_no EqvJoin01.TM21.eqv (pass_no EqvJoin02.TM1965.eqv (neg NG_v1_Part01.nonhalt11130)))) :::
    (forever (pass_no EqvJoin01.TM22.eqv (neg RWL_mod_v3.nonhalt55848))) :::
    (forever (pass_no EqvJoin01.TM23.eqv (pass_no EqvJoin02.TM1417.eqv (pass_no EqvJoin03.TM3623.eqv (neg RWL_mod_v3.nonhalt55848))))) :::
    (forever (pass_no EqvJoin01.TM24.eqv (pass_no EqvJoin03.TM3623.eqv (neg RWL_mod_v3.nonhalt55848)))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm31)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13038)) :::
    (forever (pass_no EqvJoin03.TM3726.eqv (neg NG_v1_Part02.nonhalt13038))) :::
    (forever (pass_no Eqv_v2.TM2290.eqv (neg FARv1_Part01.nonhalt68))) :::
    (forever (pass_no Eqv_v3.TM564.eqv (pass_no Eqv_v2.TM2290.eqv (neg FARv1_Part01.nonhalt68)))) :::
    (forever (neg CTLv2_Part03.nonhalt380)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1905)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77248)) :::
    (forever (neg Sk17.TM6.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM561.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (forever (pass_no Eqv.TM95.eqv (neg Sk17.TM7.nonhalt))) :::
    (forever (neg Sk17.TM7.nonhalt)) :::
    (forever (pass_no Eqv_v4.TM29.eqv (neg Sk17.TM7.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM542.eqv (pass_no Eqv_v4.TM29.eqv (neg Sk17.TM7.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2649.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2657.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (forever (neg TranslatedBell.TM4.nonhalt)) :::
    (forever (neg NG_v1_Part04.nonhalt13723)) :::
    (forever (neg CTLv1.nonhalt22487)) :::
    (forever (neg CPS_LRU_v4.nonhalt63452)) :::
    (forever (neg CTLv1.nonhalt39534)) :::
    (forever (neg TCv1_Part01.tm141)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77161)) :::
    (forever (neg FIB.TM7.nonhalt)) :::
    (forever (neg CTLv1.nonhalt20943)) :::
    (forever (neg Sk17.Skelet17_v4.nonhalt)) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4825.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3730.eqv) (pass EqvJoin01.TM418.eqv (at_slot (slot RWLAccHaltv3_Part01.tm221))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3730.eqv) (pass EqvJoin01.TM418.eqv (at_slot (slot RWLAccHaltv3_Part01.tm221)))) eq_refl) :::
    (one (pos CCA9.TM19.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm440)) eq_refl) :::
    (forever (neg Indv3_Part02.nonhalt472)) :::
    (one (pass EqvJoin03.TM3727.eqv (at_slot (slot RWLAccHaltv1.tm1905))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM228.eqv (neg TranslatedBell.TM4.nonhalt))) :::
    (one (decided_at 0 D eq_refl) eq_refl) :::
    (forever (neg BTCv3.TM13.nonhalt)) :::
    (forever (neg CTLv1.nonhalt21880)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt23)) :::
    (forever (neg CTLv1.nonhalt17102)) :::
    (forever (pass_no Eqv_v2.TM938.eqv (neg TranslatedBell.TM4.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2691.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2677.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM550.eqv (pass_no Eqv_v3.TM551.eqv (pass_no Eqv_v3.TM552.eqv (pass_no Eqv_v3.TM553.eqv (pass_no Eqv_v3.TM561.eqv (neg Sk17.Skelet17.nonhalt))))))) :::
    (forever (neg NG_v1_Part01.nonhalt11299)) :::
    (forever (pass_no Eqv_v3.TM551.eqv (pass_no Eqv_v3.TM552.eqv (pass_no Eqv_v3.TM553.eqv (pass_no Eqv_v3.TM561.eqv (neg Sk17.Skelet17.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM2666.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (forever (neg Sk17.Skelet17_v5.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM552.eqv (pass_no Eqv_v3.TM553.eqv (pass_no Eqv_v3.TM561.eqv (neg Sk17.Skelet17.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM2670.eqv (neg Sk17.Skelet17.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM549.eqv (pass_no Eqv_v3.TM550.eqv (pass_no Eqv_v3.TM551.eqv (pass_no Eqv_v3.TM552.eqv (pass_no Eqv_v3.TM553.eqv (pass_no Eqv_v3.TM561.eqv (neg Sk17.Skelet17.nonhalt)))))))) :::
    (forever (pass_no EqvJoin04.TM5043.eqv (pass_no EqvJoin04.TM5190.eqv (pass_no Eqv_v2.TM2666.eqv (neg Sk17.Skelet17.nonhalt))))) :::
    (forever (neg Sk17.Skelet17.nonhalt)) :::
    (forever (neg Sk17.Skelet17_v7.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5190.eqv (pass_no Eqv_v2.TM2666.eqv (neg Sk17.Skelet17.nonhalt)))) :::
    (forever (neg NG_v1_Part01.nonhalt10555)) :::
    (forever (pass_no EqvJoin03.TM3728.eqv (neg Loop4Mono.TM8.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3729.eqv (neg Loop4Mono.TM8.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm497)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1090)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt68803)) :::
    (forever (neg Indv3_Part05.nonhalt1336)) :::
    (forever (neg NG_v1_Part01.nonhalt8975)) :::
    (one (pass EqvJoin01.TM25.eqv (at_slot (slot RWLAccHaltv3_Part02.tm440))) eq_refl) :::
    (forever (neg BECv4.TM2.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77252)) :::
    (forever (neg CTLv1.nonhalt18113)) :::
    (forever (neg CTLv1.nonhalt18761)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76814)) :::
    (one (pass Eqv_v2.TM2211.eqv (root (one (pos CCA9.TM19.halt) eq_refl))) eq_refl) :::
    (one (pass EqvJoin01.TM418.eqv (at_slot (slot RWLAccHaltv3_Part01.tm221))) eq_refl) :::
    (one (pass EqvJoin01.TM26.eqv (pass (@iff_sym _ _ EqvJoin03.TM3730.eqv) (pass EqvJoin01.TM418.eqv (at_slot (slot RWLAccHaltv3_Part01.tm221))))) eq_refl) :::
    (one (pass EqvJoin03.TM3731.eqv (pass (@iff_sym _ _ EqvJoin04.TM4825.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3730.eqv) (pass EqvJoin01.TM418.eqv (at_slot (slot RWLAccHaltv3_Part01.tm221)))))) eq_refl) :::
    (one (pass EqvJoin03.TM3732.eqv (pass (@iff_sym _ _ EqvJoin04.TM4825.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3730.eqv) (pass EqvJoin01.TM418.eqv (at_slot (slot RWLAccHaltv3_Part01.tm221)))))) eq_refl) :::
    (one (pass EqvJoin01.TM27.eqv (pass (@iff_sym _ _ EqvJoin04.TM4825.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3730.eqv) (pass EqvJoin01.TM418.eqv (at_slot (slot RWLAccHaltv3_Part01.tm221)))))) eq_refl) :::
    (forever (neg Loop4SSv1.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM28.eqv (neg Indv6.tm438))) ::: nilC).
Qed.

Lemma part093
    (k2083 : Known (TM_from_str (List.nth 6 block093 "")))
    (k2084 : Known (TM_from_str (List.nth 7 block093 "")))
    (k2095 : Known (TM_from_str (List.nth 18 block093 "")))
    (k15127 : Known (TM_from_str (List.nth 70 block011 "")))
    (k2132 : Known (TM_from_str (List.nth 55 block093 "")))
    (k2136 : Known (TM_from_str (List.nth 59 block093 "")))
    (k2140 : Known (TM_from_str (List.nth 63 block093 "")))
    (k2148 : Known (TM_from_str (List.nth 71 block093 "")))
    (k2155 : Known (TM_from_str (List.nth 78 block093 "")))
    (k2177 : Known (TM_from_str (List.nth 100 block093 ""))) : Covers (List.map TM_from_str block093).
Proof.
  exact (
    (forever (neg CTLv1.nonhalt37636)) :::
    (forever (neg NG_v1_Part01.nonhalt11327)) :::
    (forever (neg FractalMisc.TM18.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75995)) :::
    (forever (neg Loop3v2.TM31.nonhalt)) :::
    (one (pos TetraBell.TM6.halt) eq_refl) :::
    k2083 :::
    k2084 :::
    (forever (neg CTLv2_Part01.nonhalt17)) :::
    (one (pass Eqv_Misc_v2.TM72.eqv (pos S2M_1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RBHHH.TM1.halt)) eq_refl) :::
    (forever (neg Loop4v1.TM33.nonhalt)) :::
    (forever (neg Loop4Mono_v4.TM1.nonhalt)) :::
    (forever (neg CTLv1.nonhalt38199)) :::
    (one (pass EqvJoin03.TM3733.eqv (at_slot (slot RRBAHaltv1_Part03_tm62.tm32))) eq_refl) :::
    (one (pass EqvJoin02.TM1461.eqv (at_slot (slot RRBAHaltv1_Part03_tm62.tm32))) eq_refl) :::
    (one (pass EqvJoin02.TM1462.eqv (pass EqvJoin03.TM3733.eqv (at_slot (slot RRBAHaltv1_Part03_tm62.tm32)))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9002)) :::
    (forever (neg RWL_mod_v4.nonhalt74262)) :::
    k2095 :::
    (one (pass Eqv_Misc.TM42.eqv (root k15127)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2709)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm103)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm48)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM227.eqv (neg Loop4Mono.TM50.nonhalt))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76576)) :::
    (forever (pass_no EqvJoin02.TM2126.eqv (neg CTLv2_Part09.nonhalt509))) :::
    (forever (pass_no Eqv_v2.TM1414.eqv (neg Loop4Mono.TM29.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3734.eqv (pass_no Eqv_v2.TM1414.eqv (neg Loop4Mono.TM29.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2496.eqv (neg CTLv2_Part09.nonhalt558))) :::
    (forever (pass_no EqvJoin03.TM3735.eqv (pass_no Eqv_v2.TM1414.eqv (neg Loop4Mono.TM29.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2019.eqv (neg CounterClass1.CounterClass1.TM9.nonhalt))) :::
    (forever (pass_no Eqv_v4.TM20.eqv (neg CounterClass1.CounterClass1.TM9.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM136.eqv (neg CTLv2_Part09.nonhalt557))) :::
    (forever (pass_no Eqv_v3.TM528.eqv (neg FractalMisc.TM16.nonhalt))) :::
    (forever (neg FractalMisc.TM16.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM852.eqv (neg LongLoopv1.TM9.nonhalt))) :::
    (one (pos SBCv9.TM2.halt) eq_refl) :::
    (forever (neg FIB.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5113.eqv (neg FIB.TM4.nonhalt))) :::
    (forever (neg CTLv2_Part05.nonhalt394)) :::
    (forever (pass_no EqvJoin01.TM29.eqv (pass_no EqvJoin02.TM2124.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2120.eqv) (neg FARv3.nonhalt219))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2051.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2120.eqv) (neg FARv3.nonhalt219)))) :::
    (forever (pass_no EqvJoin01.TM30.eqv (neg FARv3.nonhalt219))) :::
    (forever (pass_no EqvJoin01.TM31.eqv (pass_no EqvJoin02.TM2121.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2120.eqv) (neg FARv3.nonhalt219))))) :::
    (forever (pass_no EqvJoin01.TM32.eqv (neg NG_v1_Part02.nonhalt12977))) :::
    (forever (pass_no Eqv_v2.TM528.eqv (neg BECv1_6x2_solved.nonhalt6))) :::
    (forever (pass_no Eqv_v2.TM751.eqv (neg RRBAv3.tm248))) :::
    (forever (neg CTLv1.nonhalt23764)) :::
    (forever (neg FractalType1v3.TM5.nonhalt)) :::
    (forever (neg FractalType1v3.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1110.eqv (neg FractalType1v3.TM5.nonhalt))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76603)) :::
    (forever (neg CTLv1.nonhalt22567)) :::
    (forever (neg NG_v1_Part01.nonhalt11810)) :::
    (forever (neg CTLv2_Tail.nonhalt620)) :::
    k2132 :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm587)) eq_refl) :::
    (forever (neg CTLv1.nonhalt12248)) :::
    (forever (pass_no EqvJoin03.TM3736.eqv (neg CTLv1.nonhalt12248))) :::
    k2136 :::
    (one (pos CubicMess_v2_Short.TM5b.halt) eq_refl) :::
    (forever (neg Loop4Mono.TM24.nonhalt)) :::
    (forever (neg CounterClass3v2.TM1.nonhalt)) :::
    k2140 :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm723)) eq_refl) :::
    (forever (neg FractalType1v3.TM7.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM33.eqv (pass_no EqvJoin03.TM3722.eqv (pass_no EqvJoin01.TM417.eqv (neg NG_v1_Part01.nonhalt11336))))) :::
    (forever (neg SOC_2_3_v1.TM58.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv5.tm304)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2127.eqv (neg RWL_mod_v5_Part04.nonhalt77161))) :::
    (one (pos PR64Counter.TM1.halt) eq_refl) :::
    k2148 :::
    (forever (pass_no EqvJoin01.TM1113.eqv (neg NG_v1_Part02.nonhalt12440))) :::
    (forever (neg CTLv1.nonhalt21174)) :::
    (forever (neg CTLv1.nonhalt23904)) :::
    (one (pos CubicMess_v2_Short.TM5c.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1559)) eq_refl) :::
    (one (pass EqvJoin02.TM2128.eqv (at_slot (slot RWLAccHaltv1.tm1559))) eq_refl) :::
    k2155 :::
    (forever (neg HLv3.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1463.eqv (neg HLv3.TM2.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt10839)) :::
    (forever (neg NG_v1_Part01.nonhalt9017)) :::
    (forever (pass_no EqvJoin02.TM2129.eqv (neg NG_v1_Part01.nonhalt9017))) :::
    (forever (pass_no EqvJoin04.TM4665.eqv (neg NG_v1_Part01.nonhalt10839))) :::
    (forever (neg NG_v1_Part01.nonhalt11774)) :::
    (forever (neg NG_v1_Part01.nonhalt11379)) :::
    (forever (pass_no EqvJoin01.TM34.eqv (neg NG_v1_Part01.nonhalt11774))) :::
    (one (pos SOBCv3.TM6.halt) eq_refl) :::
    (one (pass EqvJoin02.TM2130.eqv (pos SOBCv3.TM6.halt)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2131.eqv (neg CTLv1.nonhalt37636))) :::
    (forever (neg RWL_mod_v4.nonhalt75163)) :::
    (one (pos Queue20.TM20.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM838.eqv) (pass_no EqvJoin02.TM2085.eqv (pass_no Eqv_v2.TM849.eqv (neg SBCv3.TM103.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1321.eqv (neg SBCv3.TM79.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1924.eqv) (pass_no EqvJoin03.TM3714.eqv (neg SBCv3.TM79.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4658.eqv) (neg SBCv3.TM103.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4659.eqv) (neg SBCv3.TM103.nonhalt))) :::
    (forever (neg CPS_LRU_v4.nonhalt64361)) :::
    (forever (neg RWL_mod_v3.nonhalt56560)) :::
    k2177 :::
    (forever (neg RWL_mod_v5_First.nonhalt76005)) :::
    (one (pass Eqv_v3.TM416.eqv (root k2155)) eq_refl) :::
    (one (pass Eqv_v3.TM295.eqv (pass Eqv_v3.TM296.eqv (pass Eqv_v3.TM297.eqv (pass Eqv_v3.TM298.eqv (pass Eqv_v3.TM299.eqv (pos PR_ChaoticBell4.TM2.halt)))))) eq_refl) :::
    (one (pass Eqv_v3.TM296.eqv (pass Eqv_v3.TM297.eqv (pass Eqv_v3.TM298.eqv (pass Eqv_v3.TM299.eqv (pos PR_ChaoticBell4.TM2.halt))))) eq_refl) :::
    (one (pass Eqv_v3.TM298.eqv (pass Eqv_v3.TM299.eqv (pos PR_ChaoticBell4.TM2.halt))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2026.eqv (neg Loop4Mono.TM49.nonhalt))) :::
    (forever (neg CTLv2_Part03.nonhalt275)) :::
    (forever (pass_no EqvJoin02.TM1895.eqv (neg BLECv1.TM6.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM568.eqv) (pass_no EqvJoin02.TM2764.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000)))))) :::
    (forever (pass_no EqvJoin02.TM2132.eqv (neg Indv3_Part01.nonhalt62))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM566.eqv) (pass_no EqvJoin02.TM2763.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000)))))) :::
    (forever (pass_no EqvJoin01.TM35.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM568.eqv) (pass_no EqvJoin02.TM2764.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM569.eqv) (pass_no EqvJoin01.TM184.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000)))))) ::: nilC).
Qed.

Lemma part092
    (k10953 : Known (TM_from_str (List.nth 186 block035 "")))
    (k2231 : Known (TM_from_str (List.nth 40 block092 ""))) : Covers (List.map TM_from_str block092).
Proof.
  exact (
    (forever (neg RWL_mod_v5_Part03.nonhalt76809)) :::
    (forever (neg CTLv1.nonhalt8960)) :::
    (one (pass EqvJoin02.TM1464.eqv (at_slot (slot RWLAccHaltv3_Part01.tm256))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1297.eqv (neg CGASv1.nonhalt46))) :::
    (forever (pass_no EqvJoin02.TM1921.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1910.eqv) (neg NG_v1_Part02.nonhalt12410)))) :::
    (forever (neg FARv3.nonhalt183)) :::
    (forever (pass_no EqvJoin02.TM2133.eqv (neg FARv3.nonhalt183))) :::
    (forever (pass_no Eqv_v2.TM911.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1282.eqv (pass_no Eqv.TM78.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM614.eqv) (pass_no Eqv_v2.TM641.eqv (pass_no Eqv.TM51.eqv (neg CounterClass1.CounterClass1.TM13.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM111.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM224.eqv) (pass_no Eqv.TM107.eqv (pass_no Eqv.TM108.eqv (pass_no Eqv_v2.TM1641.eqv (neg Loop4Mono_v3.TM2.nonhalt))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM458.eqv) (pass_no EqvJoin01.TM151.eqv (neg CTLv1.nonhalt33921)))) :::
    (forever (neg CTLv1.nonhalt36225)) :::
    (forever (neg CTLv1.nonhalt24547)) :::
    (forever (neg CTLv1.nonhalt24116)) :::
    (forever (neg CTLv1.nonhalt36002)) :::
    (one (pass Eqv_v2.TM889.eqv (root k10953)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4567.eqv (neg CTLv1.nonhalt24116))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM883.eqv) (neg CPS_LRU_v4.nonhalt67523))) :::
    (forever (pass_no EqvJoin01.TM36.eqv (neg FARv3.nonhalt183))) :::
    (forever (pass_no EqvJoin01.TM37.eqv (pass_no EqvJoin02.TM2133.eqv (neg FARv3.nonhalt183)))) :::
    (forever (pass_no Eqv_v2.TM1241.eqv (neg CTLv2_Tail.nonhalt665))) :::
    (forever (neg RWL_mod_v4.nonhalt75699)) :::
    (forever (pass_no EqvJoin01.TM38.eqv (pass_no EqvJoin04.TM4567.eqv (neg CTLv1.nonhalt24116)))) :::
    (forever (neg TCv1_Part01.tm9)) :::
    (forever (pass_no Eqv_v2.TM362.eqv (neg FractalType1v2.nonhalt14))) :::
    (forever (neg HLv2_Part01.nonhalt54)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1535.eqv) (pass_no EqvJoin02.TM2052.eqv (pass_no Eqv_v2.TM1163.eqv (neg HLv2_Part01.nonhalt54))))) :::
    (forever (pass_no Eqv_v2.TM1482.eqv (neg SOC_3_3_v2.TM25.nonhalt))) :::
    (forever (neg CTLv1.nonhalt39724)) :::
    (forever (neg SOC_2_3_v1.TM211.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm509)) eq_refl) :::
    (forever (neg Indv5_Part01.nonhalt32)) :::
    (forever (neg Loop3v2.TM22.nonhalt)) :::
    (one (pos CubicCapHalt_halt46_halt46.halt46) eq_refl) :::
    (forever (pass_no Eqv_v2.TM109.eqv (neg PR_BellLike.TM4.nonhalt))) :::
    (forever (neg CTLv1.nonhalt19527)) :::
    (forever (neg CTLv1.nonhalt8140)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm64)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm190)) eq_refl) :::
    (forever (neg CTLv2_Part04.nonhalt390)) :::
    k2231 :::
    (one (pass EqvJoin02.TM2134.eqv (at_slot (slot UBRRBAHaltv1.tm64))) eq_refl) :::
    (one (pass EqvJoin04.TM5044.eqv (at_slot (slot UBRRBAHaltv1.tm64))) eq_refl) :::
    (one (pass EqvJoin04.TM4826.eqv (at_slot (slot UBRRBAHaltv1.tm64))) eq_refl) :::
    (one (pass EqvJoin03.TM3737.eqv (pass EqvJoin04.TM4826.eqv (at_slot (slot UBRRBAHaltv1.tm64)))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt65765)) :::
    (forever (neg CTLv1.nonhalt11245)) :::
    (forever (pass_no EqvJoin02.TM2135.eqv (neg CTLv1.nonhalt11245))) :::
    (forever (pass_no EqvJoin02.TM2136.eqv (neg CTLv1.nonhalt11245))) :::
    (forever (neg FractalType1v2.nonhalt9)) :::
    (one (pos CubicCapHalt_halt13.halt13) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12309)) :::
    (forever (neg RRBAv4.tm1806)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1242.eqv) (pass_no EqvJoin04.TM5182.eqv (pass_no EqvJoin04.TM5169.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5186.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468))))) :::
    (forever (pass_no EqvJoin01.TM535.eqv (neg NG_v1_Part02.nonhalt12524))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5194.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5186.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468)))))) :::
    (forever (neg Indv7.tm99)) :::
    (forever (pass_no EqvJoin03.TM3738.eqv (neg Indv7.tm99))) :::
    (forever (neg FractalType1v4.TM16.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3739.eqv (neg Indv7.tm99))) :::
    (forever (neg FractalType1v4.TM15.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3740.eqv (neg FractalType1v4.TM15.nonhalt))) :::
    (forever (neg FractalType1v4.TM20.nonhalt)) :::
    (forever (neg FractalType1v4.TM9.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt68560)) :::
    (forever (neg Loop4Mono.TM20.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM795.eqv (neg Loop4v1.TM58.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM680.eqv (neg Loop4v1.TM57.nonhalt))) ::: nilC).
Qed.

Lemma part091
    (k2287 : Known (TM_from_str (List.nth 27 block091 "")))
    (k2231 : Known (TM_from_str (List.nth 40 block092 "")))
    (k2325 : Known (TM_from_str (List.nth 65 block091 ""))) : Covers (List.map TM_from_str block091).
Proof.
  exact (
    (forever (neg Indv3_Part03.nonhalt808)) :::
    (forever (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))) :::
    (forever (neg TCv1_Part01.tm281)) :::
    (forever (neg TCv1_Part01.tm325)) :::
    (forever (neg Indv3_Part01.nonhalt119)) :::
    (forever (neg FractalType1v4.TM3.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt31)) :::
    (forever (pass_no Eqv_v4.TM25.eqv (neg FARv1_Part01.nonhalt31))) :::
    (forever (neg TCv1_Part01.tm101)) :::
    (one (at_slot (slot RWLAccHaltv1.tm122)) eq_refl) :::
    (forever (pass_no Eqv_v2.Step3ToStep1.TM5.eqv (neg FARv2.nonhalt26))) :::
    (forever (neg CPS_LRU_v4.nonhalt66767)) :::
    (forever (neg FARv1_Part01.nonhalt26)) :::
    (forever (neg CTLv1.nonhalt24123)) :::
    (forever (neg CPS_LRU_v4.nonhalt67413)) :::
    (forever (neg NG_v1_Part01.nonhalt12226)) :::
    (forever (neg NG_v1_Part02.nonhalt13209)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt71)) :::
    (forever (neg CubicCapLoop.CubicCapLoop.TM12.nonhalt)) :::
    (forever (neg Loop4Mono.TM39.nonhalt)) :::
    (forever (neg Indv3_Part02.nonhalt524)) :::
    (forever (neg TCv1_Part01.tm67)) :::
    (forever (neg Indv3_Part03.nonhalt705)) :::
    (forever (pass_no EqvJoin03.TM3741.eqv (neg Indv3_Part03.nonhalt705))) :::
    (forever (pass_no Eqv_v2.TM642.eqv (neg FractalType1v1_6x2_solved.nonhalt33))) :::
    (forever (neg BECv1_6x2_solved.nonhalt29)) :::
    (one (pass Eqv_WordPairs.TM87.eqv (root k2287)) eq_refl) :::
    k2287 :::
    (one (pass Eqv_v3.TM249.eqv (root k2287)) eq_refl) :::
    (one (pass Eqv_WordPairs.TM88.eqv (root k2287)) eq_refl) :::
    (forever (neg TCv1_Part01.tm221)) :::
    (forever (neg BC.TM1.nonhalt)) :::
    (forever (neg RWL_mod_v2.nonhalt29796)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm191)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2141.eqv (neg BECv1_6x2_solved.nonhalt29))) :::
    (forever (neg BGSB.TM1.nonhalt)) :::
    (forever (neg FractalType1v2.nonhalt10)) :::
    (forever (pass_no Eqv_v2.TM1431.eqv (neg Loop3v2.TM22.nonhalt))) :::
    (one (pass Eqv_v2.TM309.eqv (root k2231)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt61)) :::
    (forever (neg CPS_LRU_v4.nonhalt61963)) :::
    (forever (pass_no EqvJoin02.TM2142.eqv (neg CPS_LRU_v4.nonhalt61963))) :::
    (forever (pass_no EqvJoin04.TM4666.eqv (neg CPS_LRU_v4.nonhalt61963))) :::
    (forever (pass_no EqvJoin02.TM2143.eqv (neg CPS_LRU_v4.nonhalt61963))) :::
    (forever (neg FractalType1v4.TM10.nonhalt)) :::
    (forever (neg FractalType1v4.TM21.nonhalt)) :::
    (forever (neg FractalType1v4.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3742.eqv (neg FractalType1v4.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2144.eqv (neg FractalType1v4.TM10.nonhalt))) :::
    (forever (neg BECv1_6x2_solved.nonhalt94)) :::
    (forever (neg NG_v1_Part02.nonhalt12671)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt39)) :::
    (one (pass Eqv_v2.TM2216.eqv (pos QuadraticMess30.TM1.halt)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt74310)) :::
    (forever (neg FractalType1v2.nonhalt20)) :::
    (forever (neg CTLv1.nonhalt18744)) :::
    (forever (pass_no EqvJoin04.TM5093.eqv (neg CTLv1.nonhalt18744))) :::
    (forever (pass_no Eqv_v2.TM2408.eqv (neg SOC_2_4_v4.TM220.nonhalt))) :::
    (forever (neg RWL_mod_v3.nonhalt57297)) :::
    (forever (pass_no EqvJoin02.TM2145.eqv (neg SBCv1_6x2_solved.nonhalt41))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt64)) :::
    (forever (pass_no EqvJoin02.TM2146.eqv (neg SBCv1_6x2_solved.nonhalt41))) :::
    (forever (neg SqrtSk17Like.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5015.eqv (neg SqrtSk17Like.TM8.nonhalt))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm45)) eq_refl) :::
    k2325 :::
    (forever (neg SqrtSk17Like.TM24.nonhalt)) :::
    (forever (neg FractalType1v4.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2582.eqv (neg Loop4v1.TM58.nonhalt))) :::
    (forever (neg SqrtSk17Like.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))) :::
    (forever (neg SOMDCv6.TM3.nonhalt)) :::
    (forever (neg CTLv1.nonhalt19293)) :::
    (forever (neg FractalType1v2.nonhalt19)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt53)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt3)) :::
    (forever (pass_no EqvJoin03.TM3743.eqv (neg FractalType1v1_6x2_solved.nonhalt3))) :::
    (forever (neg FARv1_Part01.nonhalt15)) :::
    (forever (neg SqrtSk17Like.TM23.nonhalt)) :::
    (forever (neg SqrtSk17Like.TM18.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5133.eqv (neg SqrtSk17Like.TM4.nonhalt))) :::
    (forever (neg SqrtSk17Like_v4.TM12.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5185.eqv (neg SqrtSk17Like.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4827.eqv (pass_no EqvJoin04.TM5133.eqv (neg SqrtSk17Like.TM4.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1034.eqv (neg SqrtSk17Like.TM8.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2152.eqv (neg SqrtSk17Like.TM23.nonhalt))) :::
    (forever (neg SqrtSk17Like_v5.TM21.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2153.eqv (neg SqrtSk17Like.TM4.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2154.eqv (neg SqrtSk17Like.TM8.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2155.eqv (neg SqrtSk17Like.TM23.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM5134.eqv (neg SqrtSk17Like.TM24.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1277.eqv (neg SBCv2_6x2_solved.nonhalt34))) :::
    (forever (pass_no EqvJoin02.TM1915.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1890.eqv) (neg BLECv1.TM6.nonhalt)))) ::: nilC).
Qed.

Lemma part090
    (k12203 : Known (TM_from_str (List.nth 84 block026 "")))
    (k55 : Known (TM_from_str (List.nth 3 block125 "")))
    (k2387 : Known (TM_from_str (List.nth 34 block090 "")))
    (k12694 : Known (TM_from_str (List.nth 105 block024 ""))) : Covers (List.map TM_from_str block090).
Proof.
  exact (
    (one (pass (@iff_sym _ _ Eqv_v2.TM2575.eqv) (pass Eqv_v3.TM621.eqv (pass Eqv.TM70.eqv (root k12203)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2508.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4904.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4424.eqv) (pass_no Eqv_v2.TM2487.eqv (neg FractalType1v1_6x2_solved.nonhalt35)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4874.eqv) (neg Indv1.nonhalt264))) :::
    (one (pass EqvJoin03.TM3744.eqv (pass Eqv_v2.TM2043.eqv (at_slot (slot RRBAHaltv1_Short.tm37)))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2156.eqv (neg Indv3_Part03.nonhalt745))) :::
    (forever (pass_no EqvJoin02.TM2157.eqv (neg SBCv2.nonhalt2))) :::
    (one (pass Eqv_v2.TM456.eqv (pass Eqv_v3.TM15.eqv (pass Eqv_v3.TM16.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55)))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM536.eqv (neg Indv3_Part04.nonhalt1326))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt7)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2511.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4636.eqv) (neg SOCv2_6x2_solved.nonhalt13)))) :::
    (forever (pass_no Eqv_v2.TM1120.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1955.eqv) (neg SOCv2_6x2_solved.nonhalt13)))) :::
    (forever (pass_no Eqv_v2.TM534.eqv (neg RRBAv1_Part01.tm83))) :::
    (forever (pass_no EqvJoin03.TM3745.eqv (pass_no Eqv_v2.TM534.eqv (neg RRBAv1_Part01.tm83)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM741.eqv) (pass_no EqvJoin02.TM1888.eqv (pass_no EqvJoin02.TM1933.eqv (neg NG_v1_Part01.nonhalt10462))))) :::
    (forever (neg CTLv1.nonhalt9718)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM751.eqv) (neg Indv6.tm469))) :::
    (forever (pass_no Eqv_v2.TM59.eqv (neg Loop3v2.TM10.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM748.eqv (neg CTLv1.nonhalt21762))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm522)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM793.eqv) (pass EqvJoin03.TM3227.eqv (pass EqvJoin01.TM792.eqv (at_slot (slot RWLAccHaltv3_Part02.tm522))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM612.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5164.eqv) (pass_no Eqv_v2.TM1328.eqv (neg CGASv1.nonhalt41))))) :::
    (forever (pass_no EqvJoin01.TM537.eqv (neg RWL_mod_v4.nonhalt73726))) :::
    (forever (neg Indv3_Part01.nonhalt22)) :::
    (forever (pass_no EqvJoin02.TM2158.eqv (neg Indv3_Part01.nonhalt22))) :::
    (forever (pass_no Eqv_v2.TM2437.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3467.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1850.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68))) :::
    (forever (pass_no Eqv_v2.TM2053.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1850.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68)))))) :::
    (forever (neg BECv1_6x2_solved.nonhalt68)) :::
    (forever (pass_no EqvJoin04.TM4667.eqv (pass_no Eqv_v2.TM2437.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3467.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1850.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68)))))))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2545)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1188.eqv (neg BECv1_6x2_solved.nonhalt74))) :::
    (forever (neg NG_v1_Part04.nonhalt13730)) :::
    (forever (neg LMv2.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM567.eqv (neg SOBC157.TM73.nonhalt))) :::
    k2387 :::
    (one (pass Eqv_v2.TM605.eqv (root k12694)) eq_refl) ::: nilC).
Qed.

Lemma part089
    (k2402 : Known (TM_from_str (List.nth 13 block089 "")))
    (k2409 : Known (TM_from_str (List.nth 20 block089 ""))) : Covers (List.map TM_from_str block089).
Proof.
  exact (
    (forever (neg RWL_mod_v5_First.nonhalt76336)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm252)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1465.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM741.eqv) (pass_no EqvJoin02.TM1888.eqv (pass_no EqvJoin02.TM1933.eqv (neg NG_v1_Part01.nonhalt10462)))))) :::
    (forever (neg NG_v1_Part01.nonhalt12235)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76173)) :::
    (forever (pass_no EqvJoin02.TM1946.eqv (pass_no EqvJoin01.TM1143.eqv (pass_no EqvJoin02.TM1446.eqv (neg Indv3_Part03.nonhalt745))))) :::
    (forever (neg CTLv1.nonhalt21416)) :::
    (forever (pass_no EqvJoin04.TM5045.eqv (neg CTLv1.nonhalt21416))) :::
    (forever (pass_no EqvJoin02.TM2160.eqv (neg CTLv1.nonhalt21416))) :::
    (forever (neg CPS_LRU_v4.nonhalt62469)) :::
    (forever (neg RRBAv5.tm554)) :::
    (forever (pass_no EqvJoin03.TM3746.eqv (neg RRBAv5.tm554))) :::
    (forever (pass_no Eqv_v2.TM1562.eqv (neg IndBECv1.BL.nonhalt24))) :::
    k2402 :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm450)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm520)) eq_refl) :::
    (one (pass Eqv_v2.TM2438.eqv (pass (@iff_sym _ _ EqvJoin03.TM3466.eqv) (pass Eqv_v2.TM1474.eqv (at_slot (slot UBRRBAHaltv2.tm25))))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm25)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM583.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1281.eqv) (pass_no EqvJoin04.TM5166.eqv (pass_no EqvJoin01.TM1288.eqv (pass_no EqvJoin01.TM582.eqv (neg RWL_mod_v5_First.nonhalt76518))))))) :::
    (forever (pass_no Eqv_v2.TM1329.eqv (neg CounterFinned.TM15.nonhalt))) :::
    k2409 :::
    (forever (pass_no EqvJoin02.TM1466.eqv (pass_no Eqv_v2.TM2481.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1936.eqv) (neg RWL_mod_v5_Part04.nonhalt77273))))) :::
    (one (pass Eqv_Misc.TM51.eqv (pos BLv2.TM1.halt)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2031.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2162.eqv) (at_slot (slot UBRRBAHaltv2.tm47))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2032.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))) eq_refl) :::
    (one (pass EqvJoin02.TM2161.eqv (pass (@iff_sym _ _ EqvJoin02.TM2162.eqv) (at_slot (slot UBRRBAHaltv2.tm47)))) eq_refl) :::
    (forever (neg CTLv1.nonhalt22784)) :::
    (forever (neg RWL_mod_v3.nonhalt53008)) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2033.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm47)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1687)) eq_refl) ::: nilC).
Qed.

Lemma part088
    (k2472 : Known (TM_from_str (List.nth 51 block088 "")))
    (k2513 : Known (TM_from_str (List.nth 92 block088 "")))
    (k2515 : Known (TM_from_str (List.nth 94 block088 "")))
    (k2536 : Known (TM_from_str (List.nth 115 block088 ""))) : Covers (List.map TM_from_str block088).
Proof.
  exact (
    (forever (neg SBCv1_6x2_solved.nonhalt200)) :::
    (forever (neg NG_v1_Part01.nonhalt11704)) :::
    (forever (pass_no EqvJoin02.TM2163.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM2164.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))) :::
    (forever (pass_no EqvJoin01.TM538.eqv (neg RWLAcc_v2_Part01.nonhalt2))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2614.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM972.eqv (neg SBCv4.TM17.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM39.eqv (pass_no EqvJoin02.TM1443.eqv (neg NG_v1_Part01.nonhalt10537)))) :::
    (forever (pass_no EqvJoin01.TM40.eqv (neg NG_v1_Part01.nonhalt10537))) :::
    (forever (neg SBCv6.TM19.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2165.eqv (neg SBCv6.TM19.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3748.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt))))) :::
    (forever (pass_no EqvJoin03.TM3747.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3748.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM2166.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM2167.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3749.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3748.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))))) :::
    (forever (pass_no EqvJoin03.TM3750.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3748.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))))) :::
    (forever (pass_no EqvJoin02.TM1467.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt))))) :::
    (forever (neg SBCv5.TM19.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2168.eqv (neg SBCv1_6x2_solved.nonhalt200))) :::
    (forever (pass_no Eqv_v2.TM1266.eqv (neg SBCv2_6x2_solved.nonhalt162))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75868)) :::
    (forever (pass_no EqvJoin02.TM1468.eqv (neg SBCv1_6x2_solved.nonhalt200))) :::
    (forever (neg FractalType1v4.TM1.nonhalt)) :::
    (forever (neg TCv1_Part01.tm108)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm20)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9201)) :::
    (one (pass Eqv_v2.TM2120.eqv (at_slot (slot RWLAccHaltv3_Part04.tm728))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2917.eqv) (neg RWL_mod_v3.nonhalt49156))) :::
    (one (pos PR144Loop4Mono.TM144.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11114)) :::
    (forever (neg Loop3v2.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1936.eqv (neg Loop3v2.TM3.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2169.eqv (neg Loop3v2.TM3.nonhalt))) :::
    (forever (neg Loop3v2.TM1.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt69178)) :::
    (forever (neg CPS_LRU_v4.nonhalt69169)) :::
    (forever (neg BLv1.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3751.eqv (neg BLv1.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3752.eqv (neg BLv1.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM41.eqv (neg Indv3_Part01.nonhalt62))) :::
    (forever (pass_no EqvJoin01.TM42.eqv (pass_no EqvJoin03.TM3697.eqv (neg RWL_mod_v5_First.nonhalt76000)))) :::
    (forever (pass_no EqvJoin01.TM43.eqv (pass_no EqvJoin03.TM3696.eqv (neg RWL_mod_v5_First.nonhalt76000)))) :::
    (forever (pass_no EqvJoin01.TM44.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM570.eqv) (pass_no EqvJoin02.TM2765.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))))))) :::
    (forever (pass_no EqvJoin02.TM2170.eqv (neg Indv3_Part01.nonhalt62))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM572.eqv) (pass_no EqvJoin02.TM2767.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000)))))) :::
    (forever (pass_no EqvJoin01.TM45.eqv (neg RWL_mod_v5_First.nonhalt76000))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM571.eqv) (pass_no EqvJoin02.TM2766.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000)))))) :::
    (forever (neg RRBAv5.tm158)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77117)) :::
    k2472 :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm143)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4828.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5106.eqv) (neg CTLv2_Part02.nonhalt107)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1003.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2683.eqv) (pass_no EqvJoin01.TM1044.eqv (pass_no EqvJoin04.TM4828.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5106.eqv) (neg CTLv2_Part02.nonhalt107))))))) :::
    (one (at_slot (slot RWLAccHaltv5.tm337)) eq_refl) :::
    (forever (neg CTLv2_Part02.nonhalt44)) :::
    (forever (neg NG_v1_Part01.nonhalt10533)) :::
    (forever (neg NG_v1_Part02.nonhalt13072)) :::
    (forever (neg IndBGAS_Part01.nonhalt83)) :::
    (forever (pass_no EqvJoin02.TM1469.eqv (neg CTLv2_Part02.nonhalt44))) :::
    (forever (pass_no Eqv_v2.TM628.eqv (neg RRBAv4.tm899))) :::
    (forever (neg CTLv2_Part02.nonhalt144)) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm718)) eq_refl) :::
    (one (pass Eqv_v3.TM453.eqv (pos M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM520.eqv (pass Eqv_v3.TM452.eqv (pass Eqv_v3.TM453.eqv (pos M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.halt)))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13115)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77096)) :::
    (forever (pass_no Eqv_v2.TM2395.eqv (neg FractalType0.TM27.nonhalt))) :::
    (forever (neg FractalType0.TM28.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2171.eqv (pass_no Eqv_v2.TM573.eqv (neg FractalType0.TM28.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3753.eqv (pass_no EqvJoin04.TM4828.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5106.eqv) (neg CTLv2_Part02.nonhalt107))))) :::
    (forever (neg CPS_LRU_v4.nonhalt67133)) :::
    (forever (pass_no Eqv_v2.TM1973.eqv (neg FractalType0.TM46.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3754.eqv (neg FractalType0.TM46.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2172.eqv (neg CPS_LRU_v4.nonhalt67133))) :::
    (forever (pass_no EqvJoin02.TM2173.eqv (neg CPS_LRU_v4.nonhalt67133))) :::
    (forever (pass_no EqvJoin01.TM1210.eqv (neg RWL_mod_v5_Part04.nonhalt77232))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76983)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4532.eqv) (pass_no EqvJoin04.TM4737.eqv (neg Indv1.nonhalt3060)))) :::
    (forever (neg Indv5_Part01.nonhalt19)) :::
    (forever (neg SOCSSv3.TM5.nonhalt)) :::
    (forever (neg Indv4_Part01.nonhalt4)) :::
    (forever (neg Indv3_Part03.nonhalt873)) :::
    (forever (neg SBCv3.TM115.nonhalt)) :::
    (forever (neg SBCv3.TM114.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm12)) eq_refl) :::
    (one (pass EqvJoin02.TM2174.eqv (at_slot (slot RWLAccHaltv3_Part01.tm12))) eq_refl) :::
    (forever (neg Indv3_Part05.nonhalt1381)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm676)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm26)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1332.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))) :::
    k2513 :::
    (forever (neg CTLv2_Tail.nonhalt607)) :::
    k2515 :::
    (forever (neg SqrtSk17Like.TM22.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2175.eqv (neg SqrtSk17Like.TM22.nonhalt))) :::
    (forever (neg SqrtSk17Like.TM9.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2176.eqv (neg SqrtSk17Like.TM22.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2177.eqv (neg SqrtSk17Like.TM3.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2178.eqv (neg SqrtSk17Like.TM9.nonhalt))) :::
    (forever (neg SqrtSk17Like.TM16.nonhalt)) :::
    (forever (neg SqrtSk17Like.TM25.nonhalt)) :::
    (forever (neg SOC_2_3_v1.TM78.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm56)) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt215)) :::
    (forever (neg RWL_mod_v3.nonhalt56947)) :::
    (forever (neg NG_v1_Part02.nonhalt12733)) :::
    (forever (neg NG_v1_Part01.nonhalt11491)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77072)) :::
    (forever (neg SOC_2_3_v2.TM56.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt47)) :::
    (forever (pass_no Eqv_v2.TM1516.eqv (pass_no Eqv.TM28.eqv (neg FARv1_Part01.nonhalt47)))) :::
    (forever (neg FARv1_Part01.nonhalt42)) :::
    (forever (neg CTLv1.nonhalt21243)) :::
    k2536 :::
    (forever (neg CTLv2_Part02.nonhalt64)) :::
    (forever (neg Indv3_Part03.nonhalt891)) :::
    (forever (pass_no Eqv_v2.TM1195.eqv (neg RRBAv2.tm3))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3755.eqv) (neg Loop4Mono.TM16.nonhalt))) :::
    (forever (neg Loop4Mono.TM16.nonhalt)) :::
    (one (pass Eqv_v2.TM492.eqv (at_slot (slot UBRRBAHaltv1.tm17))) eq_refl) :::
    (forever (neg CTLv1.nonhalt11826)) ::: nilC).
Qed.

Lemma part087
    (k2555 : Known (TM_from_str (List.nth 11 block087 "")))
    (k3043 : Known (TM_from_str (List.nth 199 block085 "")))
    (k5206 : Known (TM_from_str (List.nth 86 block075 "")))
    (k2665 : Known (TM_from_str (List.nth 121 block087 "")))
    (k2666 : Known (TM_from_str (List.nth 122 block087 "")))
    (k2672 : Known (TM_from_str (List.nth 128 block087 "")))
    (k2982 : Known (TM_from_str (List.nth 138 block085 "")))
    (k8541 : Known (TM_from_str (List.nth 15 block047 "")))
    (k2719 : Known (TM_from_str (List.nth 175 block087 ""))) : Covers (List.map TM_from_str block087).
Proof.
  exact (
    (forever (neg IndBGAS_Part02.nonhalt1)) :::
    (forever (neg NG_v1_Part01.nonhalt10304)) :::
    (forever (neg FARv1_Part01.nonhalt4)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4533.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3101.eqv) (neg SBCv2_6x2_solved.nonhalt82)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt108)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt60)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm672)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12593)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt141)) :::
    (forever (pass_no EqvJoin02.TM2179.eqv (neg SBCv2_6x2_solved.nonhalt141))) :::
    (forever (neg HLv1_native.nonhalt4)) :::
    k2555 :::
    (one (pass Eqv_v2.TM2504.eqv (pass Eqv_v3.TM25.eqv (root k2555))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm224)) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt58533)) :::
    (forever (neg NG_v1_Part02.nonhalt12739)) :::
    (forever (neg NG_v1_Part02.nonhalt12722)) :::
    (forever (pass_no EqvJoin02.TM2180.eqv (neg NG_v1_Part02.nonhalt12739))) :::
    (forever (pass_no EqvJoin03.TM3756.eqv (neg NG_v1_Part02.nonhalt12722))) :::
    (forever (neg TCv2_Part03.tm20)) :::
    (forever (neg NG_v1_Part01.nonhalt11179)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1521)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt95)) :::
    (forever (neg RWL_mod_v4.nonhalt69859)) :::
    (one (at_slot (slot RWLAccHaltv5.tm360)) eq_refl) :::
    (one (pass EqvJoin02.TM2181.eqv (at_slot (slot RWLAccHaltv1.tm2630))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm58)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv4_Part02.tm251)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm526)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12800)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3757.eqv) (neg NG_v1_Part03.nonhalt13570))) :::
    (forever (neg NG_v1_Part03.nonhalt13570)) :::
    (forever (neg NG_v1_Part01.nonhalt9816)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2243)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1168.eqv (pass_no EqvJoin03.TM3024.eqv (pass_no Eqv_v2.TM1004.eqv (pass_no EqvJoin02.TM1671.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM951.eqv (pass_no Eqv_v3.TM481.eqv (neg M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.nonhalt)))) :::
    (forever (neg Loop4v1.TM17.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2115.eqv (neg M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.nonhalt))) :::
    (forever (neg CTLv1.nonhalt21620)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm93)) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt303)) :::
    (one (pass Eqv_v2.TM1727.eqv (root k3043)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24214)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77284)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm184)) eq_refl) :::
    (forever (neg TCv1_Part01.tm215)) :::
    (forever (neg CTLv1.nonhalt24819)) :::
    (one (pass Eqv_v3.TM24.eqv (pass Eqv_Misc.TM53.eqv (pass Eqv_v3.TM4.eqv (pass (@iff_sym _ _ Eqv_F11ShieldShort.F11Shield.eqv) (root k5206))))) eq_refl) :::
    (one (pass Eqv_Misc.TM53.eqv (pass Eqv_v3.TM4.eqv (pass (@iff_sym _ _ Eqv_F11ShieldShort.F11Shield.eqv) (root k5206)))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77222)) :::
    (forever (neg NG_v1_Part01.nonhalt12155)) :::
    (forever (neg CPS_LRU_v4.nonhalt68254)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2186.eqv) (neg CPS_LRU_v4.nonhalt68743))) :::
    (forever (pass_no EqvJoin02.TM1470.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2182.eqv) (neg RWL_mod_v5_Part04.nonhalt77222)))) :::
    (forever (pass_no EqvJoin02.TM2185.eqv (neg RWL_mod_v5_Part04.nonhalt77222))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm42)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt59950)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm494)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3759.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm494))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68743)) :::
    (forever (neg NG_v1_Part02.nonhalt13392)) :::
    (forever (neg NG_v1_Part02.nonhalt13308)) :::
    (forever (neg NG_v1_Part02.nonhalt13389)) :::
    (forever (neg NG_v1_Part01.nonhalt12268)) :::
    (one (pass EqvJoin02.TM1471.eqv (at_slot (slot UBRRBAHaltv2.tm42))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt66859)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4911.eqv) (neg NG_v1_Part01.nonhalt12268))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm72)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11842)) :::
    (forever (neg NG_v1_Part02.nonhalt13158)) :::
    (forever (neg NG_v1_Part02.nonhalt13235)) :::
    (forever (neg NG_v1_Part02.nonhalt13157)) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3758.eqv) (at_slot (slot UBRRBAHaltv2.tm42))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68202)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3762.eqv) (neg CPS_LRU_v4.nonhalt66859))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3760.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm494))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3761.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm494))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt72827)) :::
    (forever (neg NG_v1_Part01.nonhalt11874)) :::
    (forever (neg CTLv1.nonhalt39959)) :::
    (forever (neg NG_v1_Part02.nonhalt13226)) :::
    (forever (pass_no EqvJoin02.TM2187.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5094.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2186.eqv) (neg CPS_LRU_v4.nonhalt68743))))) :::
    (forever (neg NG_v1_Part01.nonhalt11938)) :::
    (forever (neg NG_v1_Part02.nonhalt13316)) :::
    (forever (neg CPS_LRU_v4.nonhalt68677)) :::
    (forever (pass_no EqvJoin02.TM2189.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2035.eqv) (neg NG_v1_Part01.nonhalt12137)))) :::
    (forever (pass_no EqvJoin02.TM2190.eqv (neg RWL_mod_v5_Part04.nonhalt77222))) :::
    (forever (neg NG_v1_Part03.nonhalt13424)) :::
    (forever (neg NG_v1_Part02.nonhalt13333)) :::
    (forever (neg NG_v1_Part03.nonhalt13418)) :::
    (forever (neg NG_v1_Part02.nonhalt13394)) :::
    (forever (neg NG_v1_Part01.nonhalt12325)) :::
    (forever (pass_no EqvJoin02.TM1472.eqv (pass_no EqvJoin02.TM2187.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5094.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2186.eqv) (neg CPS_LRU_v4.nonhalt68743)))))) :::
    (forever (neg NG_v1_Part02.nonhalt13329)) :::
    (forever (pass_no EqvJoin02.TM1473.eqv (neg NG_v1_Part02.nonhalt13316))) :::
    (forever (neg CPS_LRU_v4.nonhalt69137)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2188.eqv) (neg NG_v1_Part02.nonhalt13316))) :::
    (forever (neg CPS_LRU_v4.nonhalt68059)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2191.eqv) (neg NG_v1_Part03.nonhalt13424))) :::
    (forever (neg NG_v1_Part01.nonhalt11666)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4912.eqv) (neg NG_v1_Part02.nonhalt13316))) :::
    (forever (neg CPS_LRU_v4.nonhalt68182)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4913.eqv) (neg NG_v1_Part03.nonhalt13424))) :::
    (forever (neg NG_v1_Part02.nonhalt13364)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1474.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2188.eqv) (neg NG_v1_Part02.nonhalt13316)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2184.eqv) (neg CPS_LRU_v4.nonhalt68254))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5094.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2186.eqv) (neg CPS_LRU_v4.nonhalt68743)))) :::
    (forever (neg NG_v1_Part03.nonhalt13507)) :::
    (forever (pass_no EqvJoin02.TM2192.eqv (neg CPS_LRU_v4.nonhalt68059))) :::
    (forever (neg NG_v1_Part02.nonhalt13251)) :::
    (forever (pass_no EqvJoin02.TM2193.eqv (neg NG_v1_Part01.nonhalt11666))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2182.eqv) (neg RWL_mod_v5_Part04.nonhalt77222))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2183.eqv) (neg RWL_mod_v5_Part04.nonhalt77222))) :::
    (forever (neg NG_v1_Part01.nonhalt11683)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2035.eqv) (neg NG_v1_Part01.nonhalt12137))) :::
    (forever (neg NG_v1_Part01.nonhalt11040)) :::
    (one (at_slot (slot RWLAccHaltv6.tm148)) eq_refl) :::
    (one (pass EqvJoin01.TM419.eqv (at_slot (slot RWLAccHaltv6.tm93))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm187)) eq_refl) :::
    (one (pass Eqv_v2.TM2072.eqv (at_slot (slot UBRRBAHaltv1.tm30))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1970)) eq_refl) :::
    k2665 :::
    k2666 :::
    (forever (neg CPS_LRU_v3.nonhalt43470)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4527.eqv) (neg FARv4.nonhalt19))) :::
    (forever (pass_no EqvJoin02.TM1475.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4527.eqv) (neg FARv4.nonhalt19)))) :::
    (forever (neg CTLv2_Part03.nonhalt352)) :::
    (forever (neg Indv3_Part01.nonhalt265)) :::
    k2672 :::
    (forever (neg CTLv1.nonhalt24156)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2204.eqv) (neg RWL_mod_v4.nonhalt75282))) :::
    (forever (neg CTLv1.nonhalt23955)) :::
    (forever (neg CTLv1.nonhalt22854)) :::
    (forever (pass_no EqvJoin03.TM3763.eqv (neg CTLv1.nonhalt22854))) :::
    (forever (pass_no EqvJoin03.TM3764.eqv (neg CTLv1.nonhalt22854))) :::
    (forever (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854))) :::
    (forever (pass_no EqvJoin02.TM2194.eqv (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854)))) :::
    (forever (pass_no EqvJoin02.TM2195.eqv (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854)))) :::
    (forever (pass_no EqvJoin02.TM2196.eqv (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854)))) :::
    (forever (pass_no EqvJoin02.TM2197.eqv (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854)))) :::
    (forever (pass_no EqvJoin02.TM2198.eqv (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854)))) :::
    (forever (pass_no EqvJoin02.TM2199.eqv (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854)))) :::
    (forever (pass_no EqvJoin02.TM2200.eqv (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854)))) :::
    (forever (neg SBCv6.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM420.eqv (neg NG_v1_Part01.nonhalt9704))) :::
    (forever (pass_no Eqv_v3.TM484.eqv (pass_no Eqv_v3.TM485.eqv (pass_no Eqv_v3.TM486.eqv (neg FARv1_Part03_nonhalt139.nonhalt139))))) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt139)) :::
    (forever (neg TCv1_Part01.tm97)) :::
    (forever (neg CPS_LRU_v4.nonhalt66268)) :::
    (forever (neg CPS_LRU_v4.nonhalt68926)) :::
    (forever (neg CTLv1.nonhalt18146)) :::
    (one (pass Eqv_v3.TM69.eqv (root k2982)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77266)) :::
    (forever (pass_no Eqv_v2.TM696.eqv (neg BECv6.TM2.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt13223)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm29.tm36)) eq_refl) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt70)) :::
    (forever (pass_no EqvJoin03.TM3765.eqv (neg FractalType1v1_6x2_solved.nonhalt70))) :::
    (one (at_slot (slot RWLAccHaltv5.tm398)) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt77)) :::
    (forever (pass_no Eqv_v2.TM1420.eqv (pass_no EqvJoin03.TM2946.eqv (neg BECv1_6x2_solved.nonhalt66)))) :::
    (forever (neg SBCv3.TM119.nonhalt)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt34)) :::
    (one (pass EqvJoin01.TM421.eqv (at_slot (slot RWLAccHaltv1.tm218))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77000)) :::
    (one (pass Eqv_Misc.TM60.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T343.halt)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM422.eqv (neg NG_v1_Part01.nonhalt11725))) :::
    (forever (neg Indv4_Part01.nonhalt9)) :::
    (forever (pass_no EqvJoin01.TM423.eqv (neg NG_v1_Part02.nonhalt12802))) :::
    (forever (neg CTLv1.nonhalt23519)) :::
    (one (pass Eqv_v2.TM883.eqv (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1475.eqv (pass Eqv.TM90.eqv (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76534)) :::
    (forever (pass_no EqvJoin01.TM424.eqv (neg NG_v1_Part01.nonhalt10315))) :::
    (forever (neg FARv1_Part01.nonhalt97)) :::
    k2719 :::
    (forever (neg CTLv1.nonhalt24536)) :::
    (forever (pass_no Eqv_v4.TM21.eqv (pass_no Eqv_v3.TM220.eqv (neg LongLoopv3_TM6.TM6.nonhalt)))) :::
    (forever (neg LongLoopv3_TM7.TM7.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM220.eqv (neg LongLoopv3_TM6.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM221.eqv (neg LongLoopv3_TM4.TM5.nonhalt))) :::
    (forever (neg LongLoopv3_TM6.TM6.nonhalt)) :::
    (forever (neg LongLoopv3_TM4.TM5.nonhalt)) :::
    (forever (neg LongLoopv3_TM4.TM4.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM216.eqv (neg LongLoopv3_TM4.TM4.nonhalt))) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm17.tm18)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM214.eqv (pass_no Eqv_v3.TM215.eqv (pass_no Eqv_v3.TM216.eqv (neg LongLoopv3_TM4.TM4.nonhalt))))) :::
    (one (pass Eqv_v2.TM2157.eqv (at_slot (slot RWLAccHaltv3_Part03.tm664))) eq_refl) :::
    (one (pos PR72_73Check.TM1.halt) eq_refl) :::
    (one (pos PR72_73Check.TM2.halt) eq_refl) :::
    (one (pass Eqv_v3.TM217.eqv (pass Eqv_v3.TM218.eqv (pass Eqv_v3.TM219.eqv (pass Eqv_v4.TM11.eqv (pos PR72_73Check.TM2.halt))))) eq_refl) :::
    (one (pass Eqv_v4.TM11.eqv (pos PR72_73Check.TM2.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM219.eqv (pass Eqv_v4.TM11.eqv (pos PR72_73Check.TM2.halt))) eq_refl) :::
    (one (pass Eqv_v3.TM218.eqv (pass Eqv_v3.TM219.eqv (pass Eqv_v4.TM11.eqv (pos PR72_73Check.TM2.halt)))) eq_refl) :::
    (forever (neg SBCv8.TM15.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part05.nonhalt77292)) :::
    (forever (neg RWL_mod_v3.nonhalt56611)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1026.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2994.eqv) (pass_no EqvJoin01.TM978.eqv (neg RWL_mod_v3.nonhalt56611))))) :::
    (forever (neg NG_v1_Part03.nonhalt13582)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM46.eqv) (neg CPS_LRU_v3.nonhalt41495))) :::
    (forever (neg CPS_LRU_v3.nonhalt41495)) :::
    (forever (pass_no EqvJoin02.TM2201.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM46.eqv) (neg CPS_LRU_v3.nonhalt41495)))) :::
    (forever (neg RWL_mod_v4.nonhalt74833)) :::
    (forever (pass_no Eqv_v2.TM281.eqv (neg FractalType1v5.TM11.nonhalt))) :::
    (forever (neg RRBAv1_Part02.tm156)) :::
    (forever (pass_no EqvJoin04.TM4829.eqv (neg RRBAv1_Part02.tm156))) :::
    (forever (neg PR_Sk1Class1.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1468.eqv (neg M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3766.eqv) (neg RWL_mod_v4.nonhalt72491))) :::
    (forever (neg RWL_mod_v4.nonhalt72491)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm295)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5052.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3766.eqv) (neg RWL_mod_v4.nonhalt72491)))) :::
    (forever (neg FARv1_Part01.nonhalt46)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2234.eqv) (pass_no EqvJoin01.TM436.eqv (neg NG_v1_Part01.nonhalt12218)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75836)) ::: nilC).
Qed.

Lemma part086
    (k2761 : Known (TM_from_str (List.nth 2 block086 "")))
    (k165 : Known (TM_from_str (List.nth 36 block122 "")))
    (k2791 : Known (TM_from_str (List.nth 32 block086 "")))
    (k4479 : Known (TM_from_str (List.nth 208 block079 "")))
    (k2838 : Known (TM_from_str (List.nth 79 block086 ""))) : Covers (List.map TM_from_str block086).
Proof.
  exact (
    (forever (pass_no EqvJoin02.TM2202.eqv (neg NG_v1_Part02.nonhalt12733))) :::
    (forever (neg LongLoopv1.TM9.nonhalt)) :::
    k2761 :::
    (forever (pass_no Eqv_v2.TM496.eqv (neg SBCv2_6x2_solved.nonhalt51))) :::
    (forever (pass_no EqvJoin02.TM2203.eqv (pass_no Eqv_v2.TM496.eqv (neg SBCv2_6x2_solved.nonhalt51)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt0)) :::
    (forever (neg CTLv1.nonhalt33397)) :::
    (forever (neg CTLv2_Part10_nonhalt570.nonhalt573)) :::
    (one (at_slot (slot RWLAccHaltv1.tm241)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13076)) :::
    (forever (neg FractalType1v5.TM2.nonhalt)) :::
    (forever (neg TCv1_Part01.tm72)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm23)) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt66)) :::
    (forever (pass_no EqvJoin03.TM3767.eqv (neg IndSBCv1.nonhalt66))) :::
    (forever (neg IndSBCv1.nonhalt60)) :::
    (forever (pass_no EqvJoin02.TM1476.eqv (neg IndSBCv1.nonhalt66))) :::
    (forever (pass_no EqvJoin02.TM1477.eqv (pass_no EqvJoin03.TM3767.eqv (neg IndSBCv1.nonhalt66)))) :::
    (forever (pass_no EqvJoin03.TM3768.eqv (neg RWL_mod_v5_Part04.nonhalt77219))) :::
    (one (pass Eqv_v2.TM617.eqv (root k165)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm222)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt67686)) :::
    (forever (pass_no Eqv_v2.TM508.eqv (neg M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH.PR74Prefix.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt75282)) :::
    (forever (pass_no EqvJoin02.TM2205.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2234.eqv) (pass_no EqvJoin01.TM436.eqv (neg NG_v1_Part01.nonhalt12218))))) :::
    (forever (pass_no EqvJoin01.TM47.eqv (neg RWL_mod_v4.nonhalt75282))) :::
    (forever (neg NG_v1_Part01.nonhalt11539)) :::
    (forever (pass_no EqvJoin02.TM2206.eqv (neg NG_v1_Part01.nonhalt11539))) :::
    (forever (neg CTLv2_Part09.nonhalt550)) :::
    (forever (neg FractalType1v2.nonhalt22)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3780.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1106.eqv) (neg CPS_LRU_v4.nonhalt68609)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75807)) :::
    k2791 :::
    (forever (neg CTLv1.nonhalt39322)) :::
    (forever (pass_no Eqv_v2.TM122.eqv (neg CTLv2_Tail.nonhalt621))) :::
    (forever (pass_no Eqv_v2.TM1743.eqv (neg HLv2_Part01.nonhalt49))) :::
    (forever (neg NG_v1_Part01.nonhalt11222)) :::
    (forever (neg RWL_mod_v4.nonhalt75276)) :::
    (forever (pass_no Eqv_v2.TM2284.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1535.eqv) (pass_no EqvJoin02.TM2052.eqv (pass_no Eqv_v2.TM1163.eqv (neg HLv2_Part01.nonhalt54)))))) :::
    (forever (neg IndBECv1.Others.nonhalt4)) :::
    (forever (neg SqrBell.TM1.nonhalt)) :::
    (forever (neg Indv3_Part04.nonhalt974)) :::
    (forever (neg CGASv1.nonhalt33)) :::
    (forever (pass_no EqvJoin04.TM4914.eqv (neg CGASv1.nonhalt33))) :::
    (forever (pass_no EqvJoin02.TM2207.eqv (pass_no EqvJoin04.TM4914.eqv (neg CGASv1.nonhalt33)))) :::
    (forever (neg BGSB.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4669.eqv (neg BGSB.TM2.nonhalt))) :::
    (forever (neg LongAccv1_Part01_tm1.tm10)) :::
    (forever (neg CounterFinned.TM9.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM113.eqv (neg IndSBCv1.nonhalt7))) :::
    (forever (pass_no EqvJoin03.TM3769.eqv (neg IndSBCv1.nonhalt66))) :::
    (forever (pass_no EqvJoin03.TM3770.eqv (neg IndSBCv1.nonhalt66))) :::
    (forever (neg NG_v1_Part01.nonhalt11430)) :::
    (forever (pass_no Eqv_v2.TM873.eqv (neg SBCv2_6x2_solved.nonhalt23))) :::
    (forever (neg RRBAv1_Part01.tm143)) :::
    (forever (pass_no EqvJoin04.TM4670.eqv (neg RRBAv1_Part01.tm143))) :::
    (forever (pass_no EqvJoin04.TM4671.eqv (neg RRBAv1_Part01.tm143))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm160)) eq_refl) :::
    (forever (neg Loop4v4.TM12.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4915.eqv (neg Loop4v4.TM12.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2208.eqv (neg Loop4v4.TM12.nonhalt))) :::
    (forever (neg CPS_LRU_v3.nonhalt56551)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm106)) eq_refl) :::
    (forever (neg TCv1_Part01.tm292)) :::
    (forever (neg IndBGAS_Part02.nonhalt13)) :::
    (forever (pass_no EqvJoin02.TM2209.eqv (neg IndBGAS_Part02.nonhalt13))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1025.eqv) (pass_no EqvJoin01.TM484.eqv (neg CTLv1.nonhalt24547)))) :::
    (one (pass Eqv_v2.Step3ToStep1.TM1.eqv (pass Eqv_v2.Step3ToStep1.TM6.eqv (pass Eqv_v3.TM278.eqv (pass Eqv_Misc.TM3.eqv (root k4479))))) eq_refl) :::
    (one (pass Eqv_v3.TM243.eqv (pass Eqv_v2.Step3ToStep1.TM1.eqv (pass Eqv_v2.Step3ToStep1.TM6.eqv (pass Eqv_v3.TM278.eqv (pass Eqv_Misc.TM3.eqv (root k4479)))))) eq_refl) :::
    (one (pass Eqv_v2.Step3ToStep1.TM6.eqv (pass Eqv_v3.TM278.eqv (pass Eqv_Misc.TM3.eqv (root k4479)))) eq_refl) :::
    (one (pass Eqv_v3.TM188.eqv (pass Eqv_v2.Step3ToStep1.TM6.eqv (pass Eqv_v3.TM278.eqv (pass Eqv_Misc.TM3.eqv (root k4479))))) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt460)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77188)) :::
    (one (pass Eqv_v3.TM244.eqv (pass Eqv_v2.Step3ToStep1.TM4.eqv (pass Eqv_v4.TM19.eqv (root k4479)))) eq_refl) :::
    (one (pass Eqv_v2.Step3ToStep1.TM4.eqv (pass Eqv_v4.TM19.eqv (root k4479))) eq_refl) :::
    (forever (neg FractalType1v4.TM4.nonhalt)) :::
    (forever (neg FARv4.nonhalt65)) :::
    (forever (neg TCv1_Part01.tm48)) :::
    (forever (neg CTLv1.nonhalt24575)) :::
    k2838 :::
    (forever (neg NG_v1_Part01.nonhalt11044)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76570)) :::
    (forever (neg IndBECv1.BL.nonhalt22)) :::
    (forever (neg FARv3.nonhalt233)) :::
    (forever (neg RRBAv4.tm362)) ::: nilC).
Qed.

Lemma part085
    (k2555 : Known (TM_from_str (List.nth 11 block087 "")))
    (k14843 : Known (TM_from_str (List.nth 133 block013 "")))
    (k2987 : Known (TM_from_str (List.nth 143 block085 "")))
    (k2977 : Known (TM_from_str (List.nth 133 block085 "")))
    (k2978 : Known (TM_from_str (List.nth 134 block085 "")))
    (k2982 : Known (TM_from_str (List.nth 138 block085 "")))
    (k2980 : Known (TM_from_str (List.nth 136 block085 "")))
    (k2993 : Known (TM_from_str (List.nth 149 block085 "")))
    (k573 : Known (TM_from_str (List.nth 52 block116 "")))
    (k2988 : Known (TM_from_str (List.nth 144 block085 "")))
    (k2991 : Known (TM_from_str (List.nth 147 block085 "")))
    (k2992 : Known (TM_from_str (List.nth 148 block085 "")))
    (k2995 : Known (TM_from_str (List.nth 151 block085 "")))
    (k2996 : Known (TM_from_str (List.nth 152 block085 "")))
    (k2997 : Known (TM_from_str (List.nth 153 block085 "")))
    (k3001 : Known (TM_from_str (List.nth 157 block085 "")))
    (k3002 : Known (TM_from_str (List.nth 158 block085 "")))
    (k3022 : Known (TM_from_str (List.nth 178 block085 "")))
    (k55 : Known (TM_from_str (List.nth 3 block125 "")))
    (k3033 : Known (TM_from_str (List.nth 189 block085 "")))
    (k3043 : Known (TM_from_str (List.nth 199 block085 "")))
    (k3058 : Known (TM_from_str (List.nth 214 block085 "")))
    (k1513 : Known (TM_from_str (List.nth 108 block100 ""))) : Covers (List.map TM_from_str block085).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv3_Part01.tm35)) eq_refl) :::
    (one (pass EqvJoin03.TM3771.eqv (at_slot (slot RWLAccHaltv3_Part01.tm35))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM863.eqv (neg FractalType1v5.TM11.nonhalt))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm68)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm120)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm148)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77257)) :::
    (one (pass EqvJoin03.TM3772.eqv (at_slot (slot RWLAccHaltv3_Part01.tm148))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm674)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM427.eqv (neg TCv1_Part01.tm113))) :::
    (forever (pass_no EqvJoin01.TM428.eqv (neg NG_v1_Part01.nonhalt11798))) :::
    (forever (neg Indv3_Part01.nonhalt117)) :::
    (forever (neg CPS_LRU_v4.nonhalt67082)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76069)) :::
    (forever (pass_no EqvJoin02.TM2210.eqv (neg RWL_mod_v5_First.nonhalt76069))) :::
    (forever (neg NG_v1_Part03.nonhalt13663)) :::
    (forever (neg SOC_3_3_v3.TM36.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm6)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2211.eqv (neg CPS_LRU_v4.nonhalt67082))) :::
    (forever (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm549)) eq_refl) :::
    (one (pass EqvJoin03.TM3773.eqv (at_slot (slot RWLAccHaltv3_Part02.tm549))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12803)) :::
    (forever (neg FARv1_Part01.nonhalt5)) :::
    (forever (neg CTLv1.nonhalt18240)) :::
    (forever (neg IndBECv1.Others.nonhalt2)) :::
    (forever (neg CTLv1.nonhalt22512)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm53)) eq_refl) :::
    (one (pos Rewrite106.TM106.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9812)) :::
    (forever (pass_no EqvJoin02.TM2212.eqv (neg CPS_LRU_v4.nonhalt67082))) :::
    (forever (pass_no EqvJoin02.TM2213.eqv (neg CPS_LRU_v4.nonhalt67082))) :::
    (forever (neg IndBGAS_Part01.nonhalt63)) :::
    (forever (neg TCv1_Part01.tm277)) :::
    (forever (neg CTLv1.nonhalt10019)) :::
    (one (at_slot (slot RWLAccHaltv1.tm517)) eq_refl) :::
    (forever (neg CTLv1.nonhalt18682)) :::
    (one (pass Eqv_v2.TM808.eqv (at_slot (slot RWLAccHaltv3_Part03.tm695))) eq_refl) :::
    (forever (neg CTLv1.nonhalt10880)) :::
    (forever (neg CTLv1.nonhalt15449)) :::
    (forever (pass_no EqvJoin04.TM5081.eqv (neg CTLv1.nonhalt15449))) :::
    (forever (neg CTLv1.nonhalt24436)) :::
    (forever (pass_no EqvJoin01.TM1279.eqv (neg Indv3_Part01.nonhalt113))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt72)) :::
    (forever (pass_no EqvJoin02.TM2214.eqv (neg CPS_LRU_v4.nonhalt67082))) :::
    (forever (pass_no EqvJoin02.TM2215.eqv (neg NG_v1_Part02.nonhalt12803))) :::
    (forever (pass_no EqvJoin02.TM2216.eqv (neg CPS_LRU_v4.nonhalt67082))) :::
    (forever (neg CTLv1.nonhalt18598)) :::
    (forever (neg CTLv1.nonhalt19579)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5016.eqv) (neg SBCv2.nonhalt12))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1118.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3755.eqv) (neg Loop4Mono.TM16.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2258.eqv (neg Loop4Mono.TM16.nonhalt))) :::
    (forever (neg RRBAv2.tm3)) :::
    (forever (neg NG_v1_Part02.nonhalt13016)) :::
    (forever (neg SOC_2_4_v8.TM245.nonhalt)) :::
    (forever (pass_no Eqv.TM28.eqv (neg FARv1_Part01.nonhalt47))) :::
    (forever (neg NG_v1_Part02.nonhalt12620)) :::
    (forever (pass_no EqvJoin01.TM429.eqv (neg Indv4_Part02.nonhalt23))) :::
    (forever (neg Indv3_Part04.nonhalt997)) :::
    (forever (neg FARv1_Part01.nonhalt91)) :::
    (one (at_slot (slot RWLAccHaltv5.tm336)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1043.eqv (neg CTLv1.nonhalt38199))) :::
    (forever (neg Indv3_Part01.nonhalt104)) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt602)) :::
    (forever (pass_no Eqv_v2.TM170.eqv (neg RRBAv4.tm253))) :::
    (forever (neg CGASv1.nonhalt34)) :::
    (forever (neg BECv1_6x2_solved.nonhalt67)) :::
    (one (at_slot (slot RWLAccHaltv6.tm151)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77185)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3778.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM588.eqv) (neg NG_v1_Part03.nonhalt13693)))) :::
    (forever (neg Indv3_Part05.nonhalt1598)) :::
    (one (pass EqvJoin01.TM430.eqv (pass (@iff_sym _ _ EqvJoin02.TM1458.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))))) eq_refl) :::
    (one (pass Eqv_v2.TM384.eqv (at_slot (slot RWLAccHaltv8_Part01_tm3_tm3.tm3))) eq_refl) :::
    (one (pass Eqv_v3.TM25.eqv (root k2555)) eq_refl) :::
    (one (pass Eqv_v2.TM2192.eqv (root k2555)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm168)) eq_refl) :::
    (forever (neg CTLv1.nonhalt18558)) :::
    (one (pass EqvJoin01.TM48.eqv (at_slot (slot RWLAccHaltv1.tm58))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM746.eqv (neg FARv1_Part01.nonhalt65))) :::
    (one (pass EqvJoin01.TM49.eqv (at_slot (slot RWLAccHaltv5.tm360))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12935)) :::
    (forever (neg NG_v1_Part01.nonhalt1094)) :::
    (forever (pass_no Eqv_v3.TM215.eqv (pass_no Eqv_v3.TM216.eqv (neg LongLoopv3_TM4.TM4.nonhalt)))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt86)) :::
    (forever (neg NG_v1_Part03.nonhalt13586)) :::
    (one (pass Eqv_Misc.TM54.eqv (pass Eqv_v3.TM263.eqv (root k14843))) eq_refl) :::
    (one (pass Eqv_v3.TM253.eqv (pass Eqv_Misc.TM54.eqv (pass Eqv_v3.TM263.eqv (root k14843)))) eq_refl) :::
    (forever (neg CTLv1.nonhalt18016)) :::
    (one (pass EqvJoin02.TM2218.eqv (at_slot (slot RWLAccHaltv6.tm151))) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt21)) :::
    (forever (neg FARv1_Part01.nonhalt27)) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM786.eqv) (pass EqvJoin01.TM649.eqv (pass (@iff_sym _ _ EqvJoin02.TM2033.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM764.eqv) (pass EqvJoin01.TM564.eqv (pass (@iff_sym _ _ EqvJoin02.TM2031.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10647)) :::
    (one (pass EqvJoin01.TM431.eqv (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265)))) eq_refl) :::
    (forever (neg FractalType5v2.nonhalt5)) :::
    (forever (pass_no EqvJoin03.TM3774.eqv (neg FractalType5v2.nonhalt5))) :::
    (one (pass EqvJoin01.TM432.eqv (pass (@iff_sym _ _ EqvJoin04.TM4639.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1904)) eq_refl) :::
    (one (pass EqvJoin01.TM750.eqv (at_slot (slot RWLAccHaltv3_Part01.tm265))) eq_refl) :::
    (one (pass EqvJoin01.TM433.eqv (pass (@iff_sym _ _ EqvJoin02.TM2101.eqv) (pass EqvJoin02.TM2100.eqv (at_slot (slot RWLAccHaltv3_Part01.tm265))))) eq_refl) :::
    (one (pass EqvJoin01.TM434.eqv (pass EqvJoin02.TM2100.eqv (at_slot (slot RWLAccHaltv3_Part01.tm265)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1734.eqv (neg CounterClass1.CounterClass1.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM395.eqv (neg CounterClass1.CounterClass1.TM1.nonhalt))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2217.eqv) (pass EqvJoin01.TM430.eqv (pass (@iff_sym _ _ EqvJoin02.TM1458.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265)))))) eq_refl) :::
    (one (pass EqvJoin02.TM1478.eqv (pass (@iff_sym _ _ EqvJoin02.TM2217.eqv) (pass EqvJoin01.TM430.eqv (pass (@iff_sym _ _ EqvJoin02.TM1458.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1177.eqv) (neg CPS_LRU_v4.nonhalt67852))) :::
    (one (pass Eqv_v2.TM1264.eqv (root k2987)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76278)) :::
    (forever (neg RRBAv5.tm1888)) :::
    (one (pass EqvJoin02.TM1479.eqv (at_slot (slot RWLAccHaltv1.tm58))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1480.eqv (pass_no EqvJoin03.TM3768.eqv (neg RWL_mod_v5_Part04.nonhalt77219)))) :::
    (forever (neg NG_v1_Part04.nonhalt13737)) :::
    (forever (neg TCv1_Part01.tm10)) :::
    (forever (neg FARv1_Part02.nonhalt130)) :::
    (one (pass EqvJoin02.TM1481.eqv (pass EqvJoin02.TM2181.eqv (at_slot (slot RWLAccHaltv1.tm2630)))) eq_refl) :::
    (one (pass EqvJoin01.TM50.eqv (pass EqvJoin02.TM1479.eqv (at_slot (slot RWLAccHaltv1.tm58)))) eq_refl) :::
    (forever (neg CTLv1.nonhalt36481)) :::
    (forever (pass_no Eqv_v2.TM1670.eqv (neg RWLAcc_v2_Part01.nonhalt39))) :::
    (forever (pass_no EqvJoin02.TM2219.eqv (neg CTLv1.nonhalt33397))) :::
    (one (pos CSv1.TM22H.halt) eq_refl) :::
    (one (pass Eqv_v3.TM584.eqv (pos CSv1.TM22H.halt)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2400.eqv (neg RRBAv4.tm1398))) :::
    (forever (neg RRBAv4.tm20)) :::
    (forever (pass_no EqvJoin04.TM4568.eqv (neg RRBAv4.tm20))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76183)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt1)) :::
    (forever (neg PR_SBC.TM1.nonhalt)) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2040.eqv) (pass EqvJoin02.TM2039.eqv (pass EqvJoin01.TM891.eqv (pass (@iff_sym _ _ EqvJoin02.TM1980.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))))) eq_refl) :::
    (one (pass EqvJoin01.TM51.eqv (pass EqvJoin02.TM1478.eqv (pass (@iff_sym _ _ EqvJoin02.TM2217.eqv) (pass EqvJoin01.TM430.eqv (pass (@iff_sym _ _ EqvJoin02.TM1458.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265)))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4531.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2037.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2162.eqv) (at_slot (slot UBRRBAHaltv2.tm47))))) eq_refl) :::
    (one (pass EqvJoin01.TM52.eqv (pass (@iff_sym _ _ EqvJoin02.TM2217.eqv) (pass EqvJoin01.TM430.eqv (pass (@iff_sym _ _ EqvJoin02.TM1458.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2030.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265))))))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76040)) :::
    k2977 :::
    k2978 :::
    (one (pass Eqv_v3.TM68.eqv (pass Eqv_v3.TM69.eqv (root k2982))) eq_refl) :::
    k2980 :::
    (forever (neg Sk1like_TC_v1.TM3.nonhalt)) :::
    k2982 :::
    (forever (neg TCv1_Part01.tm239)) :::
    (one (pass Eqv_v3.TM70.eqv (root k2993)) eq_refl) :::
    (one (pass Eqv_v3.TM72.eqv (pass Eqv_v3.TM73.eqv (root k573))) eq_refl) :::
    (one (pass Eqv_v3.TM73.eqv (root k573)) eq_refl) :::
    k2987 :::
    k2988 :::
    (forever (neg Indv6.tm436)) :::
    (forever (neg TCv1_Part01.tm290)) :::
    k2991 :::
    k2992 :::
    k2993 :::
    (one (pass Eqv.TM31.eqv (root k2991)) eq_refl) :::
    k2995 :::
    k2996 :::
    k2997 :::
    (one (pass Eqv_v3.TM67.eqv (pass Eqv_v3.TM68.eqv (pass Eqv_v3.TM69.eqv (root k2982)))) eq_refl) :::
    (forever (neg TCv3.TM2.nonhalt)) :::
    (one (pass Eqv_v3.TM66.eqv (pass Eqv.TM31.eqv (root k2991))) eq_refl) :::
    k3001 :::
    k3002 :::
    (one (pass Eqv_v3.TM71.eqv (pass Eqv_v3.TM72.eqv (pass Eqv_v3.TM73.eqv (root k573)))) eq_refl) :::
    (forever (neg IndBECv1.Others.nonhalt8)) :::
    (forever (neg RRBAv1_Part01.tm80)) :::
    (forever (neg Indv3_Part05.nonhalt1465)) :::
    (forever (neg TCv2_Part01.tm11)) :::
    (forever (neg RWL_mod_v4.nonhalt72080)) :::
    (forever (neg NG_v1_Part02.nonhalt12712)) :::
    (forever (pass_no EqvJoin02.TM2220.eqv (neg NG_v1_Part02.nonhalt12712))) :::
    (forever (pass_no EqvJoin02.TM2221.eqv (neg NG_v1_Part02.nonhalt12712))) :::
    (forever (neg NG_v1_Part01.nonhalt11819)) :::
    (forever (neg NG_v1_Part02.nonhalt12583)) :::
    (one (pass EqvJoin01.TM53.eqv (at_slot (slot RWLAccHaltv1.tm2243))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM539.eqv (neg RWL_mod_v4.nonhalt60306))) :::
    (forever (pass_no EqvJoin01.TM435.eqv (neg RWL_mod_v5_Part03.nonhalt76800))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76089)) :::
    (forever (neg CTLv2_Part08.nonhalt479)) :::
    (forever (neg NG_v1_Part02.nonhalt12937)) :::
    (forever (neg RWL_mod_v4.nonhalt75643)) :::
    (forever (neg NG_v1_Part03.nonhalt13638)) :::
    k3022 :::
    (forever (neg NG_v1_Part02.nonhalt13297)) :::
    (one (pass Eqv_v3.TM15.eqv (pass Eqv_v3.TM16.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55))))) eq_refl) :::
    (one (pass Eqv_v2.TM2229.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55)))) eq_refl) :::
    (one (pass Eqv_v2.TM2587.eqv (pass Eqv_v3.TM14.eqv (pass Eqv_v3.TM15.eqv (pass Eqv_v3.TM16.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55))))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm67)) eq_refl) :::
    (one (pass EqvJoin02.TM1482.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (one (pass EqvJoin02.TM2222.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt8240)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76831)) :::
    (one (pass Eqv_v2.TM1350.eqv (root k55)) eq_refl) :::
    k3033 :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm3_tm4.tm4)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75237)) :::
    (forever (pass_no Eqv_v2.TM820.eqv (neg FARv3.nonhalt249))) :::
    (forever (pass_no Eqv_v2.TM1872.eqv (neg FARv1_Part01.nonhalt79))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt161)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm30)) eq_refl) :::
    (one (pass Eqv_v2.TM1614.eqv (at_slot (slot UBRRBAHaltv1.tm30))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM54.eqv (neg NG_v1_Part03.nonhalt13424))) :::
    (forever (pass_no EqvJoin01.TM55.eqv (neg NG_v1_Part03.nonhalt13507))) :::
    k3043 :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1187.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4208.eqv) (neg CPS_LRU_v3.nonhalt55611)))) :::
    (one (pass Eqv_v2.TM349.eqv (pass Eqv_v3.TM558.eqv (pos BECv10.TM5.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM392.eqv (pos BECv10.TM5.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM898.eqv (pass (@iff_sym _ _ Eqv_v2.TM248.eqv) (pass Eqv_v3.TM605.eqv (pos BECv10.TM5.halt)))) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt55712)) :::
    (forever (pass_no EqvJoin02.TM2223.eqv (neg RWL_mod_v3.nonhalt55712))) :::
    (forever (pass_no EqvJoin01.TM56.eqv (neg RWL_mod_v3.nonhalt55712))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77258)) :::
    (forever (pass_no EqvJoin02.TM2224.eqv (neg RWL_mod_v5_Part04.nonhalt77258))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77262)) :::
    (forever (neg PR_ChaoticAckBell.TM3.nonhalt)) :::
    (one (pass Eqv_v2.TM1495.eqv (at_slot (slot RWLAccHaltv3_Part04.tm706))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11262)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm649)) eq_refl) :::
    k3058 :::
    (one (pos CCA9.TM21.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1705)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13098)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1749.eqv) (pass_no (@iff_sym _ _ Eqv_Misc.TM43.eqv) (pass_no Eqv_Misc.TM44.eqv (neg M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD.TM1.nonhalt))))) :::
    (forever (neg CTLv2_Part09.nonhalt544)) :::
    (one (pos CCA9.TM22.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2414)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12663)) :::
    (forever (pass_no EqvJoin03.TM3775.eqv (neg CTLv2_Part09.nonhalt544))) :::
    (forever (neg IndBECv1.hlin.nonhalt7)) :::
    (one (at_slot (slot RWLAccHaltv5.tm413)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm624)) eq_refl) :::
    (one (pass EqvJoin02.TM2225.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (one (pass EqvJoin02.TM2226.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (one (pass EqvJoin02.TM2227.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (one (pass EqvJoin01.TM57.eqv (pass EqvJoin02.TM1482.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67)))) eq_refl) :::
    (one (pass EqvJoin01.TM58.eqv (pass EqvJoin02.TM2222.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67)))) eq_refl) :::
    (one (pass EqvJoin01.TM59.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (one (pass EqvJoin02.TM2228.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (one (pass Eqv_v2.TM2055.eqv (pass Eqv_v3.TM18.eqv (root k55))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2229.eqv) (pass Eqv_v2.TM1741.eqv (at_slot (slot RWLAccHaltv3_Only_tm769.tm769)))) eq_refl) :::
    (one (pass Eqv_v2.TM1741.eqv (at_slot (slot RWLAccHaltv3_Only_tm769.tm769))) eq_refl) :::
    (one (pass EqvJoin02.TM2230.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (one (pass EqvJoin02.TM2231.eqv (at_slot (slot RWLAccHaltv3_Part01.tm67))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12601)) :::
    (forever (neg TCv1_Part01.tm153)) :::
    (forever (neg SOMDCv1.TM1.nonhalt)) :::
    (forever (neg SOMDCv1.TM3.nonhalt)) :::
    (one (pass Eqv_v2.TM317.eqv (root k1513)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1600.eqv) (pass_no EqvJoin04.TM4660.eqv (pass_no Eqv_v2.TM596.eqv (neg SOMDCv1.TM1.nonhalt))))) :::
    (one (pass Eqv_v3.TM16.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55)))) eq_refl) :::
    (one (pass Eqv_v2.TM1871.eqv (pass Eqv_v3.TM15.eqv (pass Eqv_v3.TM16.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55)))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2331.eqv) (pass_no EqvJoin02.TM2157.eqv (neg SBCv2.nonhalt2)))) :::
    (one (pass Eqv_v2.TM692.eqv (pass Eqv_v3.TM14.eqv (pass Eqv_v3.TM15.eqv (pass Eqv_v3.TM16.eqv (pass Eqv_v3.TM17.eqv (pass Eqv_v3.TM18.eqv (root k55))))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1849.eqv) (pass_no EqvJoin02.TM2063.eqv (neg SBCv2.nonhalt2)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76117)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm614)) eq_refl) :::
    (one (pass EqvJoin03.TM3776.eqv (at_slot (slot RWLAccHaltv3_Part02.tm614))) eq_refl) :::
    (forever (neg IndBECv1.BL.nonhalt19)) :::
    (forever (neg FARv1_Part01.nonhalt73)) ::: nilC).
Qed.

Lemma part084
    (k3132 : Known (TM_from_str (List.nth 33 block084 "")))
    (k10004 : Known (TM_from_str (List.nth 315 block041 "")))
    (k3151 : Known (TM_from_str (List.nth 52 block084 "")))
    (k3153 : Known (TM_from_str (List.nth 54 block084 "")))
    (k15127 : Known (TM_from_str (List.nth 70 block011 "")))
    (k3224 : Known (TM_from_str (List.nth 125 block084 "")))
    (k3263 : Known (TM_from_str (List.nth 164 block084 ""))) : Covers (List.map TM_from_str block084).
Proof.
  exact (
    (forever (neg FARv1_Part01.nonhalt105)) :::
    (forever (neg IndBECv1.hlin.nonhalt8)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm67)) eq_refl) :::
    (one (pass EqvJoin02.TM2232.eqv (at_slot (slot UBRRBAHaltv2.tm67))) eq_refl) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt596)) :::
    (forever (pass_no EqvJoin02.TM2233.eqv (neg NG_v1_Part03.nonhalt13586))) :::
    (forever (neg FractalType0.TM35.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt13213)) :::
    (forever (neg FractalType0.TM34.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM60.eqv (neg CTLv1.nonhalt24156))) :::
    (forever (pass_no EqvJoin01.TM61.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2204.eqv) (neg RWL_mod_v4.nonhalt75282)))) :::
    (forever (pass_no EqvJoin04.TM5195.eqv (neg CTLv1.nonhalt24575))) :::
    (forever (pass_no EqvJoin01.TM436.eqv (neg NG_v1_Part01.nonhalt12218))) :::
    (forever (pass_no EqvJoin01.TM437.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1456.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2234.eqv) (pass_no EqvJoin01.TM436.eqv (neg NG_v1_Part01.nonhalt12218))))))) :::
    (forever (pass_no EqvJoin04.TM4830.eqv (neg BECv1_6x2_solved.nonhalt67))) :::
    (forever (pass_no EqvJoin03.TM3777.eqv (pass_no EqvJoin04.TM4830.eqv (neg BECv1_6x2_solved.nonhalt67)))) :::
    (forever (neg CTLv1.nonhalt11315)) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm5_tm5.tm5)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1226.eqv (neg SBCv2_6x2_solved.nonhalt3))) :::
    (forever (neg NG_v1_Part02.nonhalt12770)) :::
    (forever (neg CTLv2_Part08.nonhalt465)) :::
    (forever (pass_no Eqv_v3.TM196.eqv (neg FIBv5.TM2.nonhalt))) :::
    (forever (neg FIBv5.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM195.eqv (neg FIBv5.TM1.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM588.eqv) (neg NG_v1_Part03.nonhalt13693))) :::
    (forever (neg SBCv2.nonhalt12)) :::
    (forever (pass_no Eqv_v3.TM486.eqv (neg FARv1_Part03_nonhalt139.nonhalt139))) :::
    (forever (neg ChaoticFractalOthers_v1_Fast_Shift.TM3.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM485.eqv (pass_no Eqv_v3.TM486.eqv (neg FARv1_Part03_nonhalt139.nonhalt139)))) :::
    (forever (neg CTLv1.nonhalt16768)) :::
    (forever (neg NG_v1_Part03.nonhalt13619)) :::
    (forever (neg CPS_LRU_v4.nonhalt64386)) :::
    (forever (pass_no Eqv_WordPairs.TM82.eqv (neg Sk1Machines_v2.TM26.nonhalt))) :::
    k3132 :::
    (forever (neg NG_v1_Part01.nonhalt11620)) :::
    (one (pos SOC_2_3_v5.TM177.halt) eq_refl) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm1)) eq_refl) :::
    (forever (neg CounterClass1.CounterClass1.TM11.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM632.eqv (neg CounterClass1.CounterClass1.TM11.nonhalt))) :::
    (forever (neg RWL_mod_v3.nonhalt57638)) :::
    (forever (neg NG_v1_Part01.nonhalt10928)) :::
    (forever (pass_no EqvJoin02.TM2235.eqv (neg NG_v1_Part01.nonhalt10928))) :::
    (forever (neg CTLv1.nonhalt13522)) :::
    (forever (pass_no EqvJoin03.TM3779.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3780.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1106.eqv) (neg CPS_LRU_v4.nonhalt68609))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1106.eqv) (neg CPS_LRU_v4.nonhalt68609))) :::
    (forever (neg CPS_LRU_v4.nonhalt64731)) :::
    (forever (neg FARv1_Part01.nonhalt98)) :::
    (one (pass Eqv_Misc.TM56.eqv (root k10004)) eq_refl) :::
    (forever (neg TCv1_Part01.tm50)) :::
    (forever (neg NG_v1_Part02.nonhalt13190)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm37)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1951.eqv) (pass EqvJoin03.TM3744.eqv (pass Eqv_v2.TM2043.eqv (at_slot (slot RRBAHaltv1_Short.tm37))))) eq_refl) :::
    k3151 :::
    (one (pass Eqv_RegularPairs.TM107.eqv (root k3151)) eq_refl) :::
    k3153 :::
    (forever (neg LongLoopv2.TM1.nonhalt)) :::
    (forever (neg CTLv1.nonhalt18265)) :::
    (forever (neg CPS_LRU_v4.nonhalt67386)) :::
    (forever (pass_no EqvJoin02.TM2236.eqv (neg CPS_LRU_v4.nonhalt67386))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM896.eqv) (neg RWL_mod_v4.nonhalt73188))) :::
    (forever (pass_no EqvJoin02.TM2237.eqv (neg CPS_LRU_v4.nonhalt67386))) :::
    (forever (pass_no EqvJoin02.TM2238.eqv (neg CPS_LRU_v4.nonhalt67386))) :::
    (one (pos M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.TM1.halt) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM41.eqv) (pass Eqv_Misc.TM42.eqv (root k15127))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77063)) :::
    (forever (pass_no Eqv_v2.TM2226.eqv (neg FractalMisc.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2239.eqv (neg NG_v1_Part02.nonhalt12803))) :::
    (forever (neg FARv1_Part01.nonhalt99)) :::
    (forever (neg TCv1_Part01.tm347)) :::
    (forever (neg TCv1_Part01.tm341)) :::
    (forever (pass_no EqvJoin01.TM1182.eqv (pass_no EqvJoin02.TM2014.eqv (neg RWL_mod_v4.nonhalt67949)))) :::
    (forever (neg NG_v1_Part01.nonhalt7566)) :::
    (forever (neg RWL_mod_v4.nonhalt72165)) :::
    (forever (neg NG_v1_Part01.nonhalt10859)) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm13.tm13)) eq_refl) :::
    (forever (neg CTLv1.nonhalt10740)) :::
    (forever (neg TCv1_Part01.tm121)) :::
    (forever (neg NG_v1_Part03.nonhalt13562)) :::
    (forever (pass_no EqvJoin01.TM62.eqv (neg NG_v1_Part01.nonhalt10859))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76670)) :::
    (forever (neg Indv5_Part02.nonhalt40)) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM1120.eqv) (pass EqvJoin01.TM733.eqv (at_slot (slot RWLAccHaltv5.tm366)))) eq_refl) :::
    (forever (neg RWL_mod_v2.nonhalt30353)) :::
    (forever (neg RWL_mod_v2.nonhalt34643)) :::
    (forever (neg NG_v1_Part01.nonhalt11270)) :::
    (forever (neg RWL_mod_v2.nonhalt34692)) :::
    (forever (neg IndSBCv1.nonhalt103)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1247)) eq_refl) :::
    (forever (neg TCv1_Part01.tm342)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1086)) eq_refl) :::
    (one (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086))) eq_refl) :::
    (forever (neg RWL_mod_v2.nonhalt35988)) :::
    (forever (neg NG_v1_Part03.nonhalt13540)) :::
    (forever (neg NG_v1_Part04.nonhalt13721)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2241.eqv) (neg CPS_LRU_v4.nonhalt67685))) :::
    (forever (neg NG_v1_Part03.nonhalt13432)) :::
    (forever (neg TCv1_Part01.tm249)) :::
    (forever (neg Indv3_Part03.nonhalt737)) :::
    (forever (neg CTLv1.nonhalt23712)) :::
    (forever (neg NG_v1_Part03.nonhalt13428)) :::
    (forever (pass_no EqvJoin03.TM3781.eqv (neg NG_v1_Part03.nonhalt13432))) :::
    (forever (neg NG_v1_Part03.nonhalt13486)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77246)) :::
    (forever (pass_no EqvJoin03.TM3782.eqv (neg TCv1_Part01.tm249))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77245)) :::
    (forever (neg NG_v1_Part01.nonhalt12013)) :::
    (forever (neg NG_v1_Part03.nonhalt13480)) :::
    (forever (neg NG_v1_Part03.nonhalt13709)) :::
    (forever (neg CPS_LRU_v4.nonhalt67685)) :::
    (forever (neg Indv3_Part01.nonhalt177)) :::
    (forever (neg CTLv1.nonhalt24392)) :::
    (forever (pass_no EqvJoin04.TM4916.eqv (neg NG_v1_Part04.nonhalt13721))) :::
    (forever (neg NG_v1_Part02.nonhalt13245)) :::
    (forever (pass_no EqvJoin03.TM3783.eqv (neg Indv3_Part01.nonhalt177))) :::
    (forever (pass_no EqvJoin01.TM63.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2241.eqv) (neg CPS_LRU_v4.nonhalt67685)))) :::
    (forever (pass_no EqvJoin03.TM3784.eqv (pass_no EqvJoin04.TM4916.eqv (neg NG_v1_Part04.nonhalt13721)))) :::
    (forever (pass_no EqvJoin03.TM3785.eqv (neg NG_v1_Part02.nonhalt13245))) :::
    (forever (neg NG_v1_Part01.nonhalt10805)) :::
    (forever (pass_no EqvJoin03.TM3786.eqv (neg Indv3_Part01.nonhalt177))) :::
    (forever (neg SBCv7.TM15.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4672.eqv (neg NG_v1_Part01.nonhalt10928))) :::
    (forever (neg RWL_mod_v2.nonhalt30914)) :::
    (forever (pass_no EqvJoin01.TM64.eqv (neg RWL_mod_v2.nonhalt30353))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm276)) eq_refl) :::
    (forever (neg TCv1_Part01.tm55)) :::
    k3224 :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM50.eqv) (pos CCA3.TM1.halt)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13139)) :::
    (forever (neg NG_v1_Part02.nonhalt13080)) :::
    (forever (pass_no EqvJoin02.TM2242.eqv (neg NG_v1_Part02.nonhalt13080))) :::
    (forever (pass_no EqvJoin02.TM2243.eqv (neg NG_v1_Part02.nonhalt13080))) :::
    (forever (pass_no EqvJoin01.TM439.eqv (neg RWL_mod_v4.nonhalt69349))) :::
    (forever (pass_no EqvJoin01.TM440.eqv (pass_no EqvJoin02.TM2098.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM438.eqv) (neg RWL_mod_v4.nonhalt72165))))) :::
    (forever (neg CTLv1.nonhalt18633)) :::
    (one (pass Eqv_v2.TM1223.eqv (at_slot (slot RWLAccHaltv3_Part03.tm682))) eq_refl) :::
    (one (pass Eqv_v2.TM2411.eqv (pos SOMDCv2.TM2.halt)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM99.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1201.eqv) (pass_no Eqv_v3.TM630.eqv (pass_no Eqv_v2.TM2499.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM366.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt))) :::
    (forever (neg CTLv1.nonhalt39544)) :::
    (forever (pass_no EqvJoin01.TM441.eqv (pass_no EqvJoin02.TM1455.eqv (pass_no EqvJoin02.TM2098.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM438.eqv) (neg RWL_mod_v4.nonhalt72165)))))) :::
    (forever (pass_no EqvJoin04.TM5087.eqv (neg NG_v1_Part01.nonhalt10928))) :::
    (forever (pass_no EqvJoin02.TM2244.eqv (pass_no EqvJoin04.TM5087.eqv (neg NG_v1_Part01.nonhalt10928)))) :::
    (forever (pass_no Eqv_v2.TM462.eqv (neg IndSBCv1.nonhalt77))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM290.eqv) (pass_no EqvJoin04.TM4622.eqv (neg FractalType1v1_6x2_solved.nonhalt75)))) :::
    (forever (neg RWL_mod_v4.nonhalt71537)) :::
    (forever (neg FARv1_Part01.nonhalt19)) :::
    (forever (pass_no Eqv.TM14.eqv (neg FARv1_Part01.nonhalt19))) :::
    (forever (neg CTLv1.nonhalt19113)) :::
    (forever (neg NG_v1_Part01.nonhalt10750)) :::
    (forever (pass_no EqvJoin02.TM2245.eqv (neg NG_v1_Part01.nonhalt10750))) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm686)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt64958)) :::
    (forever (neg CPS_LRU_v4.nonhalt65983)) :::
    (forever (neg RWL_mod_v4.nonhalt74567)) :::
    (forever (neg CPS_LRU_v4.nonhalt68485)) :::
    (forever (pass_no EqvJoin02.TM2246.eqv (neg NG_v1_Part02.nonhalt13190))) :::
    (forever (pass_no EqvJoin01.TM65.eqv (neg RWL_mod_v3.nonhalt57638))) :::
    (forever (neg CPS_LRU_v3.nonhalt51902)) :::
    (forever (neg NG_v1_Part01.nonhalt9866)) :::
    (forever (pass_no EqvJoin04.TM4673.eqv (neg NG_v1_Part01.nonhalt9866))) :::
    (forever (neg RWL_mod_v4.nonhalt74670)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm29.tm29)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm66)) eq_refl) :::
    (forever (neg TCv1_Part01.tm47)) :::
    k3263 :::
    (one (at_slot (slot UBRRBAHaltv2.tm22)) eq_refl) :::
    (one (pass EqvJoin03.TM3787.eqv (at_slot (slot UBRRBAHaltv2.tm22))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1920.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4424.eqv) (pass_no Eqv_v2.TM2487.eqv (neg FractalType1v1_6x2_solved.nonhalt35))))) :::
    (forever (pass_no EqvJoin02.TM2247.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1950.eqv) (neg SBCv1_6x2_solved.nonhalt26)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt374)) :::
    (forever (pass_no EqvJoin02.TM1483.eqv (neg SBCv1_6x2_solved.nonhalt374))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt251)) :::
    (forever (pass_no Eqv_v2.TM1413.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1882.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1526.eqv) (pass_no Eqv_v2.TM32.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2279.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt204)) :::
    (forever (pass_no EqvJoin02.TM1484.eqv (neg SBCv1_6x2_solved.nonhalt251))) :::
    (forever (pass_no Eqv_v2.TM468.eqv (neg SBCv8.TM27.nonhalt))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76367)) :::
    (forever (pass_no EqvJoin03.TM3788.eqv (neg RWL_mod_v5_First.nonhalt76367))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt339)) :::
    (forever (pass_no Eqv_v3.TM622.eqv (pass_no Eqv_v2.TM1189.eqv (neg SBCv8.TM24.nonhalt)))) ::: nilC).
Qed.

Lemma part083
    (k3843 : Known (TM_from_str (List.nth 564 block083 "")))
    (k3620 : Known (TM_from_str (List.nth 341 block083 "")))
    (k863 : Known (TM_from_str (List.nth 51 block107 "")))
    (k3901 : Known (TM_from_str (List.nth 622 block083 ""))) : Covers (List.map TM_from_str block083).
Proof.
  exact (
    (forever (neg SBCv2_6x2_solved.nonhalt192)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt24)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt171)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt38)) :::
    (forever (neg SOMDCv6.TM2.nonhalt)) :::
    (forever (neg SOMDCv6.TM1.nonhalt)) :::
    (forever (pass_no Eqv.TM45.eqv (pass_no Eqv.TM46.eqv (neg SBCv6a.TM1.nonhalt)))) :::
    (forever (pass_no Eqv.TM46.eqv (neg SBCv6a.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM161.eqv (neg SBCv6a.TM1.nonhalt))) :::
    (forever (neg SBCv6a.TM1.nonhalt)) :::
    (forever (neg SBCv3.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4675.eqv (neg SBCv3.TM4.nonhalt))) :::
    (forever (neg SBCv3.TM26.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4833.eqv (neg SBCv3.TM26.nonhalt))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt301)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt400)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt43)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt294)) :::
    (forever (pass_no EqvJoin02.TM2248.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2024.eqv) (neg SBCv1_6x2_solved.nonhalt328)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt96)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt298)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt62)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt96)) :::
    (forever (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))) :::
    (forever (pass_no EqvJoin04.TM4679.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1766.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3823.eqv) (pass_no Eqv_v2.TM2204.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt42)) :::
    (forever (pass_no Eqv_v2.TM2244.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3829.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no EqvJoin04.TM4569.eqv (neg SBCv1_6x2_solved.nonhalt62))) :::
    (forever (pass_no Eqv_v2.TM2362.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt235)) :::
    (forever (neg SBCv5.TM9.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM704.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1568.eqv) (pass_no Eqv_v2.TM1462.eqv (neg SBCv2_6x2_solved.nonhalt110))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt319)) :::
    (forever (pass_no Eqv_v2.TM1478.eqv (neg SBCv8.TM23.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3796.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3792.eqv) (neg SBCv1_6x2_solved.nonhalt319)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt30)) :::
    (forever (pass_no EqvJoin04.TM5018.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))) :::
    (forever (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))) :::
    (forever (pass_no EqvJoin04.TM4917.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3811.eqv) (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))))))) :::
    (forever (neg IndSBCv1.nonhalt36)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt8)) :::
    (forever (neg IndSBCv1.nonhalt29)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm652)) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt189)) :::
    (forever (pass_no Eqv_v2.TM213.eqv (neg SBCv2_6x2_solved.nonhalt53))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm16)) eq_refl) :::
    (one (pass EqvJoin02.TM2256.eqv (at_slot (slot RWLAccHaltv3_Part01.tm16))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9413)) :::
    (forever (neg CTLv2_Tail.nonhalt628)) :::
    (forever (pass_no Eqv_v2.TM1530.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2627.eqv) (pass_no Eqv_v2.TM2352.eqv (neg CTLv2_Tail.nonhalt628))))) :::
    (forever (pass_no EqvJoin03.TM3807.eqv (neg NG_v1_Part01.nonhalt9413))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5157.eqv) (neg CPS_LRU_v4.nonhalt67551))) :::
    (forever (neg CPS_LRU_v4.nonhalt67551)) :::
    (forever (pass_no EqvJoin03.TM3808.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5157.eqv) (neg CPS_LRU_v4.nonhalt67551)))) :::
    (one (pos PR_Loop4Mono.TM1.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11578)) :::
    (forever (pass_no EqvJoin01.TM1075.eqv (neg NG_v1_Part01.nonhalt9319))) :::
    (forever (pass_no EqvJoin02.TM1485.eqv (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no EqvJoin02.TM1486.eqv (pass_no EqvJoin04.TM4917.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3811.eqv) (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))))))) :::
    (forever (pass_no EqvJoin03.TM3809.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3792.eqv) (neg SBCv1_6x2_solved.nonhalt319)))) :::
    (forever (pass_no EqvJoin04.TM4681.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62)))) :::
    (forever (pass_no Eqv_v2.TM1236.eqv (pass_no Eqv_v3.TM622.eqv (pass_no Eqv_v2.TM1189.eqv (neg SBCv8.TM24.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1525.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2266.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1526.eqv) (pass_no Eqv_v2.TM32.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2279.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))) :::
    (forever (pass_no EqvJoin02.TM1487.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1525.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2266.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))))) :::
    (forever (pass_no Eqv_v2.TM40.eqv (neg SBCv8.TM27.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt90)) :::
    (forever (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))) :::
    (forever (neg SBCv5.TM13.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4572.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))) :::
    (forever (pass_no EqvJoin02.TM1488.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt248)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM859.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (forever (pass_no EqvJoin02.TM2259.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2254.eqv) (neg SBCv1_6x2_solved.nonhalt42)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1498.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM674.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3840.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (forever (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (forever (pass_no EqvJoin02.TM2260.eqv (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt356)) :::
    (forever (pass_no Eqv_v2.TM1113.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM760.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no EqvJoin03.TM3812.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3811.eqv) (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))))))) :::
    (forever (pass_no Eqv_v2.TM631.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1552.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3841.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (forever (pass_no EqvJoin03.TM3813.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3811.eqv) (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt238)) :::
    (forever (pass_no EqvJoin02.TM2261.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2253.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no Eqv_v2.TM2269.eqv (neg SBCv2_6x2_solved.nonhalt157))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1519.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3798.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2257.eqv) (neg SBCv5.TM13.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2098.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1546.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3838.eqv) (pass_no Eqv_v2.TM1971.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4572.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1521.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2258.eqv) (neg SBCv1_6x2_solved.nonhalt248)))) :::
    (forever (pass_no EqvJoin04.TM4682.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62)))) :::
    (forever (pass_no Eqv_v2.TM915.eqv (neg SBCv8.TM24.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298)))) :::
    (forever (pass_no Eqv_v3.TM211.eqv (neg SBCv8.TM27.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4683.eqv (neg SBCv1_6x2_solved.nonhalt130))) :::
    (forever (pass_no EqvJoin02.TM2270.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2254.eqv) (neg SBCv1_6x2_solved.nonhalt42)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt243)) :::
    (forever (pass_no EqvJoin02.TM1489.eqv (pass_no EqvJoin04.TM4569.eqv (neg SBCv1_6x2_solved.nonhalt62)))) :::
    (forever (pass_no Eqv_v2.TM1430.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2405.eqv) (pass_no EqvJoin02.TM1574.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3829.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (forever (pass_no EqvJoin02.TM1490.eqv (neg SBCv1_6x2_solved.nonhalt42))) :::
    (forever (pass_no Eqv_v2.TM2206.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3830.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no EqvJoin02.TM2271.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2254.eqv) (neg SBCv1_6x2_solved.nonhalt42)))) :::
    (forever (pass_no EqvJoin02.TM1491.eqv (neg SBCv1_6x2_solved.nonhalt319))) :::
    (forever (pass_no EqvJoin02.TM2272.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2255.eqv) (neg SBCv1_6x2_solved.nonhalt235)))) :::
    (forever (pass_no EqvJoin02.TM1492.eqv (neg SBCv1_6x2_solved.nonhalt30))) :::
    (forever (pass_no Eqv_v2.TM2379.eqv (pass_no EqvJoin02.TM1565.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1987.eqv) (pass_no EqvJoin04.TM5018.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no EqvJoin02.TM1493.eqv (neg SBCv5.TM9.nonhalt))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt110)) :::
    (forever (pass_no EqvJoin02.TM1494.eqv (neg SBCv1_6x2_solved.nonhalt319))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1074.eqv) (pass_no Eqv_v3.TM623.eqv (neg SBCv8.TM23.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM1495.eqv (pass_no EqvJoin03.TM3796.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3792.eqv) (neg SBCv1_6x2_solved.nonhalt319))))) :::
    (forever (pass_no EqvJoin02.TM1496.eqv (neg SBCv1_6x2_solved.nonhalt235))) :::
    (forever (pass_no EqvJoin03.TM3814.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3792.eqv) (neg SBCv1_6x2_solved.nonhalt319)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt87)) :::
    (forever (pass_no Eqv_v2.TM1892.eqv (pass_no EqvJoin02.TM2336.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2335.eqv) (pass_no Eqv_v2.TM347.eqv (neg SBCv2_6x2_solved.nonhalt87)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM674.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3840.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no EqvJoin02.TM1499.eqv (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))))) :::
    (forever (pass_no EqvJoin02.TM1500.eqv (pass_no EqvJoin02.TM2260.eqv (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))))))) :::
    (forever (pass_no EqvJoin02.TM1501.eqv (neg SBCv1_6x2_solved.nonhalt356))) :::
    (forever (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no EqvJoin02.TM1503.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM859.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no EqvJoin02.TM1504.eqv (pass_no EqvJoin02.TM2259.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2254.eqv) (neg SBCv1_6x2_solved.nonhalt42))))) :::
    (forever (pass_no EqvJoin04.TM4834.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3792.eqv) (neg SBCv1_6x2_solved.nonhalt319)))) :::
    (forever (pass_no EqvJoin04.TM4835.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3792.eqv) (neg SBCv1_6x2_solved.nonhalt319)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt279)) :::
    (forever (pass_no EqvJoin02.TM1505.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4572.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))) :::
    (forever (pass_no EqvJoin02.TM1506.eqv (neg SBCv5.TM13.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1507.eqv (neg SBCv2_6x2_solved.nonhalt90))) :::
    (forever (pass_no EqvJoin02.TM1508.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))))) :::
    (forever (pass_no Eqv_v2.TM2433.eqv (neg SBCv8.TM25.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1509.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))))) :::
    (forever (pass_no EqvJoin02.TM1510.eqv (neg SBCv1_6x2_solved.nonhalt248))) :::
    (forever (pass_no EqvJoin02.TM1511.eqv (pass_no EqvJoin04.TM4679.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62))))) :::
    (forever (neg SBCv3.TM28.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1512.eqv (pass_no EqvJoin04.TM4679.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62))))) :::
    (forever (neg SBCv3.TM8.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM394.eqv (neg SBCv1_6x2_solved.nonhalt57))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5162.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))) :::
    (forever (pass_no EqvJoin02.TM1513.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))) :::
    (forever (pass_no Eqv_v2.TM985.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3824.eqv) (pass_no Eqv_v2.TM2204.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2344.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2889.eqv) (pass_no Eqv_v2.TM1050.eqv (pass_no EqvJoin04.TM4682.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62))))))) :::
    (forever (pass_no Eqv_v2.TM1394.eqv (pass_no EqvJoin02.TM1584.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3823.eqv) (pass_no Eqv_v2.TM2204.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))))) :::
    (forever (neg SBCv3.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4684.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62)))) :::
    (forever (neg NG_v1_Part01.nonhalt12001)) :::
    (forever (neg Indv5_Part01.nonhalt14)) :::
    (forever (pass_no Eqv_v2.TM1994.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3841.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no Eqv_v2.TM2397.eqv (pass_no EqvJoin02.TM1554.eqv (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no EqvJoin02.TM1514.eqv (pass_no EqvJoin03.TM3812.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3811.eqv) (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))))))) :::
    (forever (pass_no EqvJoin02.TM1515.eqv (pass_no EqvJoin03.TM3813.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3811.eqv) (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))))))) :::
    (forever (pass_no EqvJoin02.TM1516.eqv (neg SBCv1_6x2_solved.nonhalt238))) :::
    (forever (pass_no EqvJoin02.TM1517.eqv (neg SBCv1_6x2_solved.nonhalt62))) :::
    (forever (pass_no Eqv_v2.TM1192.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM992.eqv) (pass_no EqvJoin04.TM5158.eqv (pass_no Eqv_v2.TM789.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5162.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))) :::
    (forever (pass_no Eqv_v2.TM1076.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3825.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))))) :::
    (forever (pass_no Eqv_v2.TM2160.eqv (pass_no EqvJoin02.TM1581.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62))) :::
    (forever (pass_no Eqv_v2.TM758.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3838.eqv) (pass_no Eqv_v2.TM1971.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4572.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))) :::
    (forever (pass_no EqvJoin02.TM1518.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2257.eqv) (neg SBCv5.TM13.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM662.eqv (pass_no EqvJoin02.TM1549.eqv (neg SBCv2_6x2_solved.nonhalt157)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3798.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (neg SBCv8.TM26.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1520.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2258.eqv) (neg SBCv1_6x2_solved.nonhalt248))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2251.eqv) (neg SBCv1_6x2_solved.nonhalt96))) :::
    (forever (neg SBCv3.TM143.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1522.eqv (neg SBCv1_6x2_solved.nonhalt96))) :::
    (forever (neg SBCv3.TM19.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1246.eqv (neg SBCv1_6x2_solved.nonhalt59))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2560.eqv) (pass_no EqvJoin02.TM1576.eqv (pass_no Eqv_v2.TM726.eqv (pass_no EqvJoin02.TM2261.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2253.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2253.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (pass_no EqvJoin02.TM2274.eqv (neg SBCv1_6x2_solved.nonhalt59))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1275.eqv) (pass_no EqvJoin02.TM1578.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1521.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (neg SBCv3.TM14.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2252.eqv) (neg SBCv1_6x2_solved.nonhalt96))) :::
    (forever (pass_no EqvJoin03.TM3815.eqv (neg NG_v1_Part01.nonhalt12001))) :::
    (forever (neg RWL_mod_v2.nonhalt34217)) :::
    (forever (neg Indv5_Part01.nonhalt18)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4676.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt144)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2262.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))) :::
    (forever (pass_no Eqv_v2.TM480.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2280.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (pass_no Eqv_v2.TM974.eqv (pass_no EqvJoin02.TM2146.eqv (neg SBCv1_6x2_solved.nonhalt41)))) :::
    (forever (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3816.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))) :::
    (forever (neg SBCv3.TM29.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))) :::
    (forever (pass_no EqvJoin04.TM4836.eqv (neg SBCv3.TM13.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1523.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2262.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298)))))) :::
    (forever (pass_no Eqv_v2.TM2181.eqv (pass_no EqvJoin02.TM2145.eqv (neg SBCv1_6x2_solved.nonhalt41)))) :::
    (forever (pass_no Eqv_v2.TM1784.eqv (neg SBCv1_6x2_solved.nonhalt92))) :::
    (forever (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (pass_no EqvJoin02.TM2281.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2264.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2265.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2276.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2266.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))) :::
    (forever (pass_no Eqv_v2.TM32.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2279.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))) :::
    (forever (neg SBCv3.TM34.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2267.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))) :::
    (forever (neg SBCv3.TM23.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1527.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1525.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2266.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))))) :::
    (forever (pass_no Eqv_v2.TM385.eqv (neg SBCv1_6x2_solved.nonhalt41))) :::
    (forever (pass_no Eqv_v2.TM2375.eqv (pass_no EqvJoin02.TM2688.eqv (neg SBCv1_6x2_solved.nonhalt92)))) :::
    (forever (pass_no EqvJoin02.TM1528.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2276.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2277.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2278.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2268.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2269.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt205)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5070.eqv) (neg NG_v1_Part01.nonhalt9816))) :::
    (forever (neg CTLv2_Tail.nonhalt624)) :::
    (forever (pass_no EqvJoin02.TM2283.eqv (neg CTLv2_Tail.nonhalt624))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm227)) eq_refl) :::
    (one (pass EqvJoin02.TM2284.eqv (at_slot (slot RWLAccHaltv3_Part01.tm227))) eq_refl) :::
    (one (pass EqvJoin02.TM2285.eqv (pass EqvJoin02.TM2284.eqv (at_slot (slot RWLAccHaltv3_Part01.tm227)))) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt260)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt33)) :::
    (forever (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))) :::
    (forever (pass_no Eqv_v2.TM855.eqv (neg SBCv2_6x2_solved.nonhalt96))) :::
    (forever (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))) :::
    (forever (pass_no EqvJoin04.TM4688.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2293.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1555.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2294.eqv) (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))))))) :::
    (forever (pass_no EqvJoin04.TM4837.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4831.eqv) (neg SBCv1_6x2_solved.nonhalt339)))) :::
    (forever (pass_no Eqv_v2.TM2280.eqv (neg FractalType1v1_6x2_solved.nonhalt42))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt45)) :::
    (forever (pass_no EqvJoin04.TM4838.eqv (pass_no Eqv_v2.TM2280.eqv (neg FractalType1v1_6x2_solved.nonhalt42)))) :::
    (forever (pass_no EqvJoin03.TM3820.eqv (neg FractalType1v1_6x2_solved.nonhalt45))) :::
    (forever (pass_no EqvJoin04.TM4839.eqv (pass_no Eqv_v2.TM2280.eqv (neg FractalType1v1_6x2_solved.nonhalt42)))) :::
    (forever (neg CPS_LRU_v4.nonhalt63847)) :::
    (one (pos CubicMachines_Cubic1718.TM17.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1432.eqv (neg SOC_4_4.TM3.nonhalt))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt179)) :::
    (forever (pass_no Eqv_v2.TM1638.eqv (pass_no Eqv_v3.TM211.eqv (neg SBCv8.TM27.nonhalt)))) :::
    (forever (neg FractalMisc.TM2.nonhalt)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt161)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm50)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3821.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3789.eqv) (neg SBCv1_6x2_solved.nonhalt339)))) :::
    (forever (pass_no Eqv_v2.TM1189.eqv (neg SBCv8.TM24.nonhalt))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt103)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt176)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt136)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt175)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm622)) eq_refl) :::
    (one (pass EqvJoin03.TM3822.eqv (at_slot (slot RWLAccHaltv3_Part02.tm622))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1043.eqv) (pass EqvJoin03.TM2890.eqv (pass (@iff_sym _ _ Eqv_v2.TM1498.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm622))))) eq_refl) :::
    (forever (neg CTLv1.nonhalt10779)) :::
    (forever (neg IndBGAS_Part02.nonhalt6)) :::
    (forever (pass_no Eqv_v2.TM2204.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))) :::
    (forever (pass_no Eqv_v2.TM726.eqv (pass_no EqvJoin02.TM2261.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2253.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))) :::
    (one (pass Eqv_v3.TM31.eqv (pass Eqv_v3.TM32.eqv (pass Eqv_v3.TM33.eqv (pass Eqv_v3.TM34.eqv (pass Eqv_Misc.TM61.eqv (root k3843)))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt366)) :::
    (forever (pass_no Eqv_v2.TM254.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))) :::
    (forever (neg SBCv5.TM8.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1128.eqv (neg SBCv2_6x2_solved.nonhalt90))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt276)) :::
    (forever (pass_no Eqv_v2.TM1971.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4572.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))) :::
    (forever (pass_no EqvJoin02.TM1529.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))) :::
    (forever (pass_no EqvJoin02.TM2292.eqv (neg SBCv5.TM8.nonhalt))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt157)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1550.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2286.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1548.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3837.eqv) (neg SBCv1_6x2_solved.nonhalt276)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1546.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3838.eqv) (pass_no Eqv_v2.TM1971.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4572.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1551.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2287.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))) :::
    (forever (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1555.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2294.eqv) (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt74)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1552.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3841.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1556.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2293.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1555.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2294.eqv) (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm27)) eq_refl) :::
    (one (pass Eqv_v3.TM38.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T100.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM28.eqv (pass Eqv_v3.TM29.eqv (pass Eqv_v3.TM30.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T493.halt)))) eq_refl) :::
    (one (pass Eqv_v3.TM27.eqv (pass Eqv_v3.TM28.eqv (pass Eqv_v3.TM29.eqv (pass Eqv_v3.TM30.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T493.halt))))) eq_refl) :::
    (one (pass Eqv_v3.TM39.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T343.halt)) eq_refl) :::
    (forever (neg SOMDCv1.TM10.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2002.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1498.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM674.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3840.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))) :::
    (forever (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1543.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3842.eqv) (neg SBCv1_6x2_solved.nonhalt74)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1708.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))) :::
    (forever (pass_no EqvJoin02.TM2295.eqv (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))))) :::
    (one (pass Eqv_v3.TM26.eqv (pass Eqv_v3.TM27.eqv (pass Eqv_v3.TM28.eqv (pass Eqv_v3.TM29.eqv (pass Eqv_v3.TM30.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T493.halt)))))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2296.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2286.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))) :::
    (forever (pass_no EqvJoin02.TM2297.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2286.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))) :::
    (forever (pass_no EqvJoin02.TM2298.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2294.eqv) (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))))) :::
    (forever (pass_no EqvJoin04.TM4576.eqv (pass_no EqvJoin02.TM2296.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2286.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt12)) :::
    (forever (neg RRBAv3.tm227)) :::
    (forever (pass_no EqvJoin02.TM1530.eqv (neg RRBAv3.tm227))) :::
    (forever (pass_no EqvJoin03.TM3843.eqv (neg RRBAv3.tm227))) :::
    (forever (pass_no EqvJoin02.TM1531.eqv (neg RRBAv3.tm227))) :::
    (forever (pass_no EqvJoin02.TM2299.eqv (pass_no EqvJoin02.TM2247.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1950.eqv) (neg SBCv1_6x2_solved.nonhalt26))))) :::
    (forever (neg Indv4_Part01.nonhalt16)) :::
    (forever (pass_no EqvJoin02.TM2300.eqv (neg TCv2_Part06.tm49))) :::
    (forever (pass_no EqvJoin02.TM2301.eqv (neg TCv2_Part06.tm49))) :::
    (forever (pass_no EqvJoin02.TM2302.eqv (neg TCv2_Part06.tm49))) :::
    (forever (pass_no EqvJoin02.TM2303.eqv (neg TCv2_Part06.tm49))) :::
    (forever (pass_no Eqv_v3.TM43.eqv (neg SBCv8.TM12.nonhalt))) :::
    (forever (neg SBCv8.TM12.nonhalt)) :::
    (forever (neg Indv3_Part01.nonhalt26)) :::
    (forever (pass_no EqvJoin02.TM1532.eqv (neg Indv4_Part01.nonhalt16))) :::
    (forever (pass_no EqvJoin02.TM2304.eqv (neg Indv4_Part01.nonhalt16))) :::
    (forever (neg SBCv10.TM5.nonhalt)) :::
    (forever (neg TCv2_Part03.tm23)) :::
    (forever (pass_no EqvJoin02.TM1533.eqv (pass_no EqvJoin02.TM2300.eqv (neg TCv2_Part06.tm49)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt29)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt142)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt268)) :::
    (forever (neg TCv1_Part01.tm81)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm684)) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt53512)) :::
    (forever (neg Indv3_Part01.nonhalt223)) :::
    (forever (neg Indv3_Part04.nonhalt978)) :::
    (forever (neg IndSBCv1.nonhalt39)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2305.eqv) (neg CPS_LRU_v3.nonhalt46952))) :::
    (forever (neg IndSBCv1.nonhalt38)) :::
    (forever (neg CPS_LRU_v3.nonhalt46952)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt281)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt120)) :::
    (forever (pass_no EqvJoin02.TM1534.eqv (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (pass_no EqvJoin02.TM1535.eqv (pass_no EqvJoin04.TM4688.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2293.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1555.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2294.eqv) (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1786.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt282)) :::
    (forever (pass_no Eqv_v2.TM511.eqv (neg SBCv2_6x2_solved.nonhalt64))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt367)) :::
    (forever (pass_no Eqv_v2.TM670.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2280.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (neg RRBAv3.tm455)) :::
    (forever (neg SOMDCv1.TM13.nonhalt)) :::
    k3620 :::
    (forever (neg SBCv1_6x2_solved.nonhalt244)) :::
    (forever (pass_no Eqv_v2.TM2310.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4676.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (pass_no EqvJoin02.TM2306.eqv (neg SBCv1_6x2_solved.nonhalt282))) :::
    (forever (pass_no EqvJoin02.TM1536.eqv (neg SBCv1_6x2_solved.nonhalt367))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt70)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2193.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))) :::
    (forever (pass_no Eqv_v2.TM1174.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3816.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (neg SBCv3.TM30.nonhalt)) :::
    (forever (neg SBCv3.TM22.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4577.eqv (neg SBCv1_6x2_solved.nonhalt33))) :::
    (forever (pass_no Eqv_v2.TM1299.eqv (pass_no EqvJoin02.TM2281.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt44)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt220)) :::
    (forever (pass_no Eqv_v2.TM2203.eqv (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))) :::
    (forever (pass_no EqvJoin02.TM2307.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2305.eqv) (neg CPS_LRU_v3.nonhalt46952)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm101)) eq_refl) :::
    (one (pass EqvJoin03.TM3844.eqv (at_slot (slot RWLAccHaltv3_Part01.tm101))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm554)) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt53451)) :::
    (forever (neg FractalMisc.TM3.nonhalt)) :::
    (forever (neg CPS_LRU_v3.nonhalt56742)) :::
    (forever (pass_no EqvJoin02.TM2308.eqv (neg CPS_LRU_v3.nonhalt56742))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt170)) :::
    (forever (pass_no EqvJoin03.TM3845.eqv (neg RRBAv3.tm227))) :::
    (forever (pass_no EqvJoin02.TM2309.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2286.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))) :::
    (forever (pass_no EqvJoin02.TM2310.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2286.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))) :::
    (forever (pass_no EqvJoin02.TM2311.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2286.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm99)) eq_refl) :::
    (one (pass EqvJoin02.TM2312.eqv (at_slot (slot UBRRBAHaltv2.tm99))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM971.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2276.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt143)) :::
    (forever (pass_no EqvJoin03.TM3847.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3846.eqv) (neg SBCv1_6x2_solved.nonhalt143)))) :::
    (one (at_slot (slot RWLAccHaltv7_Part02_tm24.tm24)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1537.eqv (neg SBCv1_6x2_solved.nonhalt251))) :::
    (forever (pass_no Eqv_v2.TM1402.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2279.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (pass_no EqvJoin02.TM2313.eqv (neg SBCv1_6x2_solved.nonhalt282))) :::
    (forever (pass_no EqvJoin02.TM1538.eqv (neg SBCv1_6x2_solved.nonhalt251))) :::
    (forever (pass_no EqvJoin02.TM2314.eqv (neg SBCv1_6x2_solved.nonhalt70))) :::
    (forever (pass_no Eqv_v2.TM819.eqv (pass_no EqvJoin02.TM1528.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2276.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))) :::
    (forever (pass_no Eqv_v2.TM2620.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))) :::
    (forever (neg SBCv3.TM35.nonhalt)) :::
    (forever (neg SBCv3.TM24.nonhalt)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt118)) :::
    (forever (pass_no Eqv_v2.TM2370.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2277.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt299)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt16)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1893.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2278.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))) :::
    (forever (neg CTLv1.nonhalt1253)) :::
    (forever (neg NG_v1_Part01.nonhalt10220)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2319.eqv) (neg SBCv1_6x2_solved.nonhalt173))) :::
    (forever (pass_no EqvJoin02.TM1539.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2319.eqv) (neg SBCv1_6x2_solved.nonhalt173)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt113)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt180)) :::
    (forever (pass_no Eqv_v3.TM388.eqv (neg BLECv3.TM3.nonhalt))) :::
    (forever (neg TCv2_Part05.tm39)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3799.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no EqvJoin02.TM2315.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3799.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))) :::
    (forever (neg TCv1_Part01.tm140)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3811.eqv) (pass_no EqvJoin04.TM4571.eqv (pass_no EqvJoin03.TM3810.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3797.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt296)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3800.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3792.eqv) (neg SBCv1_6x2_solved.nonhalt319))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt360)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt84)) :::
    (forever (pass_no EqvJoin02.TM2316.eqv (neg TCv2_Part05.tm39))) :::
    (forever (pass_no Eqv_v3.TM387.eqv (neg SBCv8.TM11.nonhalt))) :::
    (forever (neg BLECv3.TM3.nonhalt)) :::
    (forever (neg BLECv3.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2317.eqv (neg TCv2_Part05.tm39))) :::
    (forever (neg SBCv8.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2318.eqv (neg TCv2_Part05.tm39))) :::
    (forever (neg SBCv10.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1540.eqv (neg TCv2_Part05.tm39))) :::
    (forever (neg TCv2_Part06.tm51)) :::
    (forever (pass_no Eqv.TM41.eqv (neg BLECv3.TM3.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4678.eqv) (neg SBCv1_6x2_solved.nonhalt62))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt173)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3671.eqv) (neg SBCv1_6x2_solved.nonhalt130))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3672.eqv) (neg SBCv1_6x2_solved.nonhalt130))) :::
    (forever (pass_no EqvJoin03.TM3848.eqv (pass_no EqvJoin02.TM1925.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1599.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt15)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1599.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt154)) :::
    (forever (pass_no EqvJoin03.TM3849.eqv (pass_no EqvJoin02.TM1925.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1599.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130))))))) :::
    (forever (pass_no EqvJoin02.TM1541.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1599.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130)))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt36)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3673.eqv) (neg SBCv1_6x2_solved.nonhalt130))) :::
    (forever (neg IndSBCv1.nonhalt44)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3674.eqv) (neg SBCv1_6x2_solved.nonhalt130))) :::
    (forever (pass_no EqvJoin02.TM1542.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3671.eqv) (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt598)) :::
    (forever (pass_no EqvJoin04.TM5187.eqv (neg CTLv2_Part10_nonhalt585.nonhalt598))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt111)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3801.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3802.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3803.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt61)) :::
    (forever (pass_no EqvJoin02.TM2321.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2320.eqv) (neg SBCv1_6x2_solved.nonhalt61)))) :::
    (forever (pass_no Eqv_v2.TM1525.eqv (neg SOC_4_4.TM3.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2322.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (forever (pass_no EqvJoin02.TM2323.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (forever (neg IndBGAS_Part01.nonhalt82)) :::
    (forever (pass_no EqvJoin02.TM2324.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (forever (pass_no EqvJoin02.TM2325.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (one (pass Eqv_v3.TM466.eqv (root k863)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2326.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (one (pos PR_Loop4Mono.TM2.halt) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76368)) :::
    (forever (pass_no EqvJoin02.TM2327.eqv (neg RWL_mod_v5_First.nonhalt76368))) :::
    (forever (neg IndBGAS_Part02.nonhalt7)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76504)) :::
    (one (pass Eqv_v2.TM1257.eqv (pos CubicMachines_Cubic1718.TM18.halt)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm3)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm548)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))) :::
    (forever (pass_no EqvJoin02.TM2328.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))) :::
    (forever (pass_no EqvJoin02.TM2329.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm59)) eq_refl) :::
    (one (pass EqvJoin02.TM2330.eqv (at_slot (slot UBRRBAHaltv2.tm59))) eq_refl) :::
    (forever (neg Indv3_Part02.nonhalt318)) :::
    (forever (neg Indv3_Part02.nonhalt405)) :::
    (one (pos Fast23.TM23.halt) eq_refl) :::
    (forever (neg Indv1.nonhalt853)) :::
    (forever (neg Indv3_Part01.nonhalt61)) :::
    (forever (pass_no EqvJoin04.TM4578.eqv (neg Indv1.nonhalt853))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2332.eqv) (pass_no EqvJoin02.TM2331.eqv (neg Indv3_Part01.nonhalt61)))) :::
    (forever (pass_no EqvJoin02.TM2331.eqv (neg Indv3_Part01.nonhalt61))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm435)) eq_refl) :::
    (forever (neg SBCv3.TM12.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4918.eqv (neg SBCv3.TM12.nonhalt))) :::
    (forever (neg SBCv3.TM139.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4689.eqv (neg SBCv3.TM139.nonhalt))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt389)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt87)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt357)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt34)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1521.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4579.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4831.eqv) (neg SBCv1_6x2_solved.nonhalt339)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (one (pass Eqv_v3.TM33.eqv (pass Eqv_v3.TM34.eqv (pass Eqv_Misc.TM61.eqv (root k3843)))) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt386)) :::
    (forever (neg SBCv5.TM2.nonhalt)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt24)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1987.eqv) (pass_no EqvJoin04.TM5018.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1568.eqv) (pass_no Eqv_v2.TM1462.eqv (neg SBCv2_6x2_solved.nonhalt110)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1563.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1950.eqv) (neg SBCv1_6x2_solved.nonhalt26)))) :::
    (forever (neg SBCv8.TM23.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1952.eqv) (neg SBCv1_6x2_solved.nonhalt26)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3833.eqv) (neg SBCv1_6x2_solved.nonhalt366))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4831.eqv) (neg SBCv1_6x2_solved.nonhalt339))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3829.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (one (pass Eqv_v3.TM41.eqv (pass Eqv_v3.TM42.eqv (root k3843))) eq_refl) :::
    (one (pass Eqv_v3.TM42.eqv (root k3843)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3789.eqv) (neg SBCv1_6x2_solved.nonhalt339))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3823.eqv) (pass_no Eqv_v2.TM2204.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))) :::
    (one (pass Eqv_v3.TM37.eqv (at_slot (slot LongAccHaltv1_Part01_tm11.tm11))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3842.eqv) (neg SBCv1_6x2_solved.nonhalt74))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3840.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no EqvJoin02.TM1544.eqv (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))))) :::
    (forever (pass_no EqvJoin02.TM1545.eqv (pass_no EqvJoin02.TM2295.eqv (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3838.eqv) (pass_no Eqv_v2.TM1971.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4572.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))) :::
    (forever (pass_no EqvJoin02.TM1547.eqv (pass_no EqvJoin02.TM2292.eqv (neg SBCv5.TM8.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3837.eqv) (neg SBCv1_6x2_solved.nonhalt276))) :::
    (forever (pass_no EqvJoin02.TM1549.eqv (neg SBCv2_6x2_solved.nonhalt157))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2286.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (pass_no Eqv_v2.TM794.eqv (neg SBCv8.TM26.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2287.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3841.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no EqvJoin02.TM1553.eqv (neg SBCv1_6x2_solved.nonhalt74))) :::
    (forever (pass_no EqvJoin02.TM1554.eqv (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2294.eqv) (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2293.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1555.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2294.eqv) (pass_no EqvJoin04.TM4575.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))))))))) :::
    (one (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T343.halt) eq_refl) :::
    (one (pass EqvJoin02.TM1557.eqv (at_slot (slot RWLAccHaltv3_Part01.tm27))) eq_refl) :::
    (one (pass Eqv_v3.TM29.eqv (pass Eqv_v3.TM30.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T493.halt))) eq_refl) :::
    (one (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T493.halt) eq_refl) :::
    (one (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T100.halt) eq_refl) :::
    (forever (neg LongLoopv2.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1558.eqv (neg SOMDCv1.TM10.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1643.eqv) (pass_no EqvJoin02.TM1505.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4572.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1497.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM191.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3839.eqv) (pass_no EqvJoin04.TM5010.eqv (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))) :::
    (forever (pass_no EqvJoin02.TM1559.eqv (neg SBCv5.TM8.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1560.eqv (neg SBCv1_6x2_solved.nonhalt276))) :::
    (forever (pass_no Eqv_v2.TM2574.eqv (pass_no EqvJoin02.TM1507.eqv (neg SBCv2_6x2_solved.nonhalt90)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (neg SBCv8.TM25.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1562.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1561.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2288.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))))) :::
    (forever (neg NG_v1_Part02.nonhalt12450)) :::
    (forever (neg Indv4_Part03.nonhalt48)) :::
    (forever (pass_no EqvJoin02.TM2333.eqv (neg NG_v1_Part02.nonhalt12450))) :::
    (forever (neg Indv3_Part05.nonhalt1333)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3852.eqv) (neg SBCv1_6x2_solved.nonhalt386))) :::
    (one (pos SOC6.TM6.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1950.eqv) (neg SBCv1_6x2_solved.nonhalt26))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1951.eqv) (neg SBCv1_6x2_solved.nonhalt26))) :::
    (forever (neg LongLoopv3_TM1.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1564.eqv (neg SBCv1_6x2_solved.nonhalt24))) :::
    (forever (pass_no EqvJoin02.TM1565.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1987.eqv) (pass_no EqvJoin04.TM5018.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no EqvJoin02.TM1566.eqv (neg SBCv5.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1567.eqv (neg SBCv1_6x2_solved.nonhalt386))) :::
    (forever (pass_no Eqv_v2.TM1462.eqv (neg SBCv2_6x2_solved.nonhalt110))) :::
    (forever (pass_no EqvJoin02.TM1569.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1563.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1950.eqv) (neg SBCv1_6x2_solved.nonhalt26))))) :::
    (forever (pass_no Eqv_v3.TM623.eqv (neg SBCv8.TM23.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1952.eqv) (neg SBCv1_6x2_solved.nonhalt26))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt80)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3834.eqv) (neg SBCv1_6x2_solved.nonhalt366))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3835.eqv) (neg SBCv1_6x2_solved.nonhalt366))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3830.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no EqvJoin02.TM1571.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4831.eqv) (neg SBCv1_6x2_solved.nonhalt339)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no EqvJoin02.TM1573.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3833.eqv) (neg SBCv1_6x2_solved.nonhalt366)))) :::
    (forever (pass_no EqvJoin02.TM1574.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3829.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no EqvJoin04.TM4841.eqv (neg LongLoopv3_TM1.TM1.nonhalt))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt411)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4634.eqv) (neg SBCv1_6x2_solved.nonhalt26))) :::
    (forever (pass_no EqvJoin02.TM2334.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4634.eqv) (neg SBCv1_6x2_solved.nonhalt26)))) :::
    (forever (pass_no Eqv_v2.TM347.eqv (neg SBCv2_6x2_solved.nonhalt87))) :::
    (forever (pass_no EqvJoin02.TM2336.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2335.eqv) (pass_no Eqv_v2.TM347.eqv (neg SBCv2_6x2_solved.nonhalt87))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no EqvJoin02.TM1575.eqv (neg SBCv1_6x2_solved.nonhalt366))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM452.eqv) (pass_no EqvJoin02.TM1503.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM859.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    k3843 :::
    (forever (neg SOMDCv1.TM11.nonhalt)) :::
    (one (pass Eqv_v3.TM40.eqv (pass Eqv_v3.TM41.eqv (pass Eqv_v3.TM42.eqv (root k3843)))) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt317)) :::
    (forever (pass_no EqvJoin02.TM1576.eqv (pass_no Eqv_v2.TM726.eqv (pass_no EqvJoin02.TM2261.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2253.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3850.eqv) (neg SBCv1_6x2_solved.nonhalt34))) :::
    (forever (neg SBCv3.TM36.nonhalt)) :::
    (forever (neg SBCv3.TM33.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1577.eqv (neg SBCv1_6x2_solved.nonhalt34))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1857.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2253.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no EqvJoin03.TM3854.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3850.eqv) (neg SBCv1_6x2_solved.nonhalt34)))) :::
    (forever (pass_no EqvJoin02.TM2337.eqv (neg SBCv1_6x2_solved.nonhalt317))) :::
    (forever (neg SBCv3.TM17.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1578.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1521.eqv) (pass_no EqvJoin04.TM5017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4685.eqv) (pass_no EqvJoin02.TM1524.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM992.eqv) (pass_no EqvJoin04.TM5158.eqv (pass_no Eqv_v2.TM789.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5162.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))) :::
    (forever (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))) :::
    (forever (pass_no EqvJoin02.TM1580.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4579.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4831.eqv) (neg SBCv1_6x2_solved.nonhalt339))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3825.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))))) :::
    (forever (pass_no EqvJoin03.TM3855.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4832.eqv) (neg SBCv1_6x2_solved.nonhalt339)))) :::
    (forever (pass_no EqvJoin02.TM1581.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))) :::
    (forever (neg SOMDCv1.TM15.nonhalt)) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm11.tm11)) eq_refl) :::
    (one (pass Eqv_v3.TM34.eqv (pass Eqv_Misc.TM61.eqv (root k3843))) eq_refl) :::
    (one (pass Eqv_v3.TM36.eqv (pass Eqv_v3.TM37.eqv (at_slot (slot LongAccHaltv1_Part01_tm11.tm11)))) eq_refl) :::
    (one (pass Eqv_v2.TM2001.eqv (at_slot (slot LongAccHaltv1_Part01_tm1.tm7))) eq_refl) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm12_tm12.tm12)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1846)) eq_refl) :::
    (one (pass Eqv_Misc.TM63.eqv (pos SOMDCv10.TM4.halt)) eq_refl) :::
    (forever (neg M_1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1LAHHH.TM1.nonhalt)) :::
    (one (pass EqvJoin04.TM4842.eqv (at_slot (slot RWLAccHaltv1.tm1846))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm99)) eq_refl) :::
    (one (pass Eqv_v3.TM32.eqv (pass Eqv_v3.TM33.eqv (pass Eqv_v3.TM34.eqv (pass Eqv_Misc.TM61.eqv (root k3843))))) eq_refl) :::
    (forever (neg LongLoopv3_Short.TM14.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM35.eqv (neg Loop11.TM17.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2338.eqv (neg SOMDCv1.TM15.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1668.eqv (neg M_1RBHHH_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA.TM1.nonhalt))) :::
    (forever (neg LongLoopv2.TM10.nonhalt)) :::
    (one (pass EqvJoin02.TM2339.eqv (pass EqvJoin04.TM4842.eqv (at_slot (slot RWLAccHaltv1.tm1846)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM35.eqv) (root (forever (pass_no Eqv_v3.TM35.eqv (neg Loop11.TM17.nonhalt))))) eq_refl) :::
    (one (pos SOMDCv10.TM2.halt) eq_refl) :::
    (one (pos SOMDCv10.TM4.halt) eq_refl) :::
    (one (pass Eqv_Misc.TM61.eqv (root k3843)) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt311)) :::
    (forever (pass_no Eqv_v2.TM1580.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5162.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2318.eqv) (pass_no EqvJoin02.TM1513.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))) :::
    (forever (pass_no EqvJoin02.TM1582.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3789.eqv) (neg SBCv1_6x2_solved.nonhalt339)))) :::
    (forever (neg SBCv3.TM27.nonhalt)) :::
    (forever (neg SBCv3.TM32.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1583.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3789.eqv) (neg SBCv1_6x2_solved.nonhalt339)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3824.eqv) (pass_no Eqv_v2.TM2204.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3790.eqv) (neg SBCv1_6x2_solved.nonhalt339))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3791.eqv) (neg SBCv1_6x2_solved.nonhalt339))) :::
    (forever (neg SBCv3.TM18.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1584.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3823.eqv) (pass_no Eqv_v2.TM2204.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4570.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1502.eqv) (pass_no Eqv_v2.TM733.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3832.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))) :::
    (forever (pass_no Eqv_v2.TM1536.eqv (neg SBCv1_6x2_solved.nonhalt71))) :::
    (one (pass Eqv_v3.TM30.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T493.halt)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM952.eqv (neg SBCv1_6x2_solved.nonhalt229))) :::
    (forever (pass_no Eqv_v2.TM1576.eqv (neg SBCv2_6x2_solved.nonhalt53))) :::
    k3901 :::
    (forever (pass_no Eqv_v3.TM358.eqv (neg CounterFinned.TM13.nonhalt))) :::
    (forever (neg CounterFinned.TM13.nonhalt)) :::
    (forever (neg Indv3_Part05.nonhalt1395)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1277.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2998.eqv) (pass_no EqvJoin01.TM1268.eqv (neg Indv3_Part05.nonhalt1395))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt68)) :::
    (forever (neg SBCv5.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))) :::
    (forever (pass_no EqvJoin02.TM2341.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))) :::
    (forever (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt228)) :::
    (forever (pass_no EqvJoin02.TM2343.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))) :::
    (forever (pass_no EqvJoin02.TM1585.eqv (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt182)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt225)) :::
    (forever (neg IndSBCv1.nonhalt43)) :::
    (forever (pass_no EqvJoin02.TM2344.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2340.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))) :::
    (forever (pass_no EqvJoin02.TM1586.eqv (pass_no EqvJoin02.TM2341.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76304)) :::
    (forever (pass_no EqvJoin03.TM3856.eqv (neg RWL_mod_v5_First.nonhalt76304))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1495)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4691.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))) :::
    (forever (pass_no EqvJoin03.TM3857.eqv (pass_no EqvJoin04.TM4691.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))))))) :::
    (forever (pass_no EqvJoin03.TM3858.eqv (pass_no EqvJoin04.TM4691.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM619.eqv) (neg CSv1.TM3.nonhalt))) :::
    (one (pos CubicCupHalt_halt1.halt35) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt117)) :::
    (forever (neg SBCv5.TM6.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2350)) eq_refl) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt601)) :::
    (forever (pass_no EqvJoin04.TM5188.eqv (neg CTLv2_Part10_nonhalt585.nonhalt601))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2345.eqv) (pass_no Eqv_v2.TM1186.eqv (neg FractalType1v1_6x2_solved.nonhalt42)))) :::
    (forever (pass_no Eqv_v2.TM1186.eqv (neg FractalType1v1_6x2_solved.nonhalt42))) :::
    (forever (pass_no EqvJoin02.TM2346.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2345.eqv) (pass_no Eqv_v2.TM1186.eqv (neg FractalType1v1_6x2_solved.nonhalt42))))) :::
    (forever (pass_no EqvJoin04.TM4980.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4968.eqv) (neg FractalType1v1_6x2_solved.nonhalt42)))) :::
    (forever (pass_no EqvJoin04.TM4969.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4968.eqv) (neg FractalType1v1_6x2_solved.nonhalt42)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4968.eqv) (neg FractalType1v1_6x2_solved.nonhalt42))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm498)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3464.eqv) (neg RWL_mod_v4.nonhalt70448))) :::
    (one (pass EqvJoin03.TM3865.eqv (at_slot (slot RWLAccHaltv3_Part02.tm498))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3866.eqv) (pass EqvJoin03.TM3865.eqv (at_slot (slot RWLAccHaltv3_Part02.tm498)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3867.eqv) (pass EqvJoin03.TM3865.eqv (at_slot (slot RWLAccHaltv3_Part02.tm498)))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3817.eqv) (neg SBCv1_6x2_solved.nonhalt260))) :::
    (forever (pass_no EqvJoin04.TM4692.eqv (neg SBCv3.TM22.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3819.eqv) (pass_no Eqv_v2.TM855.eqv (neg SBCv2_6x2_solved.nonhalt96)))) :::
    (forever (neg Indv3_Part04.nonhalt965)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76976)) :::
    (forever (pass_no Eqv_v2.TM1325.eqv (neg IndSBCv1.nonhalt4))) :::
    (forever (neg CTLv2_Part02.nonhalt75)) :::
    (forever (neg CTLv2_Part03.nonhalt312)) :::
    (forever (neg RRBAv5.tm465)) :::
    (forever (pass_no EqvJoin02.TM2347.eqv (neg RRBAv5.tm465))) :::
    (forever (neg FractalType0.TM52.nonhalt)) :::
    (forever (neg Indv6.tm469)) :::
    (forever (neg Indv6.tm480)) :::
    (forever (neg Indv6.tm474)) :::
    (forever (neg Indv6.tm475)) :::
    (forever (pass_no EqvJoin03.TM3871.eqv (neg Indv6.tm475))) :::
    (forever (neg Indv6.tm477)) :::
    (forever (pass_no EqvJoin04.TM4693.eqv (neg Indv6.tm474))) :::
    (forever (neg CSv1.TM33.nonhalt)) :::
    (forever (neg CSv1.TM32.nonhalt)) :::
    (forever (neg CTLv2_Part10_nonhalt578.nonhalt580)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76872)) :::
    (forever (pass_no EqvJoin03.TM3872.eqv (neg RWL_mod_v5_Part03.nonhalt76872))) :::
    (forever (neg SOMDCv6.TM5.nonhalt)) :::
    (one (pass Eqv_WordPairs.TM80.eqv (pos Halt_1RB1LB_1RC0RD.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM454.eqv (pass Eqv_WordPairs.TM80.eqv (pos Halt_1RB1LB_1RC0RD.halt))) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt561)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm679)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23791)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm68)) eq_refl) ::: nilC).
Qed.

Lemma part082
    (k3995 : Known (TM_from_str (List.nth 20 block082 ""))) : Covers (List.map TM_from_str block082).
Proof.
  exact (
    (forever (neg FractalType7v3.TM19.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm60)) eq_refl) :::
    (forever (neg FractalType7v2.TM4.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM311.eqv (neg FractalType7v2.TM8.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM312.eqv (neg FractalType7v3.TM19.nonhalt))) :::
    (forever (neg FractalType7v2.TM15.nonhalt)) :::
    (forever (neg FractalType7v2.TM12.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM310.eqv (pass_no Eqv_v3.TM311.eqv (neg FractalType7v2.TM8.nonhalt)))) :::
    (forever (neg NG_v1_Part01.nonhalt10120)) :::
    (forever (neg CTLCertv1.tm260)) :::
    (forever (neg CPS_LRU_v3.nonhalt47917)) :::
    (forever (pass_no EqvJoin02.TM2348.eqv (neg CPS_LRU_v3.nonhalt47917))) :::
    (forever (pass_no EqvJoin03.TM3873.eqv (neg RWL_mod_v5_Part03.nonhalt76872))) :::
    (forever (pass_no EqvJoin03.TM3874.eqv (neg RWL_mod_v5_Part03.nonhalt76872))) :::
    (forever (neg RWL_mod_v4.nonhalt65288)) :::
    (forever (neg FARv3.nonhalt179)) :::
    (forever (neg FractalType1v5.TM8.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt65794)) :::
    (forever (neg NG_v1_Part01.nonhalt9861)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm43)) eq_refl) :::
    k3995 :::
    (forever (neg Loop4Mono_v2.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1096.eqv (neg BECv1_6x2_solved.nonhalt93))) :::
    (forever (neg SOMDCv4.TM3.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4844.eqv) (neg SOMDCv4.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2106.eqv (neg Others_v2.TM23.nonhalt))) :::
    (forever (neg SOMDCv4.TM1.nonhalt)) :::
    (forever (neg CTLv1.nonhalt16319)) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1587.eqv) (pass Eqv_v2.TM1385.eqv (at_slot (slot UBRRBAHaltv1.tm35)))) eq_refl) :::
    (one (pass Eqv_v2.TM1385.eqv (at_slot (slot UBRRBAHaltv1.tm35))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13301)) :::
    (forever (pass_no EqvJoin03.TM3875.eqv (neg NG_v1_Part02.nonhalt13301))) :::
    (one (pass Eqv_v2.TM622.eqv (at_slot (slot RWLAccHaltv3_Part08.tm698))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10221)) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2444.eqv) (pass EqvJoin01.TM1287.eqv (at_slot (slot RWLAccHaltv1.tm1754)))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt67977)) :::
    (forever (pass_no EqvJoin02.TM2349.eqv (neg CPS_LRU_v4.nonhalt67977))) :::
    (one (at_slot (slot RWLAccHaltv6.tm153)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76950)) :::
    (forever (neg CTLv1.nonhalt4645)) :::
    (forever (neg NG_v1_Part02.nonhalt12716)) :::
    (forever (neg NG_v1_Part02.nonhalt12644)) :::
    (forever (neg NG_v1_Part02.nonhalt12819)) :::
    (forever (neg NG_v1_Part02.nonhalt12536)) :::
    (forever (neg NG_v1_Part03.nonhalt13551)) :::
    (forever (neg NG_v1_Part02.nonhalt12797)) :::
    (forever (neg NG_v1_Part02.nonhalt12865)) :::
    (forever (pass_no EqvJoin02.TM2350.eqv (neg NG_v1_Part02.nonhalt12865))) :::
    (forever (pass_no EqvJoin02.TM2351.eqv (neg NG_v1_Part02.nonhalt12865))) :::
    (forever (neg NG_v1_Part02.nonhalt12608)) :::
    (forever (neg NG_v1_Part02.nonhalt12801)) :::
    (forever (neg RRBAv4.tm1201)) :::
    (forever (neg BECv1_6x2_solved.nonhalt44)) :::
    (forever (neg CGASv1.nonhalt35)) :::
    (forever (pass_no EqvJoin02.TM2352.eqv (neg BECv1_6x2_solved.nonhalt44))) :::
    (forever (pass_no EqvJoin02.TM2353.eqv (neg BECv1_6x2_solved.nonhalt44))) :::
    (forever (pass_no Eqv_v2.TM920.eqv (neg CGASv1.nonhalt0))) :::
    (forever (pass_no EqvJoin03.TM3876.eqv (neg CGASv1.nonhalt35))) :::
    (forever (pass_no EqvJoin02.TM2354.eqv (neg BECv1_6x2_solved.nonhalt44))) :::
    (forever (neg NG_v1_Part01.nonhalt11654)) :::
    (forever (pass_no EqvJoin03.TM3877.eqv (neg NG_v1_Part01.nonhalt11654))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2356.eqv) (neg BECv1_6x2_solved.nonhalt26))) :::
    (forever (pass_no EqvJoin02.TM2355.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2356.eqv) (neg BECv1_6x2_solved.nonhalt26)))) :::
    (forever (neg CGASv1.nonhalt4)) :::
    (forever (neg BECv1_6x2_solved.nonhalt26)) :::
    (forever (pass_no EqvJoin02.TM2357.eqv (neg NG_v1_Part02.nonhalt12988))) :::
    (forever (neg NG_v1_Part02.nonhalt12454)) :::
    (forever (neg FARv2.nonhalt34)) :::
    (forever (pass_no EqvJoin02.TM2358.eqv (neg FARv2.nonhalt34))) :::
    (forever (pass_no Eqv_v2.TM481.eqv (neg FIBv7.TM3.nonhalt))) :::
    (forever (neg LongAccv1_Part01_tm1.tm9)) :::
    (forever (neg Loop3v2.TM32.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13526)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76971)) :::
    (forever (pass_no EqvJoin02.TM2359.eqv (neg NG_v1_Part03.nonhalt13526))) :::
    (forever (neg Indv3_Part03.nonhalt690)) :::
    (forever (neg Indv3_Part03.nonhalt882)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1338.eqv) (pass_no EqvJoin01.TM521.eqv (neg CTLv1.nonhalt39724)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76047)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm427)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76623)) :::
    (forever (neg CTLv1.nonhalt23927)) :::
    (forever (pass_no Eqv_v4.TM4.eqv (neg FARv1_Part03_nonhalt139.nonhalt148))) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt148)) :::
    (one (pos Cubic50.TM50.halt) eq_refl) :::
    (forever (neg CTLv1.nonhalt10519)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm48)) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm36)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2360.eqv (neg Indv3_Part01.nonhalt61))) :::
    (forever (pass_no EqvJoin02.TM2361.eqv (neg Indv3_Part01.nonhalt61))) :::
    (forever (pass_no EqvJoin02.TM2362.eqv (neg Indv3_Part01.nonhalt61))) :::
    (forever (neg SOC_3_3_v2.TM48.nonhalt)) :::
    (forever (neg SOC_3_3_v2.TM29.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm311)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2363.eqv (neg SOC_3_3_v2.TM29.nonhalt))) :::
    (forever (neg SOC_3_3_v2.TM49.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm717)) eq_refl) :::
    (forever (neg SOC_3_3_v3.TM27.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm65)) eq_refl) :::
    (one (pass EqvJoin02.TM2364.eqv (at_slot (slot RWLAccHaltv3_Part04.tm717))) eq_refl) :::
    (one (pass EqvJoin02.TM2365.eqv (at_slot (slot RWLAccHaltv3_Part01.tm311))) eq_refl) :::
    (one (pass EqvJoin02.TM2366.eqv (at_slot (slot RWLAccHaltv3_Part04.tm717))) eq_refl) :::
    (forever (neg FractalType0.TM37.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2367.eqv (neg TCv2_Part05.tm39))) :::
    (forever (pass_no EqvJoin02.TM2368.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))) :::
    (forever (pass_no EqvJoin02.TM2369.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))) :::
    (forever (neg CTLv2_Part03.nonhalt315)) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt141)) :::
    (forever (pass_no EqvJoin01.TM1216.eqv (neg CPS_LRU_v4.nonhalt67346))) :::
    (forever (neg NG_v1_Part02.nonhalt13111)) :::
    (forever (pass_no Eqv_v2.TM238.eqv (neg M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.TM1.nonhalt))) :::
    (forever (neg SBCv7.TM30.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM540.eqv (neg NG_v1_Part01.nonhalt12309))) ::: nilC).
Qed.

Lemma part081
    (k4154 : Known (TM_from_str (List.nth 66 block081 "")))
    (k4162 : Known (TM_from_str (List.nth 74 block081 "")))
    (k4164 : Known (TM_from_str (List.nth 76 block081 ""))) : Covers (List.map TM_from_str block081).
Proof.
  exact (
    (forever (pass_no Eqv_v2.TM94.eqv (neg Loop4v1.TM57.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt11552)) :::
    (forever (pass_no Eqv_v2.TM1934.eqv (neg PR_LongTranslatedCycler_Siblings.StartC.nonhalt))) :::
    (forever (neg M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA.nonhalt)) :::
    (one (pos CounterClass3v1.TM5.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM835.eqv (neg FARv3.nonhalt190))) :::
    (forever (neg CPS_LRU_v4.nonhalt68838)) :::
    (forever (neg NG_v1_Part03.nonhalt13654)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76906)) :::
    (one (at_slot (slot RWLAccHaltv5.tm367)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76914)) :::
    (forever (neg CTLv2_Tail.nonhalt630)) :::
    (forever (neg M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.TM2.nonhalt)) :::
    (forever (neg BECv1_6x2_solved.nonhalt112)) :::
    (forever (pass_no EqvJoin03.TM3878.eqv (neg BECv1_6x2_solved.nonhalt112))) :::
    (forever (neg BECv1_6x2_solved.nonhalt7)) :::
    (forever (neg SOC_2_4_v7.TM3.nonhalt)) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt13)) :::
    (forever (pass_no EqvJoin02.TM1588.eqv (neg IndBECv1.Eat1Digit.nonhalt13))) :::
    (forever (pass_no EqvJoin02.TM2370.eqv (neg IndBECv1.Eat1Digit.nonhalt13))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1663)) eq_refl) :::
    (one (pass EqvJoin02.TM2371.eqv (at_slot (slot RWLAccHaltv1.tm1663))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3879.eqv (neg BECv1_6x2_solved.nonhalt0))) :::
    (forever (pass_no EqvJoin03.TM3880.eqv (neg BECv1_6x2_solved.nonhalt0))) :::
    (forever (neg BECv1_6x2_solved.nonhalt85)) :::
    (forever (pass_no Eqv_v2.TM2622.eqv (pass_no EqvJoin02.TM2370.eqv (neg IndBECv1.Eat1Digit.nonhalt13)))) :::
    (forever (neg SBCv8.TM28.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM136.eqv (neg SBCv8.TM28.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM173.eqv (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt)))) :::
    (forever (pass_no Eqv.TM20.eqv (neg SBCv8.TM17.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM987.eqv (neg PR143_145BEC.TM145.nonhalt))) :::
    (forever (neg CTLv1.nonhalt24000)) :::
    (forever (neg NG_v1_Part01.nonhalt11772)) :::
    (one (pass EqvJoin04.TM4694.eqv (at_slot (slot RWLAccHaltv1.tm1495))) eq_refl) :::
    (one (pass EqvJoin02.TM1589.eqv (pass EqvJoin04.TM4694.eqv (at_slot (slot RWLAccHaltv1.tm1495)))) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt49224)) :::
    (forever (pass_no EqvJoin02.TM1590.eqv (neg CPS_LRU_v3.nonhalt49224))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))) :::
    (forever (pass_no EqvJoin02.TM1591.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))) :::
    (forever (pass_no EqvJoin02.TM1593.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm404)) eq_refl) :::
    (one (pass EqvJoin02.TM1594.eqv (at_slot (slot RWLAccHaltv3_Part02.tm404))) eq_refl) :::
    (one (pass EqvJoin02.TM1595.eqv (at_slot (slot RWLAccHaltv3_Part02.tm404))) eq_refl) :::
    (one (pass EqvJoin02.TM1596.eqv (at_slot (slot RWLAccHaltv3_Part02.tm404))) eq_refl) :::
    (forever (neg Indv3_Part05.nonhalt1389)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3882.eqv) (pass_no EqvJoin03.TM3881.eqv (neg Indv3_Part05.nonhalt1389)))) :::
    (forever (pass_no EqvJoin03.TM3881.eqv (neg Indv3_Part05.nonhalt1389))) :::
    (forever (pass_no EqvJoin03.TM3883.eqv (neg Indv3_Part05.nonhalt1389))) :::
    (forever (pass_no EqvJoin02.TM1597.eqv (pass_no EqvJoin03.TM3881.eqv (neg Indv3_Part05.nonhalt1389)))) :::
    (forever (neg CGASv1.nonhalt36)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm346)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM186.eqv (neg CGASv1.nonhalt36))) :::
    (forever (neg CPS_LRU_v4.nonhalt67581)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm515)) eq_refl) :::
    (one (pos BLv2.TM3.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm603)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt74350)) :::
    (forever (neg NG_v1_Part01.nonhalt10705)) :::
    (forever (neg CGASv2.nonhalt3)) :::
    (forever (pass_no EqvJoin02.TM2378.eqv (neg CGASv2.nonhalt3))) :::
    (forever (pass_no EqvJoin02.TM2379.eqv (neg CGASv2.nonhalt3))) :::
    (forever (neg CGASv2.nonhalt0)) :::
    (forever (pass_no EqvJoin02.TM2380.eqv (neg CGASv2.nonhalt3))) :::
    k4154 :::
    (forever (neg CTLv1.nonhalt21827)) :::
    (forever (pass_no EqvJoin04.TM4845.eqv (neg CTLv1.nonhalt21827))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10)))) :::
    (forever (neg FractalType2.nonhalt10)) :::
    (forever (neg CTLv1.nonhalt22613)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm124)) eq_refl) :::
    (one (pass EqvJoin02.TM2381.eqv (at_slot (slot RWLAccHaltv2_First.tm124))) eq_refl) :::
    k4162 :::
    (one (pass Eqv_v2.TM1083.eqv (root k4154)) eq_refl) :::
    k4164 :::
    (forever (neg RRBAv4.tm1637)) :::
    (forever (neg SOC_2_3_v4.TM16.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt44)) :::
    (forever (neg RRBAv4.tm1273)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM638.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))))) :::
    (forever (pass_no EqvJoin04.TM4623.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))))) :::
    (forever (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3884.eqv) (pass_no EqvJoin04.TM4623.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10)))))) ::: nilC).
Qed.

Lemma part080
    (k4173 : Known (TM_from_str (List.nth 0 block080 "")))
    (k4175 : Known (TM_from_str (List.nth 2 block080 "")))
    (k4497 : Known (TM_from_str (List.nth 226 block079 "")))
    (k4229 : Known (TM_from_str (List.nth 56 block080 "")))
    (k10634 : Known (TM_from_str (List.nth 1 block036 "")))
    (k4266 : Known (TM_from_str (List.nth 93 block080 ""))) : Covers (List.map TM_from_str block080).
Proof.
  exact (
    k4173 :::
    (forever (neg Indv3_Part04.nonhalt1187)) :::
    k4175 :::
    (forever (neg Indv6.tm36)) :::
    (forever (neg Indv6.tm387)) :::
    (forever (pass_no EqvJoin01.TM66.eqv (neg Indv6.tm36))) :::
    (one (pass EqvJoin04.TM4846.eqv (at_slot (slot RWLAccHaltv2_First.tm124))) eq_refl) :::
    (one (pass EqvJoin03.TM3886.eqv (pass EqvJoin04.TM4846.eqv (at_slot (slot RWLAccHaltv2_First.tm124)))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt65662)) :::
    (forever (pass_no Eqv_v2.TM464.eqv (pass_no Eqv_v3.TM197.eqv (pass_no Eqv.TM50.eqv (neg LongLoopv1.TM5.nonhalt))))) :::
    (forever (neg RRBAv1_Part01.tm140)) :::
    (forever (pass_no Eqv_v3.TM197.eqv (pass_no Eqv.TM50.eqv (neg LongLoopv1.TM5.nonhalt)))) :::
    (forever (pass_no Eqv.TM50.eqv (neg LongLoopv1.TM5.nonhalt))) :::
    (forever (neg LongLoopv1.TM6.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm76)) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm59)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2382.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8))))) :::
    (forever (pass_no EqvJoin02.TM2383.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8))))) :::
    (one (pos CSv2.TM1.halt) eq_refl) :::
    (one (pass Eqv_v2.TM1750.eqv (pos CSv2.TM1.halt)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2452.eqv (neg FractalType5v1.nonhalt7))) :::
    (forever (neg LongAccv1_Part01_tm1.tm3)) :::
    (forever (neg IndBECv1.Others.nonhalt5)) :::
    (forever (neg FractalBEC.nonhalt8)) :::
    (forever (neg NG_v1_Part01.nonhalt11989)) :::
    (forever (pass_no EqvJoin03.TM3887.eqv (neg FractalType1v5.TM2.nonhalt))) :::
    (forever (neg SOC_2_4_v3.TM100.nonhalt)) :::
    (forever (neg Indv3_Part02.nonhalt366)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt145)) :::
    (forever (neg CTLv1.nonhalt23209)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2384.eqv) (neg SOCv1_6x2_solved.nonhalt145))) :::
    (one (pass Eqv_v3.TM112.eqv (pass Eqv_v3.TM113.eqv (root k4497))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm530)) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt47684)) :::
    (forever (neg FractalType0.TM7.nonhalt)) :::
    (forever (neg FractalType0.TM8.nonhalt)) :::
    (forever (neg CGASv1.nonhalt2)) :::
    (forever (neg InfiniteRect_v1.TM4.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt73887)) :::
    (forever (neg CTLCertv1.tm147)) :::
    (forever (pass_no EqvJoin01.TM67.eqv (neg CTLCertv1.tm147))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76651)) :::
    (forever (pass_no EqvJoin02.TM2385.eqv (neg RWL_mod_v5_First.nonhalt76651))) :::
    (forever (pass_no Eqv_v2.TM2316.eqv (neg CGASv1.nonhalt2))) :::
    (forever (neg SBCv3.TM109.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM73.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt221)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt19)) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm765)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM936.eqv) (pass_no EqvJoin01.TM486.eqv (neg NG_v1_Part01.nonhalt11835)))) :::
    (forever (pass_no EqvJoin01.TM836.eqv (neg NG_v1_Part02.nonhalt13034))) :::
    (forever (neg CTLv2_Part08.nonhalt486)) :::
    (one (pass EqvJoin04.TM5098.eqv (at_slot (slot RWLAccHaltv1.tm2350))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76923)) :::
    (forever (neg CTLv2_Part04.nonhalt387)) :::
    (forever (neg FARv3.nonhalt223)) :::
    k4229 :::
    (forever (neg FractalMisc.TM8.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76094)) :::
    (forever (neg CTLv1.nonhalt20002)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3818.eqv) (neg SBCv1_6x2_solved.nonhalt260))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3853.eqv) (neg SBCv1_6x2_solved.nonhalt386))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3836.eqv) (neg SBCv1_6x2_solved.nonhalt366))) :::
    (forever (pass_no EqvJoin01.TM442.eqv (neg Indv3_Part03.nonhalt835))) :::
    (forever (pass_no EqvJoin01.TM443.eqv (neg Indv4_Part01.nonhalt14))) :::
    (one (pass EqvJoin01.TM68.eqv (pass EqvJoin02.TM2285.eqv (pass EqvJoin02.TM2284.eqv (at_slot (slot RWLAccHaltv3_Part01.tm227))))) eq_refl) :::
    (one (pass EqvJoin01.TM69.eqv (pass EqvJoin02.TM2284.eqv (at_slot (slot RWLAccHaltv3_Part01.tm227)))) eq_refl) :::
    (one (pass EqvJoin01.TM70.eqv (at_slot (slot RWLAccHaltv3_Part01.tm227))) eq_refl) :::
    (forever (neg CTLv1.nonhalt23495)) :::
    (forever (neg NG_v1_Part04.nonhalt13727)) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm9_tm10.tm10)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76916)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1700.eqv) (pass_no EqvJoin02.TM1527.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1525.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2266.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2279.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM5.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2266.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298)))))) :::
    (forever (pass_no Eqv_v2.TM878.eqv (pass_no EqvJoin02.TM1523.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2262.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2280.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM691.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2262.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298)))))) :::
    (forever (neg SBCv8.TM27.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM376.eqv (pass_no EqvJoin02.TM1487.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1525.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2266.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298)))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1882.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1526.eqv) (pass_no Eqv_v2.TM32.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2279.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))) :::
    (forever (pass_no Eqv_v2.TM172.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1525.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2266.eqv) (pass_no EqvJoin02.TM2263.eqv (pass_no EqvJoin04.TM4573.eqv (neg SBCv1_6x2_solved.nonhalt298))))))) :::
    (forever (pass_no Eqv_v2.TM1025.eqv (neg RRBAv1_Part02.tm162))) :::
    (forever (neg RRBAv1_Part02.tm163)) :::
    (forever (neg LongLoopv1.TM5.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM21.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM251.eqv) (neg LongLoopv3_TM1.TM3.nonhalt)))) :::
    (one (pass Eqv_v2.TM230.eqv (root k10634)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM252.eqv (neg SBCv8.TM17.nonhalt))) :::
    (forever (neg LongLoopv3_TM1.TM3.nonhalt)) :::
    (forever (neg LongLoopv3_Short.TM11.nonhalt)) :::
    (forever (neg SBCv8.TM17.nonhalt)) :::
    (one (pass Eqv_v3.TM250.eqv (root k4266)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM251.eqv) (neg LongLoopv3_TM1.TM3.nonhalt))) :::
    k4266 :::
    (forever (neg SBCv1_6x2_solved.nonhalt404)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt102)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76902)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm271)) eq_refl) ::: nilC).
Qed.
