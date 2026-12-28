From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import BB6Increment.
From BusyCoq Require BC BECv10 BECv1_6x2_solved BECv3 BECv5 BGASv2.
From BusyCoq Require BLECv2 BLECv3 BLECv3y BMO9 BTCv3 CGAS_others.
From BusyCoq Require CGASv1 CGASv4 CPS_LRU_v1 CPS_LRU_v2 CPS_LRU_v3 CPS_LRU_v4.
From BusyCoq Require CSv1 CSv2 CTLCertv1 CTLv1 CTLv2_Part01 CTLv2_Part02.
From BusyCoq Require CTLv2_Part03 CTLv2_Part04 CTLv2_Part07_nonhalt399 CTLv2_Part08 CTLv2_Part09 CTLv2_Tail.
From BusyCoq Require CounterClass1.CounterClass1 CounterClass2v2 CounterFinned CubicCapHalt_halt24 CubicCapLoop CubicCupHalt_halt1.
From BusyCoq Require CubicMachines_TM39 CubicMachines_v2 CubicMess_TM3c Edge7 Eqv EqvJoin01.
From BusyCoq Require EqvJoin02 EqvJoin03 EqvJoin04 Eqv_CSv1 Eqv_CarryWaveShort Eqv_Misc.
From BusyCoq Require Eqv_RegularPairs Eqv_WordPairs Eqv_v2 Eqv_v3 Eqv_v4 FARv1_Part01.
From BusyCoq Require FARv1_Part02 FARv1_Part03_nonhalt139 FARv1_Part04_nonhalt154 FARv2 FARv3 FARv4.
From BusyCoq Require FIB FIBv3 FIBv4 FIBv6 FIBv8Next FT7Pair.
From BusyCoq Require Fast23 Fast24 FractalInv FractalInv_v2 FractalMisc FractalType0.
From BusyCoq Require FractalType1v1_6x2_solved FractalType1v2 FractalType1v3 FractalType1v4 FractalType1v5 FractalType2.
From BusyCoq Require FractalType3 FractalType5v1 FractalType5v2 FractalType5v3 FractalType6 HLv1_native.
From BusyCoq Require HLv2_Part01 HLv3 Halt_1RB1LB_1RC0RD IndBECv1 IndBGAS_Only_nonhalt134 IndBGAS_Part01.
From BusyCoq Require IndBGAS_Part02 IndSBCv1 Indv3_Part01 Indv3_Part02 Indv3_Part03 Indv3_Part04.
From BusyCoq Require Indv3_Part05 Indv4_Part01 Indv4_Part02 Indv4_Part03 Indv5_Part01 Indv5_Part02.
From BusyCoq Require Indv6 Indv7 LMv2 LMv3 Long49 LongAccHaltv1_Part01_tm1.
From BusyCoq Require LongAccHaltv1_Part01_tm10 LongAccv1_Part02_tm24 LongAccv1_Part02_tm28_tm28 LongLoopv2 LongLoopv3_Short LongLoopv3_TM1.
From BusyCoq Require LongNv1 Loop12 Loop3v2 Loop4Mono Loop4v1 Loop4v2.
From BusyCoq Require M_1RB0LA_0RC0LE_0RD1RC_1LD1RE_1LA1RF_HHH0RB M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF M_1RB0LD_0RC1RA_1LD1RC_1LE0RF_HHH1LA_1LF0LA M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.
From BusyCoq Require M_1RB0RA_0RC0LE_1LC0LD_1RA1LF_HHH1LD_1LD1LB M_1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LCHHH M_1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_HHH1LA M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC M_1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_HHH0LA M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.
From BusyCoq Require M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC M_1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RAHHH M_1RB1RE_1LC1LE_1LD1LC_1RB0LD_1RF0RB_HHH0RA M_1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RDHHH NG_v1_Part01 NG_v1_Part02.
From BusyCoq Require NG_v1_Part03 PR54Anchor PR_BellLike PR_BouncerChaoticEdge PR_ChaoticAckBell PR_SOBC.
From BusyCoq Require RRBAHaltv1_Part03_tm62 RRBAHaltv1_Short RRBAv10 RRBAv1_Part01 RRBAv1_Part02 RRBAv2.
From BusyCoq Require RRBAv3 RRBAv4 RRBAv5 RRBAv9 RWLAccHaltv1 RWLAccHaltv2_First.
From BusyCoq Require RWLAccHaltv2_Last RWLAccHaltv3_Part01 RWLAccHaltv3_Part02 RWLAccHaltv3_Part03 RWLAccHaltv3_Part04 RWLAccHaltv3_Part05.
From BusyCoq Require RWLAccHaltv4_Part01 RWLAccHaltv5 RWLAccHaltv6 RWLAccHaltv7_Part01_tm3 RWLAccHaltv7_Part01_tm43 RWLAccHaltv7_Part02_tm40_tm41.
From BusyCoq Require RWLAccHaltv8_Part01_tm18_tm20 RWLAccHaltv9_Part01_tm7_tm8 RWLAccHaltv9_Part01_tm9_tm9 RWLAccHaltv9_Part02_tm39 RWL_mod_v1 RWL_mod_v2.
From BusyCoq Require RWL_mod_v3 RWL_mod_v4 RWL_mod_v5_First RWL_mod_v5_Part03 RWL_mod_v5_Part04 Return436.
From BusyCoq Require Rewrite106 SBCv10 SBCv11 SBCv13 SBCv1_6x2_solved SBCv2.
From BusyCoq Require SBCv2_6x2_solved SBCv3 SBCv6 SBCv6a SBCv7 SBCv8.
From BusyCoq Require SBCv9 SOBC157 SOBCv2 SOBCv5 SOBCv8 SOCSS.
From BusyCoq Require SOCSSv2 SOCSSv5 SOC_2_2 SOC_2_3_v1 SOC_2_3_v3 SOC_2_3_v4.
From BusyCoq Require SOC_2_4_v3 SOC_2_4_v4 SOC_2_4_v5 SOC_2_4_v6 SOC_2_5_v1_First SOC_2_5_v1_Last.
From BusyCoq Require SOC_3_3_v1 SOC_3_3_v2 SOC_3_3_v3 SOC_4_4 SOC_Long49b SOCv1_6x2_solved.
From BusyCoq Require SOCv2_6x2_solved SOMDC_Class1 SOMDCv1 SOMDCv3 SOMDCv8 SOMDCv9.
From BusyCoq Require SOTCv2 ShiftOverflowCounter_F1C Sk17 Sk1like_TC_v1 SqrtSk17Like SqrtSk17Like_v3.
From BusyCoq Require TCv1_Part01 TCv1_Part02 TCv2_Part01 TCv2_Part04 TCv2_Part11 TCv2_Part12.
From BusyCoq Require TCv2_Part13 TCv2_Part16 TCv3 TetraBell TranslatedBell TranslatedBellv3.
From BusyCoq Require TranslatedBellv4 UBRRBAHaltv1 UBRRBAHaltv2.

Local Infix ":::" := S2Core.add (at level 60, right associativity).

Lemma part079
    (k4282 : Known (TM_from_str (List.nth 11 block079 "")))
    (k4480 : Known (TM_from_str (List.nth 209 block079 "")))
    (k2513 : Known (TM_from_str (List.nth 92 block088 "")))
    (k4479 : Known (TM_from_str (List.nth 208 block079 "")))
    (k4450 : Known (TM_from_str (List.nth 179 block079 "")))
    (k4509 : Known (TM_from_str (List.nth 238 block079 "")))
    (k3901 : Known (TM_from_str (List.nth 622 block083 "")))
    (k4517 : Known (TM_from_str (List.nth 246 block079 "")))
    (k4497 : Known (TM_from_str (List.nth 226 block079 "")))
    (k4499 : Known (TM_from_str (List.nth 228 block079 "")))
    (k4501 : Known (TM_from_str (List.nth 230 block079 "")))
    (k4519 : Known (TM_from_str (List.nth 248 block079 "")))
    (k4505 : Known (TM_from_str (List.nth 234 block079 "")))
    (k4506 : Known (TM_from_str (List.nth 235 block079 "")))
    (k4510 : Known (TM_from_str (List.nth 239 block079 "")))
    (k4513 : Known (TM_from_str (List.nth 242 block079 "")))
    (k4515 : Known (TM_from_str (List.nth 244 block079 "")))
    (k4516 : Known (TM_from_str (List.nth 245 block079 "")))
    (k4518 : Known (TM_from_str (List.nth 247 block079 "")))
    (k4520 : Known (TM_from_str (List.nth 249 block079 ""))) : Covers (List.map TM_from_str block079).
Proof.
  exact (
    (forever (pass_no EqvJoin01.TM444.eqv (neg TCv1_Part01.tm129))) :::
    (forever (neg CTLv1.nonhalt20379)) :::
    (forever (pass_no EqvJoin02.TM2386.eqv (neg CTLv1.nonhalt20379))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm282)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76937)) :::
    (forever (pass_no EqvJoin01.TM71.eqv (neg TCv1_Part01.tm81))) :::
    (forever (neg BLECv3.TM6.nonhalt)) :::
    (forever (neg BLECv3.TM5.nonhalt)) :::
    (forever (neg FractalMisc.TM17.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM418.eqv (neg FractalMisc.TM17.nonhalt))) :::
    (forever (neg CTLv1.nonhalt24393)) :::
    k4282 :::
    (forever (neg SBCv1_6x2_solved.nonhalt382)) :::
    (forever (pass_no EqvJoin03.TM3889.eqv (neg SBCv1_6x2_solved.nonhalt382))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt88)) :::
    (forever (pass_no EqvJoin02.TM2387.eqv (neg CTLv1.nonhalt22320))) :::
    (forever (pass_no EqvJoin04.TM4695.eqv (neg NG_v1_Part02.nonhalt13285))) :::
    (forever (pass_no EqvJoin04.TM4582.eqv (pass_no EqvJoin04.TM4695.eqv (neg NG_v1_Part02.nonhalt13285)))) :::
    (forever (pass_no EqvJoin02.TM2388.eqv (neg NG_v1_Part02.nonhalt13285))) :::
    (forever (pass_no EqvJoin04.TM4583.eqv (pass_no EqvJoin02.TM2388.eqv (neg NG_v1_Part02.nonhalt13285)))) :::
    (forever (pass_no EqvJoin02.TM1598.eqv (pass_no EqvJoin02.TM2341.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (pass_no Eqv_v2.TM2274.eqv (neg SBCv8.TM12.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1124.eqv (neg SBCv10.TM5.nonhalt))) :::
    (forever (neg SBCv3.TM112.nonhalt)) :::
    (forever (neg SBCv3.TM113.nonhalt)) :::
    (forever (neg Indv3_Part04.nonhalt1303)) :::
    (forever (neg RWL_mod_v4.nonhalt75028)) :::
    (forever (neg RWL_mod_v4.nonhalt75300)) :::
    (forever (neg CTLv1.nonhalt24441)) :::
    (forever (neg CTLv1.nonhalt23397)) :::
    (forever (neg NG_v1_Part01.nonhalt11684)) :::
    (forever (neg IndSBCv1.nonhalt99)) :::
    (forever (pass_no EqvJoin04.TM4696.eqv (neg IndSBCv1.nonhalt99))) :::
    (one (pass Eqv_v2.TM1875.eqv (at_slot (slot RWLAccHaltv9_Part02_tm39.tm39))) eq_refl) :::
    (forever (neg CTLv1.nonhalt24431)) :::
    (forever (pass_no EqvJoin04.TM4697.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (forever (pass_no EqvJoin01.TM72.eqv (pass_no EqvJoin03.TM3857.eqv (pass_no EqvJoin04.TM4691.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))))) :::
    (forever (neg CPS_LRU_v4.nonhalt68827)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76321)) :::
    (forever (neg CTLv1.nonhalt10852)) :::
    (forever (neg IndBECv1.Eat2Digit.nonhalt6)) :::
    (forever (pass_no EqvJoin02.TM2389.eqv (neg IndBECv1.Eat2Digit.nonhalt6))) :::
    (forever (pass_no Eqv_v2.TM1364.eqv (pass_no EqvJoin02.TM2152.eqv (neg SqrtSk17Like.TM23.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv9_Part01_tm7_tm8.tm8)) eq_refl) :::
    (one (pass EqvJoin02.TM2390.eqv (at_slot (slot RWLAccHaltv9_Part01_tm7_tm8.tm8))) eq_refl) :::
    (forever (neg RRBAv1_Part01.tm81)) :::
    (forever (neg RWL_mod_v4.nonhalt75368)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt351)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt372)) :::
    (forever (pass_no EqvJoin01.TM73.eqv (neg CPS_LRU_v4.nonhalt68827))) :::
    (one (at_slot (slot RWLAccHaltv1.tm672)) eq_refl) :::
    (one (pass EqvJoin02.TM2391.eqv (at_slot (slot RWLAccHaltv1.tm672))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10478)) :::
    (forever (neg CTLv1.nonhalt21094)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76052)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm5)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM74.eqv (neg RWL_mod_v5_First.nonhalt76052))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76135)) :::
    (one (pass Eqv_v2.TM2276.eqv (pass Eqv_v3.TM166.eqv (pass Eqv.TM47.eqv (root k4480)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm195)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68024)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_Misc.TM37.eqv) (neg LongNv1.TM1.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2289.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2290.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm157)) eq_refl) :::
    (one (pass EqvJoin03.TM3890.eqv (at_slot (slot RWLAccHaltv3_Part01.tm157))) eq_refl) :::
    (forever (neg RRBAv2.tm1)) :::
    (forever (pass_no Eqv_v2.TM260.eqv (neg FractalMisc.TM3.nonhalt))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2207.eqv) (pass EqvJoin02.TM2312.eqv (at_slot (slot UBRRBAHaltv2.tm99)))) eq_refl) :::
    (one (pass EqvJoin01.TM75.eqv (at_slot (slot RWLAccHaltv3_Part01.tm101))) eq_refl) :::
    (one (pass EqvJoin01.TM76.eqv (pass EqvJoin03.TM3844.eqv (at_slot (slot RWLAccHaltv3_Part01.tm101)))) eq_refl) :::
    (one (pass Eqv_v2.TM2070.eqv (root k2513)) eq_refl) :::
    (one (pass Eqv_v3.TM349.eqv (pass Eqv_v2.Step3ToStep1.TM2.eqv (pass Eqv_Misc.TM3.eqv (root k4479)))) eq_refl) :::
    (one (pass Eqv_v2.Step3ToStep1.TM2.eqv (pass Eqv_Misc.TM3.eqv (root k4479))) eq_refl) :::
    (one (pass Eqv_v3.TM278.eqv (pass Eqv_Misc.TM3.eqv (root k4479))) eq_refl) :::
    (one (pass Eqv_Misc.TM3.eqv (root k4479)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76951)) :::
    (one (pass Eqv_v3.TM166.eqv (pass Eqv.TM47.eqv (root k4480))) eq_refl) :::
    (one (pass Eqv_v3.TM279.eqv (pass Eqv_v4.TM19.eqv (root k4479))) eq_refl) :::
    (one (pass Eqv_v4.TM19.eqv (root k4479)) eq_refl) :::
    (one (pass Eqv_v3.TM164.eqv (pass Eqv_v3.TM165.eqv (pass Eqv_v3.TM166.eqv (pass Eqv.TM47.eqv (root k4480))))) eq_refl) :::
    (one (pass Eqv_v3.TM167.eqv (root k4480)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm339)) eq_refl) :::
    (one (pass EqvJoin04.TM4848.eqv (at_slot (slot RWLAccHaltv1.tm339))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm18)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm247)) eq_refl) :::
    (one (pass EqvJoin02.TM2392.eqv (at_slot (slot RWLAccHaltv3_Part01.tm247))) eq_refl) :::
    (one (pass EqvJoin02.TM2393.eqv (at_slot (slot RWLAccHaltv3_Part01.tm247))) eq_refl) :::
    (one (pass EqvJoin02.TM2394.eqv (at_slot (slot RWLAccHaltv3_Part01.tm247))) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt95)) :::
    (forever (neg TCv1_Part01.tm192)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm31)) eq_refl) :::
    (forever (neg FIBv4.nonhalt)) :::
    (one (pos CSv2.TM2.halt) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt60)) :::
    (forever (neg CTLv1.nonhalt10843)) :::
    (forever (pass_no EqvJoin02.TM2395.eqv (neg CTLv1.nonhalt10843))) :::
    (forever (pass_no EqvJoin03.TM3891.eqv (neg TCv1_Part01.tm192))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1505)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11812)) :::
    (one (pass EqvJoin02.TM2396.eqv (at_slot (slot RWLAccHaltv1.tm1505))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3892.eqv (neg NG_v1_Part01.nonhalt11812))) :::
    (forever (neg RRBAv4.tm1885)) :::
    (forever (neg CPS_LRU_v2.nonhalt25156)) :::
    (forever (neg Indv3_Part02.nonhalt463)) :::
    (forever (pass_no EqvJoin02.TM2397.eqv (neg Indv3_Part02.nonhalt463))) :::
    (forever (neg RWL_mod_v4.nonhalt73208)) :::
    (forever (pass_no EqvJoin02.TM2398.eqv (neg RWL_mod_v4.nonhalt73208))) :::
    (forever (neg LMv2.TM3.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt12031)) :::
    (forever (neg TCv2_Part11.tm60)) :::
    (forever (pass_no EqvJoin02.TM2399.eqv (neg TCv2_Part11.tm60))) :::
    (forever (neg TCv2_Part04.tm30)) :::
    (forever (pass_no EqvJoin02.TM2400.eqv (neg TCv2_Part04.tm30))) :::
    (forever (neg CTLv1.nonhalt16665)) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3893.eqv) (at_slot (slot UBRRBAHaltv2.tm76))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm76)) eq_refl) :::
    (forever (neg SOCSSv2.TM18.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77116)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77113)) :::
    (forever (neg CounterFinned.TM3.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv5.tm410)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3846.eqv) (neg SBCv1_6x2_solved.nonhalt143))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm77)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68709)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no Eqv_v2.TM469.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1599.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130)))))) :::
    (forever (pass_no EqvJoin02.TM1600.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3671.eqv) (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2057.eqv) (pass_no EqvJoin02.TM1539.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2319.eqv) (neg SBCv1_6x2_solved.nonhalt173))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1214.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2319.eqv) (neg SBCv1_6x2_solved.nonhalt173)))) :::
    (forever (pass_no Eqv_v2.TM1507.eqv (neg SBCv1_6x2_solved.nonhalt113))) :::
    (forever (neg FARv1_Part01.nonhalt108)) :::
    (forever (neg NG_v1_Part03.nonhalt13436)) :::
    (forever (neg FARv2.nonhalt22)) :::
    (forever (neg BECv1_6x2_solved.nonhalt55)) :::
    (forever (pass_no EqvJoin01.TM1122.eqv (neg Indv3_Part04.nonhalt997))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3868.eqv) (pass EqvJoin03.TM3865.eqv (at_slot (slot RWLAccHaltv3_Part02.tm498)))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm71)) eq_refl) :::
    (one (pass EqvJoin02.TM1601.eqv (at_slot (slot RWLAccHaltv3_Part01.tm282))) eq_refl) :::
    (forever (neg CTLv1.nonhalt21822)) :::
    (forever (pass_no EqvJoin01.TM1343.eqv (neg Indv3_Part02.nonhalt380))) :::
    (forever (pass_no EqvJoin02.TM2401.eqv (pass_no EqvJoin01.TM1343.eqv (neg Indv3_Part02.nonhalt380)))) :::
    (forever (neg Indv7.tm128)) :::
    (forever (neg Indv7.tm32)) :::
    (forever (neg Indv5_Part01.nonhalt17)) :::
    (forever (pass_no EqvJoin04.TM5122.eqv (neg Indv7.tm128))) :::
    (forever (pass_no Eqv_v2.TM1868.eqv (neg SBCv6a.TM3.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt12106)) :::
    (forever (neg CTLv1.nonhalt20136)) :::
    (forever (pass_no EqvJoin04.TM5175.eqv (neg CTLv1.nonhalt22512))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm130)) eq_refl) :::
    (forever (neg SBCv2_6x2_solved.nonhalt173)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt79)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3955.eqv) (neg SBCv2_6x2_solved.nonhalt160))) :::
    (forever (pass_no Eqv_v2.TM576.eqv (neg CounterFinned.TM10.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1346.eqv (neg TCv1_Part01.tm50))) :::
    (forever (neg CTLv2_Part01.nonhalt11)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))) :::
    (forever (pass_no EqvJoin02.TM2402.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))) :::
    (forever (pass_no EqvJoin01.TM77.eqv (neg RWL_mod_v5_First.nonhalt76504))) :::
    (one (pass Eqv_v2.TM311.eqv (root (one (pos Fast23.TM23.halt) eq_refl))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))) :::
    (forever (pass_no EqvJoin01.TM79.eqv (pass_no EqvJoin02.TM2329.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))) :::
    (forever (neg FARv1_Part01.nonhalt43)) :::
    (forever (pass_no EqvJoin02.TM2403.eqv (neg Indv7.tm128))) :::
    (forever (pass_no EqvJoin04.TM5123.eqv (neg Indv7.tm128))) :::
    (forever (pass_no EqvJoin02.TM2404.eqv (pass_no EqvJoin04.TM5123.eqv (neg Indv7.tm128)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt188)) :::
    (forever (neg CubicMachines_v2.TM6.nonhalt)) :::
    (forever (neg FARv1_Part04_nonhalt154.nonhalt156)) :::
    (forever (neg FARv1_Part04_nonhalt154.nonhalt160)) :::
    (forever (neg Indv7.tm137)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm444)) eq_refl) :::
    (forever (neg Indv7.tm70)) :::
    (forever (pass_no EqvJoin02.TM2405.eqv (neg Indv7.tm70))) :::
    (forever (pass_no Eqv_v3.TM13.eqv (neg FARv1_Part04_nonhalt154.nonhalt160))) :::
    (forever (neg Indv3_Part01.nonhalt181)) :::
    (forever (pass_no EqvJoin01.TM80.eqv (pass_no EqvJoin02.TM2401.eqv (pass_no EqvJoin01.TM1343.eqv (neg Indv3_Part02.nonhalt380))))) :::
    (forever (pass_no EqvJoin02.TM2406.eqv (pass_no EqvJoin01.TM1343.eqv (neg Indv3_Part02.nonhalt380)))) :::
    k4450 :::
    (forever (neg BC.TM9.nonhalt)) :::
    (forever (neg IndBGAS_Part01.nonhalt125)) :::
    (forever (neg FARv1_Part01.nonhalt78)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75849)) :::
    (forever (pass_no EqvJoin02.TM2407.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))) :::
    (forever (pass_no EqvJoin02.TM1602.eqv (pass_no EqvJoin02.TM2407.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))) :::
    (forever (pass_no EqvJoin02.TM2408.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))) :::
    (one (pass EqvJoin02.TM2409.eqv (at_slot (slot RWLAccHaltv3_Part01.tm138))) eq_refl) :::
    (forever (neg CTLv1.nonhalt11794)) :::
    (forever (neg NG_v1_Part01.nonhalt9587)) :::
    (one (pass Eqv_v3.TM165.eqv (pass Eqv_v3.TM166.eqv (pass Eqv.TM47.eqv (root k4480)))) eq_refl) :::
    (one (pass Eqv_v2.TM1863.eqv (pos Rewrite106.TM106.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM108.eqv (pass Eqv_v3.TM109.eqv (root k4509))) eq_refl) :::
    (one (pass Eqv_v2.TM1337.eqv (pass Eqv_v3.TM109.eqv (root k4509))) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt169)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1953.eqv) (neg SBCv1_6x2_solved.nonhalt26))) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm7)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1679.eqv (neg LongLoopv2.TM10.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1603.eqv (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))) :::
    (forever (pass_no EqvJoin02.TM1604.eqv (pass_no EqvJoin02.TM2341.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt229)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt53)) :::
    (one (pass Eqv_v2.TM825.eqv (root k3901)) eq_refl) :::
    (one (pass Eqv_v3.TM280.eqv (pass Eqv_v4.TM18.eqv (pass Eqv_Misc.TM3.eqv (root k4479)))) eq_refl) :::
    (one (pass Eqv_v4.TM18.eqv (pass Eqv_Misc.TM3.eqv (root k4479))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm9)) eq_refl) :::
    (one (pass Eqv_v2.TM81.eqv (pass Eqv_v3.TM165.eqv (pass Eqv_v3.TM166.eqv (pass Eqv.TM47.eqv (root k4480))))) eq_refl) :::
    (one (pass Eqv_v3.TM281.eqv (root k4479)) eq_refl) :::
    k4479 :::
    k4480 :::
    (one (pass Eqv.TM47.eqv (root k4480)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13592)) :::
    (forever (neg FARv1_Part01.nonhalt60)) :::
    (forever (neg FractalType5v3.nonhalt9)) :::
    (forever (pass_no EqvJoin02.TM2410.eqv (neg FractalType5v3.nonhalt9))) :::
    (forever (pass_no EqvJoin02.TM2411.eqv (neg FractalType5v3.nonhalt9))) :::
    (forever (pass_no EqvJoin02.TM2412.eqv (neg FractalType5v3.nonhalt9))) :::
    (forever (neg NG_v1_Part01.nonhalt7052)) :::
    (forever (neg NG_v1_Part02.nonhalt12848)) :::
    (forever (neg NG_v1_Part02.nonhalt12762)) :::
    (forever (neg TCv1_Part01.tm154)) :::
    (forever (pass_no EqvJoin04.TM4699.eqv (neg TCv1_Part01.tm154))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm151)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2413.eqv (pass_no EqvJoin04.TM4699.eqv (neg TCv1_Part01.tm154)))) :::
    (one (pass Eqv_v3.TM110.eqv (root k4517)) eq_refl) :::
    (forever (neg TCv1_Part01.tm327)) :::
    k4497 :::
    (one (pass Eqv_v3.TM113.eqv (root k4497)) eq_refl) :::
    k4499 :::
    (forever (neg Indv6.tm381)) :::
    k4501 :::
    (forever (neg TCv1_Part01.tm228)) :::
    (one (pass Eqv.TM3.eqv (root k4519)) eq_refl) :::
    (one (pass Eqv_v3.TM109.eqv (root k4509)) eq_refl) :::
    k4505 :::
    k4506 :::
    (one (pass Eqv_v3.TM107.eqv (pass Eqv_v3.TM108.eqv (pass Eqv_v3.TM109.eqv (root k4509)))) eq_refl) :::
    (forever (neg Sk1like_TC_v1.TM1.nonhalt)) :::
    k4509 :::
    k4510 :::
    (one (pass Eqv_v3.TM114.eqv (root k4519)) eq_refl) :::
    (forever (neg TCv3.TM1.nonhalt)) :::
    k4513 :::
    (one (pass Eqv_v3.TM111.eqv (pass Eqv_v3.TM112.eqv (pass Eqv_v3.TM113.eqv (root k4497)))) eq_refl) :::
    k4515 :::
    k4516 :::
    k4517 :::
    k4518 :::
    k4519 :::
    k4520 :::
    (forever (pass_no EqvJoin01.TM81.eqv (pass_no EqvJoin03.TM3788.eqv (neg RWL_mod_v5_First.nonhalt76367)))) :::
    (forever (pass_no EqvJoin01.TM82.eqv (neg RWL_mod_v5_First.nonhalt76367))) :::
    (forever (neg CTLv1.nonhalt22778)) :::
    (forever (neg CTLv1.nonhalt971)) :::
    (forever (neg CTLv1.nonhalt22836)) :::
    (forever (neg CPS_LRU_v2.nonhalt24445)) :::
    (forever (neg CTLv2_Part03.nonhalt373)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm8)) eq_refl) :::
    (one (pass EqvJoin03.TM3894.eqv (at_slot (slot UBRRBAHaltv1.tm8))) eq_refl) :::
    (one (pos SOBCv8.TM17.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt8339)) :::
    (forever (neg BTCv3.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2414.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2018.eqv) (pass_no Eqv_v2.TM1217.eqv (neg FractalType5v1.nonhalt8))))) :::
    (forever (pass_no Eqv_v2.TM1046.eqv (neg SBCv2.nonhalt10))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2195.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2335.eqv) (pass_no Eqv_v2.TM347.eqv (neg SBCv2_6x2_solved.nonhalt87))))) :::
    (forever (neg FARv1_Part01.nonhalt41)) :::
    (forever (pass_no EqvJoin04.TM4919.eqv (neg FARv1_Part01.nonhalt41))) :::
    (forever (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))))) :::
    (forever (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (forever (pass_no EqvJoin02.TM2423.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) ::: nilC).
Qed.

Lemma part078
    (k4579 : Known (TM_from_str (List.nth 38 block078 "")))
    (k13219 : Known (TM_from_str (List.nth 234 block021 "")))
    (k4672 : Known (TM_from_str (List.nth 131 block078 "")))
    (k4712 : Known (TM_from_str (List.nth 171 block078 "")))
    (k4760 : Known (TM_from_str (List.nth 219 block078 "")))
    (k4762 : Known (TM_from_str (List.nth 221 block078 "")))
    (k4763 : Known (TM_from_str (List.nth 222 block078 "")))
    (k4785 : Known (TM_from_str (List.nth 244 block078 "")))
    (k4808 : Known (TM_from_str (List.nth 267 block078 "")))
    (k4919 : Known (TM_from_str (List.nth 41 block077 ""))) : Covers (List.map TM_from_str block078).
Proof.
  exact (
    (one (pass EqvJoin01.TM1358.eqv (at_slot (slot RWLAccHaltv5.tm337))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13103)) :::
    (forever (neg NG_v1_Part01.nonhalt9258)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75938)) :::
    (forever (neg CPS_LRU_v4.nonhalt63625)) :::
    (forever (pass_no EqvJoin01.TM83.eqv (pass_no EqvJoin03.TM3871.eqv (neg Indv6.tm475)))) :::
    (forever (neg NG_v1_Part02.nonhalt13118)) :::
    (forever (neg TCv1_Part01.tm160)) :::
    (forever (pass_no EqvJoin03.TM3899.eqv (neg Indv3_Part05.nonhalt1389))) :::
    (forever (neg Indv3_Part04.nonhalt1182)) :::
    (forever (neg SOC_2_5_v1_Last.TM51.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2415.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))))) :::
    (forever (neg SOC_2_4_v3.TM127.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM160.nonhalt)) :::
    (forever (neg SOC_2_4_v6.TM254.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2682.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2424.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))) :::
    (forever (pass_no EqvJoin04.TM4703.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (forever (neg SOC_2_2.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1605.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm363)) eq_refl) :::
    (forever (neg SOC_2_4_v6.TM234.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM343.eqv (neg SOC_2_3_v4.TM19.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2664.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2655.eqv) (pass_no EqvJoin02.TM1605.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no Eqv_v3.TM140.eqv (pass_no Eqv_v3.TM141.eqv (neg ShiftOverflowCounter_F1C.TM1.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM1606.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))) :::
    (forever (pass_no Eqv_v3.TM553.eqv (pass_no Eqv_v3.TM561.eqv (neg Sk17.Skelet17.nonhalt)))) :::
    (forever (neg SOMDCv1.TM7.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12921)) :::
    (forever (neg CounterClass2v2.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt72925)) :::
    (forever (neg RWL_mod_v4.nonhalt71486)) :::
    (forever (neg CTLv1.nonhalt21157)) :::
    (forever (neg TCv1_Part01.tm248)) :::
    (forever (pass_no EqvJoin02.TM2426.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (forever (neg Indv7.tm144)) :::
    k4579 :::
    (forever (pass_no EqvJoin02.TM2427.eqv (neg Indv7.tm144))) :::
    (forever (neg TCv1_Part01.tm302)) :::
    (forever (neg TCv1_Part01.tm22)) :::
    (forever (neg TCv1_Part01.tm269)) :::
    (forever (neg TCv1_Part01.tm84)) :::
    (forever (neg TCv1_Part01.tm209)) :::
    (forever (pass_no EqvJoin02.TM2428.eqv (neg TCv1_Part01.tm302))) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm188)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23575)) :::
    (forever (neg CTLv1.nonhalt21315)) :::
    (forever (neg SOMDCv1.TM4.nonhalt)) :::
    (forever (neg LMv2.TM2.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76113)) :::
    (forever (neg CTLv1.nonhalt24583)) :::
    (forever (pass_no EqvJoin02.TM2429.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))) :::
    (forever (neg TCv1_Part01.tm231)) :::
    (forever (pass_no EqvJoin02.TM2430.eqv (neg Indv3_Part01.nonhalt61))) :::
    (forever (neg NG_v1_Part02.nonhalt13028)) :::
    (forever (neg NG_v1_Part01.nonhalt12017)) :::
    (forever (neg RWL_mod_v4.nonhalt67915)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm154)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12401)) :::
    (forever (neg BECv1_6x2_solved.nonhalt96)) :::
    (forever (pass_no EqvJoin02.TM2431.eqv (neg BECv1_6x2_solved.nonhalt96))) :::
    (forever (neg BECv1_6x2_solved.nonhalt105)) :::
    (one (at_slot (slot RWLAccHaltv1.tm362)) eq_refl) :::
    (forever (neg CTLv1.nonhalt20148)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76317)) :::
    (one (at_slot (slot RWLAccHaltv5.tm382)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11406)) :::
    (forever (neg CTLv1.nonhalt18207)) :::
    (forever (pass_no EqvJoin02.TM2432.eqv (neg SOC_2_4_v6.TM234.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223)))) :::
    (forever (pass_no EqvJoin04.TM4704.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (forever (pass_no EqvJoin02.TM2433.eqv (neg SOC_2_2.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (one (pass EqvJoin02.TM2434.eqv (at_slot (slot RWLAccHaltv3_Part02.tm363))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5088.eqv (neg CGASv1.nonhalt36))) :::
    (forever (neg SOC_2_4_v6.TM236.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2656.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2641.eqv) (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no Eqv_v2.TM2685.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2641.eqv) (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (one (pass EqvJoin04.TM5003.eqv (at_slot (slot RWLAccHaltv1.tm362))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2745)) eq_refl) :::
    (one (pass Eqv_v2.TM816.eqv (root k13219)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4700.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM2640.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm69)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2689.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm12)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2668.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2654.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4701.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))))) :::
    (forever (neg SOC_2_4_v6.Skelet33.nonhalt)) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3869.eqv) (pass EqvJoin03.TM3865.eqv (at_slot (slot RWLAccHaltv3_Part02.tm498)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3870.eqv) (pass EqvJoin03.TM3865.eqv (at_slot (slot RWLAccHaltv3_Part02.tm498)))) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt2)) :::
    (forever (neg SOC_3_3_v3.TM108.nonhalt)) :::
    (forever (neg Indv6.tm242)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm5)) eq_refl) :::
    (forever (neg CTLv1.nonhalt16567)) :::
    (forever (pass_no EqvJoin02.TM2435.eqv (neg CTLv1.nonhalt16567))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm457)) eq_refl) :::
    (forever (neg FractalInv.TM3.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt9642)) :::
    (forever (pass_no EqvJoin02.TM2436.eqv (neg NG_v1_Part01.nonhalt9642))) :::
    (forever (neg CTLv1.nonhalt12090)) :::
    (one (at_slot (slot RWLAccHaltv9_Part02_tm39.tm39)) eq_refl) :::
    (forever (neg FractalType0.TM6.nonhalt)) :::
    (forever (pass_no Eqv.TM59.eqv (neg FARv1_Part03_nonhalt139.nonhalt141))) :::
    (forever (neg RRBAv1_Part01.tm92)) :::
    (forever (pass_no Eqv_v2.TM2420.eqv (pass_no EqvJoin02.TM2352.eqv (neg BECv1_6x2_solved.nonhalt44)))) :::
    (forever (neg CGASv1.nonhalt0)) :::
    (forever (pass_no Eqv_v2.TM2116.eqv (pass_no EqvJoin02.TM2353.eqv (neg BECv1_6x2_solved.nonhalt44)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1699.eqv) (pass_no EqvJoin03.TM3876.eqv (neg CGASv1.nonhalt35)))) :::
    (forever (pass_no Eqv_v2.TM483.eqv (neg CGASv1.nonhalt4))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2146.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2356.eqv) (neg BECv1_6x2_solved.nonhalt26)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1581.eqv) (pass_no EqvJoin02.TM2355.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2356.eqv) (neg BECv1_6x2_solved.nonhalt26))))) :::
    (forever (pass_no EqvJoin01.TM84.eqv (pass_no EqvJoin02.TM2357.eqv (neg NG_v1_Part02.nonhalt12988)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76959)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm544)) eq_refl) :::
    (one (pass EqvJoin02.TM2437.eqv (at_slot (slot RWLAccHaltv3_Part02.tm544))) eq_refl) :::
    (forever (neg RRBAv1_Part02.tm148)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76666)) :::
    (forever (pass_no EqvJoin03.TM3900.eqv (neg RWL_mod_v5_First.nonhalt76666))) :::
    (forever (pass_no EqvJoin03.TM3901.eqv (neg RWL_mod_v5_First.nonhalt76666))) :::
    (forever (pass_no EqvJoin03.TM3902.eqv (neg RWL_mod_v5_First.nonhalt76666))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm60)) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt79)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt129)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt113)) :::
    k4672 :::
    (one (pos CubicCapHalt_halt24.halt41) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2830)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM934.eqv (neg CTLv2_Tail.nonhalt619))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2438.eqv) (pass_no EqvJoin04.TM4584.eqv (neg NG_v1_Part02.nonhalt12879)))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm39)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm62)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM901.eqv (neg HLv2_Part01.nonhalt55))) :::
    (forever (neg NG_v1_Part02.nonhalt12879)) :::
    (forever (pass_no EqvJoin04.TM4584.eqv (neg NG_v1_Part02.nonhalt12879))) :::
    (forever (neg CTLv2_Tail.nonhalt619)) :::
    (forever (neg CTLv2_Tail.nonhalt612)) :::
    (forever (neg TCv2_Part13.tm62)) :::
    (forever (pass_no EqvJoin02.TM2439.eqv (neg TCv2_Part13.tm62))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt195)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt46)) :::
    (forever (neg NG_v1_Part02.nonhalt12560)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm657)) eq_refl) :::
    (forever (neg CTLv2_Tail.nonhalt660)) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm240)) eq_refl) :::
    (forever (neg RWL_mod_v2.nonhalt33713)) :::
    (one (pos Edge7.TM7.halt) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12944)) :::
    (forever (pass_no Eqv_v4.TM13.eqv (neg SOMDCv3.TM1.nonhalt))) :::
    (forever (neg CPS_LRU_v4.nonhalt65238)) :::
    (forever (pass_no EqvJoin04.TM5004.eqv (neg CPS_LRU_v4.nonhalt65238))) :::
    (forever (pass_no EqvJoin03.TM3903.eqv (pass_no EqvJoin04.TM5004.eqv (neg CPS_LRU_v4.nonhalt65238)))) :::
    (one (pass EqvJoin02.TM2440.eqv (at_slot (slot RWLAccHaltv3_Part02.tm657))) eq_refl) :::
    (one (pass EqvJoin02.TM2441.eqv (at_slot (slot RWLAccHaltv3_Part02.tm657))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1261.eqv (neg SBCv1_6x2_solved.nonhalt241))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2442.eqv) (neg SBCv1_6x2_solved.nonhalt343))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt343)) :::
    (forever (neg TCv1_Part01.tm58)) :::
    (forever (neg Indv3_Part05.nonhalt1567)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm35)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1125.eqv) (pass (@iff_sym _ _ EqvJoin02.TM1587.eqv) (pass Eqv_v2.TM1385.eqv (at_slot (slot UBRRBAHaltv1.tm35))))) eq_refl) :::
    (forever (neg CTLv2_Tail.nonhalt641)) :::
    (forever (neg CPS_LRU_v4.nonhalt68558)) :::
    (forever (pass_no EqvJoin02.TM1609.eqv (neg NG_v1_Part01.nonhalt12017))) :::
    (forever (neg CTLv1.nonhalt39025)) :::
    k4712 :::
    (forever (neg NG_v1_Part03.nonhalt13597)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75976)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1207.eqv) (neg CTLv1.nonhalt24550))) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm220)) eq_refl) :::
    (one (pass EqvJoin04.TM4705.eqv (at_slot (slot RWLAccHaltv2_Last.tm220))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1939)) eq_refl) :::
    (forever (neg Indv4_Part02.nonhalt34)) :::
    (forever (pass_no Eqv_v2.TM2034.eqv (neg SBCv1_6x2_solved.nonhalt343))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1865.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2442.eqv) (neg SBCv1_6x2_solved.nonhalt343)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt241)) :::
    (forever (neg NG_v1_Part01.nonhalt11238)) :::
    (forever (pass_no EqvJoin02.TM2443.eqv (neg TCv1_Part01.tm58))) :::
    (forever (pass_no EqvJoin01.TM85.eqv (neg TCv1_Part01.tm58))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76936)) :::
    (forever (neg FARv1_Part01.nonhalt62)) :::
    (forever (neg FractalType5v3.nonhalt5)) :::
    (forever (pass_no EqvJoin03.TM3904.eqv (neg FractalType5v3.nonhalt5))) :::
    (forever (pass_no EqvJoin03.TM3905.eqv (neg FractalType5v3.nonhalt5))) :::
    (forever (pass_no EqvJoin03.TM3906.eqv (neg FractalType5v3.nonhalt5))) :::
    (forever (neg NG_v1_Part01.nonhalt9256)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm21)) eq_refl) :::
    (forever (neg RRBAv4.tm851)) :::
    (forever (neg FARv1_Part01.nonhalt48)) :::
    (one (pass EqvJoin02.TM1610.eqv (pass EqvJoin02.TM2381.eqv (at_slot (slot RWLAccHaltv2_First.tm124)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm128)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm129)) eq_refl) :::
    (one (pass EqvJoin04.TM4851.eqv (at_slot (slot RWLAccHaltv1.tm2350))) eq_refl) :::
    (forever (neg SOC_3_3_v1.tm52)) :::
    (forever (neg SOC_3_3_v1.tm54)) :::
    (forever (neg SOBC157.TM59.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5174.eqv (neg Indv5_Part01.nonhalt17))) :::
    (forever (pass_no Eqv_v2.TM936.eqv (pass_no Eqv_v3.TM11.eqv (neg FARv1_Part04_nonhalt154.nonhalt161)))) :::
    (forever (neg CPS_LRU_v4.nonhalt67193)) :::
    (forever (pass_no EqvJoin03.TM3907.eqv (neg CPS_LRU_v4.nonhalt67193))) :::
    (one (pass EqvJoin01.TM86.eqv (pass (@iff_sym _ _ EqvJoin02.TM2444.eqv) (pass EqvJoin01.TM1287.eqv (at_slot (slot RWLAccHaltv1.tm1754))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM87.eqv (neg CPS_LRU_v4.nonhalt67977))) :::
    (forever (pass_no EqvJoin03.TM3908.eqv (neg CPS_LRU_v4.nonhalt67193))) :::
    (forever (neg TCv1_Part01.tm212)) :::
    (one (pass EqvJoin01.TM1287.eqv (at_slot (slot RWLAccHaltv1.tm1754))) eq_refl) :::
    (forever (neg Indv3_Part04.nonhalt956)) :::
    (forever (neg NG_v1_Part01.nonhalt12086)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm588)) eq_refl) :::
    (forever (neg CPS_LRU_v2.nonhalt29180)) :::
    (forever (neg FARv1_Part04_nonhalt154.nonhalt158)) :::
    (forever (pass_no Eqv_v3.TM11.eqv (neg FARv1_Part04_nonhalt154.nonhalt161))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm334)) eq_refl) :::
    (forever (neg FARv1_Part04_nonhalt154.nonhalt161)) :::
    k4760 :::
    (forever (pass_no EqvJoin02.TM2445.eqv (neg CTLv2_Part08.nonhalt486))) :::
    k4762 :::
    k4763 :::
    (forever (pass_no EqvJoin01.TM445.eqv (neg NG_v1_Part02.nonhalt12967))) :::
    (forever (neg NG_v1_Part01.nonhalt10229)) :::
    (forever (pass_no EqvJoin02.TM2446.eqv (pass_no EqvJoin01.TM445.eqv (neg NG_v1_Part02.nonhalt12967)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76526)) :::
    (forever (pass_no EqvJoin01.TM541.eqv (neg Indv3_Part03.nonhalt741))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76812)) :::
    (forever (neg TCv1_Part01.tm214)) :::
    (forever (neg NG_v1_Part02.nonhalt13100)) :::
    (forever (pass_no EqvJoin01.TM542.eqv (pass_no EqvJoin02.TM2156.eqv (neg Indv3_Part03.nonhalt745)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1923.eqv) (neg Indv3_Part03.nonhalt745))) :::
    (forever (neg FIB.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5114.eqv (neg FIB.TM1.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm118)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4512.eqv) (neg RWL_mod_v5_First.nonhalt76302))) :::
    (forever (pass_no EqvJoin02.TM2447.eqv (pass_no EqvJoin01.TM445.eqv (neg NG_v1_Part02.nonhalt12967)))) :::
    (forever (pass_no EqvJoin01.TM88.eqv (pass_no EqvJoin02.TM2446.eqv (pass_no EqvJoin01.TM445.eqv (neg NG_v1_Part02.nonhalt12967))))) :::
    (forever (neg Indv3_Part04.nonhalt1120)) :::
    (forever (pass_no EqvJoin02.TM2448.eqv (neg Indv3_Part02.nonhalt366))) :::
    (forever (pass_no EqvJoin02.TM2449.eqv (neg Indv3_Part02.nonhalt366))) :::
    (forever (neg CTLv2_Part09.nonhalt514)) :::
    (forever (neg Indv3_Part05.nonhalt1437)) :::
    k4785 :::
    (one (pass Eqv_v3.TM226.eqv (root k4785)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12389)) :::
    (forever (neg NG_v1_Part02.nonhalt13082)) :::
    (forever (neg Indv3_Part02.nonhalt392)) :::
    (forever (neg SBCv8.TM8.nonhalt)) :::
    (forever (neg CTLv1.nonhalt16480)) :::
    (forever (pass_no EqvJoin02.TM2450.eqv (neg CTLv1.nonhalt16480))) :::
    (forever (neg BECv1_6x2_solved.nonhalt11)) :::
    (forever (neg CTLv1.nonhalt22600)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76503)) :::
    (forever (neg CPS_LRU_v4.nonhalt65823)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm156)) eq_refl) :::
    (one (pass EqvJoin02.TM2451.eqv (at_slot (slot RWLAccHaltv3_Part01.tm156))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm10)) eq_refl) :::
    (one (pass EqvJoin02.TM2452.eqv (at_slot (slot RWLAccHaltv3_Part01.tm156))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm94)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm616)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1250.eqv (neg SBCv6a.TM3.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt11763)) :::
    (forever (neg CPS_LRU_v4.nonhalt67331)) :::
    (forever (pass_no EqvJoin04.TM4706.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2438.eqv) (pass_no EqvJoin04.TM4584.eqv (neg NG_v1_Part02.nonhalt12879))))) :::
    (forever (pass_no EqvJoin04.TM4585.eqv (pass_no EqvJoin04.TM4706.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2438.eqv) (pass_no EqvJoin04.TM4584.eqv (neg NG_v1_Part02.nonhalt12879)))))) :::
    k4808 :::
    (forever (neg TCv2_Part12.tm61)) :::
    (forever (pass_no EqvJoin02.TM2453.eqv (neg TCv2_Part12.tm61))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm4)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm3)) eq_refl) :::
    (forever (neg BC.TM8.nonhalt)) :::
    (one (pos CubicMess_TM3c.TM3c.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2676.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2655.eqv) (pass_no EqvJoin02.TM1605.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM360.eqv (pass_no Eqv_v3.TM309.eqv (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt))))) :::
    (forever (neg SBCv8.TM21.nonhalt)) :::
    (forever (neg SBCv8.TM22.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2028.eqv (pass_no Eqv_v4.TM7.eqv (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt))))) :::
    (forever (neg NG_v1_Part01.nonhalt10793)) :::
    (forever (pass_no Eqv_v2.TM217.eqv (neg SOC_2_4_v6.TM234.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2638.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2655.eqv) (pass_no EqvJoin02.TM1605.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no Eqv_v2.TM2648.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2655.eqv) (pass_no EqvJoin02.TM1605.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (neg CTLCertv1.tm268)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm66)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM75.eqv (neg SOC_2_2.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2639.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2655.eqv) (pass_no EqvJoin02.TM1605.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (one (pass EqvJoin01.TM89.eqv (at_slot (slot RWLAccHaltv3_Part02.tm363))) eq_refl) :::
    (forever (neg SOC_2_5_v1_First.TM36.nonhalt)) :::
    (one (pass EqvJoin03.TM3909.eqv (at_slot (slot RRBAHaltv1_Part03_tm62.tm66))) eq_refl) :::
    (forever (neg SOC_2_5_v1_First.TM39.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM669.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4757.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt)))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm94)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4707.eqv (neg SOC_2_5_v1_First.TM39.nonhalt))) :::
    (forever (neg ShiftOverflowCounter_F1C.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2355.eqv (pass_no EqvJoin03.TM4142.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt)))))) :::
    (forever (neg SOC_2_5_v1_First.TM49.nonhalt)) :::
    (forever (neg CTLv2_Part02.nonhalt58)) :::
    (forever (neg SOC_2_5_v1_First.TM46.nonhalt)) :::
    (one (pass Eqv_v3.TM142.eqv (root k4919)) eq_refl) :::
    (forever (neg SOC_2_5_v1_First.TM45.nonhalt)) :::
    (forever (neg SOCSSv5.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2454.eqv (neg SOC_2_5_v1_First.TM45.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2420.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt44)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt78)) :::
    (forever (pass_no Eqv_v2.TM2647.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2655.eqv) (pass_no EqvJoin02.TM1605.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (neg SOCv2_6x2_solved.nonhalt25)) :::
    (forever (pass_no EqvJoin04.TM5046.eqv (neg SOCv2_6x2_solved.nonhalt25))) :::
    (forever (pass_no EqvJoin02.TM2455.eqv (neg SOCv2_6x2_solved.nonhalt25))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4849.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2655.eqv) (pass_no EqvJoin02.TM1605.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))) :::
    (forever (neg Indv3_Part01.nonhalt48)) :::
    (forever (pass_no Eqv.TM110.eqv (pass_no Eqv_CSv1.Class1.TM43_34.eqv (pass_no (@iff_sym _ _ Eqv.TM77.eqv) (pass_no (@iff_sym _ _ Eqv.TM76.eqv) (pass_no (@iff_sym _ _ Eqv.TM75.eqv) (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt)))))))))) :::
    (forever (pass_no Eqv.TM53.eqv (neg M_1RB0LD_0RC1RA_1LD1RC_1LE0RF_HHH1LA_1LF0LA.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM547.eqv (pass_no Eqv.TM110.eqv (pass_no Eqv_CSv1.Class1.TM43_34.eqv (pass_no (@iff_sym _ _ Eqv.TM77.eqv) (pass_no (@iff_sym _ _ Eqv.TM76.eqv) (pass_no (@iff_sym _ _ Eqv.TM75.eqv) (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt))))))))))) :::
    (one (at_slot (slot RWLAccHaltv5.tm177)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM752.eqv (neg CTLv1.nonhalt2486))) :::
    (forever (pass_no EqvJoin02.TM2456.eqv (neg RWL_mod_v5_First.nonhalt76651))) :::
    (forever (neg IndBGAS_Part01.nonhalt117)) :::
    (forever (neg SOBCv8.TM25.nonhalt)) :::
    (forever (neg CTLv1.nonhalt22139)) :::
    (forever (neg CTLv1.nonhalt23848)) :::
    (forever (pass_no EqvJoin03.TM3912.eqv (neg CTLv1.nonhalt22139))) :::
    (forever (pass_no EqvJoin02.TM2457.eqv (neg CTLv1.nonhalt23575))) :::
    (forever (neg CTLv1.nonhalt23842)) :::
    (forever (pass_no EqvJoin02.TM2458.eqv (neg CTLv1.nonhalt21315))) :::
    (forever (pass_no EqvJoin02.TM1611.eqv (neg CTLv1.nonhalt22139))) :::
    (forever (pass_no EqvJoin01.TM90.eqv (neg CTLv1.nonhalt23575))) :::
    (forever (pass_no EqvJoin01.TM91.eqv (neg CTLv1.nonhalt21315))) :::
    (forever (pass_no EqvJoin02.TM2459.eqv (neg CTLv1.nonhalt23209))) :::
    (forever (pass_no EqvJoin02.TM2460.eqv (neg CTLv1.nonhalt23209))) :::
    (forever (neg M_1RB0LD_0RC1RA_1LD1RC_1LE0RF_HHH1LA_1LF0LA.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt12089)) :::
    (forever (neg NG_v1_Part02.nonhalt13071)) :::
    (forever (neg CPS_LRU_v4.nonhalt65174)) ::: nilC).
Qed.

Lemma part077
    (k4919 : Known (TM_from_str (List.nth 41 block077 "")))
    (k6442 : Known (TM_from_str (List.nth 141 block061 "")))
    (k4969 : Known (TM_from_str (List.nth 91 block077 ""))) : Covers (List.map TM_from_str block077).
Proof.
  exact (
    (one (pass (@iff_sym _ _ EqvJoin03.TM3859.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77190)) :::
    (forever (neg NG_v1_Part02.nonhalt12699)) :::
    (one (pass EqvJoin02.TM2461.eqv (at_slot (slot RWLAccHaltv3_Part02.tm457))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13200)) :::
    (one (pass EqvJoin02.TM2462.eqv (at_slot (slot UBRRBAHaltv1.tm5))) eq_refl) :::
    (forever (neg CTLv1.nonhalt23778)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4847.eqv) (pass_no EqvJoin04.TM4697.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3895.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no Eqv_v2.TM513.eqv (neg SOC_2_4_v6.TM236.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2688.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2641.eqv) (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no Eqv_v2.TM2637.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2641.eqv) (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2056.eqv) (pass_no EqvJoin04.TM5088.eqv (neg CGASv1.nonhalt36)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4708.eqv) (neg CTLv1.nonhalt24757))) :::
    (forever (pass_no EqvJoin02.TM2463.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4708.eqv) (neg CTLv1.nonhalt24757)))) :::
    (forever (neg NG_v1_Part01.nonhalt11335)) :::
    (one (pass EqvJoin03.TM3913.eqv (pass EqvJoin04.TM4694.eqv (at_slot (slot RWLAccHaltv1.tm1495)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2784)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24757)) :::
    (forever (pass_no EqvJoin02.TM2464.eqv (neg CTLv1.nonhalt24757))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm177)) eq_refl) :::
    (forever (neg Indv5_Part02.nonhalt47)) :::
    (forever (pass_no Eqv_v2.TM2681.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2641.eqv) (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no Eqv_v2.TM1302.eqv (pass_no EqvJoin02.TM2432.eqv (neg SOC_2_4_v6.TM234.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM342.eqv (pass_no Eqv_v3.TM343.eqv (neg SOC_2_3_v4.TM19.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM335.eqv (neg LongAccv1_Part02_tm24.tm24))) :::
    (one (pass EqvJoin03.TM3914.eqv (at_slot (slot RRBAHaltv1_Part03_tm62.tm66))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1352.eqv) (pass_no EqvJoin02.TM2433.eqv (neg SOC_2_2.TM2.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2678.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2641.eqv) (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (one (pass EqvJoin01.TM92.eqv (pass EqvJoin02.TM2434.eqv (at_slot (slot RWLAccHaltv3_Part02.tm363)))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2447.eqv (pass_no EqvJoin03.TM4144.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt)))))) :::
    (one (pass EqvJoin03.TM3915.eqv (at_slot (slot RRBAHaltv1_Part03_tm62.tm66))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2465.eqv (pass_no EqvJoin04.TM4707.eqv (neg SOC_2_5_v1_First.TM39.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2090.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm384)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1612.eqv (pass_no EqvJoin02.TM2465.eqv (pass_no EqvJoin04.TM4707.eqv (neg SOC_2_5_v1_First.TM39.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM141.eqv (neg ShiftOverflowCounter_F1C.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1613.eqv (pass_no Eqv_v2.TM2090.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4143.eqv) (pass_no Eqv_v2.TM367.eqv (neg SOC_2_5_v1_First.TM36.nonhalt)))))) :::
    (forever (pass_no EqvJoin02.TM2466.eqv (neg SOC_2_5_v1_First.TM49.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2467.eqv (neg CTLv2_Part02.nonhalt58))) :::
    (forever (pass_no Eqv_v3.TM624.eqv (neg SOC_2_5_v1_First.TM46.nonhalt))) :::
    k4919 :::
    (forever (pass_no EqvJoin02.TM2468.eqv (neg SOC_2_5_v1_First.TM45.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM139.eqv (neg SOCSSv5.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2469.eqv (neg SOC_2_5_v1_First.TM45.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3896.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3910.eqv) (neg SOCv1_6x2_solved.nonhalt44))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3911.eqv) (neg SOCv1_6x2_solved.nonhalt78))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4850.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no Eqv_v2.TM2679.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2641.eqv) (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM164.eqv) (pass_no EqvJoin02.TM2097.eqv (pass_no Eqv_v2.TM614.eqv (neg SOCv2_6x2_solved.nonhalt25))))) :::
    (forever (pass_no EqvJoin03.TM3916.eqv (pass_no EqvJoin04.TM5046.eqv (neg SOCv2_6x2_solved.nonhalt25)))) :::
    (forever (pass_no EqvJoin02.TM2470.eqv (neg SOCv2_6x2_solved.nonhalt25))) :::
    (forever (pass_no EqvJoin03.TM3917.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4849.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2641.eqv) (pass_no EqvJoin02.TM1607.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1894.eqv) (pass_no EqvJoin02.TM2095.eqv (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (neg CubicCapLoop.CubicCapLoop.TM30.nonhalt)) :::
    (one (pass EqvJoin01.TM544.eqv (at_slot (slot RWLAccHaltv3_Part01.tm252))) eq_refl) :::
    (forever (neg CTLv1.nonhalt18406)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3326.eqv) (neg CPS_LRU_v4.nonhalt68962))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77243)) :::
    (forever (neg NG_v1_Part01.nonhalt11558)) :::
    (one (pass EqvJoin02.TM2471.eqv (at_slot (slot RWLAccHaltv1.tm1495))) eq_refl) :::
    (one (pos SOBCv8.TM8.halt) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3506.eqv) (pass EqvJoin01.TM1020.eqv (at_slot (slot RWLAccHaltv3_Part01.tm28)))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4920.eqv (neg NG_v1_Part01.nonhalt11558))) :::
    (forever (pass_no EqvJoin02.TM2472.eqv (neg NG_v1_Part01.nonhalt11558))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2532.eqv) (neg SOC_3_3_v2.TM91.nonhalt))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3860.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3861.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498))) eq_refl) :::
    (forever (neg BLECv3y.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3918.eqv (neg BECv1_6x2_solved.nonhalt2))) :::
    (one (pass EqvJoin01.TM93.eqv (at_slot (slot RWLAccHaltv3_Part01.tm311))) eq_refl) :::
    (forever (neg Loop4v1.TM22.nonhalt)) :::
    (forever (neg Loop4v1.TM62.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1307.eqv) (pass_no EqvJoin02.TM2570.eqv (pass_no Eqv_v2.TM1254.eqv (neg Loop4v1.TM22.nonhalt))))) :::
    (forever (neg TCv1_Part01.tm284)) :::
    (one (pass EqvJoin04.TM4709.eqv (at_slot (slot UBRRBAHaltv1.tm5))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM546.eqv (neg FARv1_Part01.nonhalt94))) :::
    (forever (neg Loop3v2.TM29.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm28)) eq_refl) :::
    (one (pass Eqv_v2.TM780.eqv (pass Eqv_v3.TM102.eqv (root k6442))) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt466)) :::
    (forever (neg CTLv2_Part02.nonhalt35)) :::
    (forever (neg RWL_mod_v4.nonhalt74546)) :::
    (forever (pass_no EqvJoin04.TM4586.eqv (neg CTLv2_Part02.nonhalt35))) :::
    (forever (pass_no EqvJoin02.TM2473.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3464.eqv) (neg RWL_mod_v4.nonhalt70448)))) :::
    (one (pass EqvJoin02.TM1614.eqv (pass EqvJoin03.TM3886.eqv (pass EqvJoin04.TM4846.eqv (at_slot (slot RWLAccHaltv2_First.tm124))))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12379)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2474.eqv) (neg CPS_LRU_v3.nonhalt42049))) :::
    (forever (neg CPS_LRU_v3.nonhalt42049)) :::
    (forever (neg CPS_LRU_v4.nonhalt64589)) :::
    k4969 :::
    (forever (neg CTLv2_Part08.nonhalt463)) :::
    (forever (neg CPS_LRU_v1.nonhalt9909)) :::
    (forever (neg NG_v1_Part01.nonhalt11947)) :::
    (forever (neg NG_v1_Part02.nonhalt13211)) :::
    (forever (neg FARv1_Part01.nonhalt6)) :::
    (forever (neg FARv1_Part01.nonhalt40)) :::
    (forever (neg RWL_mod_v4.nonhalt66285)) :::
    (forever (neg CTLv1.nonhalt19461)) :::
    (forever (pass_no EqvJoin02.TM1615.eqv (neg Indv3_Part05.nonhalt1389))) :::
    (forever (pass_no EqvJoin02.TM1616.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3882.eqv) (pass_no EqvJoin03.TM3881.eqv (neg Indv3_Part05.nonhalt1389))))) :::
    (forever (pass_no EqvJoin03.TM3919.eqv (neg Indv3_Part04.nonhalt1182))) :::
    (forever (neg FARv3.nonhalt229)) :::
    (forever (pass_no EqvJoin03.TM3920.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3780.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1106.eqv) (neg CPS_LRU_v4.nonhalt68609))))) :::
    (forever (pass_no EqvJoin02.TM2475.eqv (neg RWL_mod_v5_Part03.nonhalt77063))) :::
    (forever (neg BECv3.ShiftDigit.nonhalt3)) :::
    (forever (pass_no Eqv_v2.TM1403.eqv (pass_no EqvJoin02.TM2659.eqv (pass_no Eqv_v2.TM2442.eqv (neg BECv3.ShiftDigit.nonhalt3))))) :::
    (forever (neg NG_v1_Part02.nonhalt13385)) :::
    (forever (pass_no EqvJoin03.TM3921.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3780.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1106.eqv) (neg CPS_LRU_v4.nonhalt68609))))) :::
    (forever (pass_no EqvJoin01.TM446.eqv (pass_no EqvJoin02.TM2099.eqv (neg RWL_mod_v4.nonhalt69349)))) :::
    (forever (neg NG_v1_Part01.nonhalt9512)) :::
    (forever (pass_no EqvJoin03.TM3922.eqv (neg NG_v1_Part01.nonhalt9512))) :::
    (forever (neg CPS_LRU_v4.nonhalt62308)) :::
    (forever (pass_no EqvJoin02.TM2476.eqv (neg CTLv1.nonhalt36481))) :::
    (forever (pass_no EqvJoin04.TM5095.eqv (neg FractalType1v1_6x2_solved.nonhalt1))) :::
    (forever (pass_no Eqv_v2.TM979.eqv (neg RRBAv1_Part02.tm160))) :::
    (forever (neg SOMDCv9.TM12.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77272)) :::
    (forever (neg NG_v1_Part01.nonhalt7394)) :::
    (forever (neg CPS_LRU_v4.nonhalt64590)) :::
    (forever (neg LMv3.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11659)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm36)) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt3)) :::
    (forever (pass_no EqvJoin01.TM1308.eqv (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))))) :::
    (forever (neg NG_v1_Part01.nonhalt11087)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm8)) eq_refl) :::
    (forever (neg RRBAv4.tm743)) ::: nilC).
Qed.

Lemma part076
    (k5056 : Known (TM_from_str (List.nth 49 block076 "")))
    (k5030 : Known (TM_from_str (List.nth 23 block076 "")))
    (k5038 : Known (TM_from_str (List.nth 31 block076 "")))
    (k5036 : Known (TM_from_str (List.nth 29 block076 "")))
    (k5043 : Known (TM_from_str (List.nth 36 block076 "")))
    (k5063 : Known (TM_from_str (List.nth 56 block076 "")))
    (k5119 : Known (TM_from_str (List.nth 112 block076 ""))) : Covers (List.map TM_from_str block076).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv1.tm1924)) eq_refl) :::
    (one (pass EqvJoin01.TM94.eqv (at_slot (slot RWLAccHaltv1.tm1924))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm151)) eq_refl) :::
    (forever (neg M_1RB0LA_0RC0LE_0RD1RC_1LD1RE_1LA1RF_HHH0RB.TM1.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt75262)) :::
    (forever (neg CPS_LRU_v4.nonhalt64270)) :::
    (forever (neg CTLv1.nonhalt11331)) :::
    (forever (neg FractalType0.TM1.nonhalt)) :::
    (forever (neg FractalType0.TM2.nonhalt)) :::
    (forever (neg CPS_LRU_v3.nonhalt51334)) :::
    (forever (neg IndBECv1.Others.nonhalt33)) :::
    (one (pass Eqv_v2.TM412.eqv (pass Eqv_v3.TM443.eqv (root k5056))) eq_refl) :::
    (forever (neg TCv1_Part01.tm265)) :::
    (forever (neg CGASv4.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1902.eqv) (neg CPS_LRU_v3.nonhalt56620))) :::
    (forever (neg NG_v1_Part02.nonhalt13206)) :::
    (forever (pass_no EqvJoin02.TM2477.eqv (neg NG_v1_Part02.nonhalt13206))) :::
    (forever (pass_no EqvJoin02.TM2478.eqv (neg NG_v1_Part02.nonhalt13206))) :::
    (forever (neg CTLv1.nonhalt6562)) :::
    (forever (neg NG_v1_Part01.nonhalt8863)) :::
    (forever (neg CTLv1.nonhalt21007)) :::
    (one (pass Eqv_v2.TM123.eqv (pass Eqv_v3.TM320.eqv (root k5030))) eq_refl) :::
    (one (pass Eqv_v2.TM2539.eqv (pass Eqv_v3.TM319.eqv (pass Eqv_v3.TM320.eqv (root k5030)))) eq_refl) :::
    k5030 :::
    (forever (pass_no EqvJoin01.TM545.eqv (neg RWL_mod_v5_First.nonhalt76516))) :::
    (forever (neg CTLv2_Part01.nonhalt2)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2480.eqv) (pass_no EqvJoin02.TM2479.eqv (neg CTLv2_Part01.nonhalt2)))) :::
    (forever (pass_no EqvJoin02.TM2479.eqv (neg CTLv2_Part01.nonhalt2))) :::
    (one (pass Eqv_v3.TM471.eqv (root k5038)) eq_refl) :::
    k5036 :::
    (forever (neg CTLv1.nonhalt6805)) :::
    k5038 :::
    (forever (neg NG_v1_Part01.nonhalt11101)) :::
    (forever (neg NG_v1_Part01.nonhalt11103)) :::
    (forever (pass_no EqvJoin01.TM546.eqv (neg CTLv1.nonhalt21687))) :::
    (forever (neg TCv3.TM3.nonhalt)) :::
    k5043 :::
    (one (pass Eqv_v3.TM470.eqv (root k5043)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9850)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1135)) eq_refl) :::
    (forever (neg CTLCertv1.tm265)) :::
    (forever (neg FractalMisc.TM10.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11625)) :::
    (forever (neg NG_v1_Part03.nonhalt13421)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm55)) eq_refl) :::
    (one (pass EqvJoin03.TM3923.eqv (at_slot (slot UBRRBAHaltv2.tm55))) eq_refl) :::
    (forever (neg CGASv4.TM2.nonhalt)) :::
    (forever (neg CTLv1.nonhalt24375)) :::
    (forever (neg NG_v1_Part01.nonhalt11757)) :::
    k5056 :::
    (one (pass Eqv_v3.TM443.eqv (root k5056)) eq_refl) :::
    (forever (neg TCv1_Part01.tm4)) :::
    (one (at_slot (slot RWLAccHaltv9_Part01_tm9_tm9.tm9)) eq_refl) :::
    (one (pass Eqv_v2.TM404.eqv (root k5030)) eq_refl) :::
    (one (pass Eqv_v3.TM319.eqv (pass Eqv_v3.TM320.eqv (root k5030))) eq_refl) :::
    (one (pass Eqv_RegularPairs.TM106.eqv (root k5063)) eq_refl) :::
    k5063 :::
    (one (pass Eqv_v3.TM467.eqv (root k5063)) eq_refl) :::
    (one (pass Eqv_v3.TM320.eqv (root k5030)) eq_refl) :::
    (forever (neg IndBGAS_Part02.nonhalt12)) :::
    (forever (neg IndBECv1.Others.nonhalt25)) :::
    (forever (neg TCv1_Part01.tm200)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm486)) eq_refl) :::
    (one (pass EqvJoin03.TM3924.eqv (at_slot (slot RWLAccHaltv3_Part02.tm486))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9606)) :::
    (one (pos Loop3v2.TM41.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1351.eqv (neg FARv1_Part02.nonhalt134))) :::
    (forever (pass_no EqvJoin02.TM2481.eqv (neg CPS_LRU_v4.nonhalt68188))) :::
    (forever (neg CTLv1.nonhalt4912)) :::
    (forever (neg IndBGAS_Part02.nonhalt35)) :::
    (forever (neg IndBGAS_Part02.nonhalt30)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm459)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4710.eqv (neg IndBGAS_Part02.nonhalt35))) :::
    (forever (pass_no EqvJoin02.TM2482.eqv (pass_no EqvJoin04.TM4710.eqv (neg IndBGAS_Part02.nonhalt35)))) :::
    (forever (neg IndBGAS_Part02.nonhalt19)) :::
    (forever (pass_no EqvJoin02.TM2483.eqv (neg IndBGAS_Part02.nonhalt19))) :::
    (forever (neg CTLv2_Part08.nonhalt451)) :::
    (forever (pass_no EqvJoin03.TM3925.eqv (neg NG_v1_Part01.nonhalt11087))) :::
    (forever (pass_no EqvJoin03.TM3926.eqv (neg NG_v1_Part01.nonhalt11087))) :::
    (forever (pass_no EqvJoin01.TM753.eqv (neg IndBGAS_Part01.nonhalt90))) :::
    (forever (pass_no EqvJoin01.TM447.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2114.eqv) (neg IndBGAS_Part01.nonhalt90)))) :::
    (forever (neg FractalType5v2.nonhalt7)) :::
    (forever (pass_no EqvJoin02.TM2484.eqv (neg FractalType5v2.nonhalt7))) :::
    (forever (neg RRBAv3.tm176)) :::
    (forever (neg CPS_LRU_v4.nonhalt67436)) :::
    (forever (pass_no EqvJoin02.TM2485.eqv (neg CPS_LRU_v4.nonhalt67436))) :::
    (forever (pass_no EqvJoin04.TM5020.eqv (neg CPS_LRU_v4.nonhalt67436))) :::
    (forever (neg NG_v1_Part01.nonhalt11802)) :::
    (forever (pass_no EqvJoin03.TM3927.eqv (neg NG_v1_Part01.nonhalt11802))) :::
    (forever (neg CTLv1.nonhalt19145)) :::
    (forever (neg CPS_LRU_v4.nonhalt67838)) :::
    (forever (pass_no EqvJoin03.TM3928.eqv (neg CTLv1.nonhalt19145))) :::
    (forever (pass_no EqvJoin04.TM5083.eqv (neg NG_v1_Part01.nonhalt11087))) :::
    (forever (neg NG_v1_Part01.nonhalt10851)) :::
    (forever (pass_no EqvJoin03.TM3929.eqv (pass_no EqvJoin04.TM5083.eqv (neg NG_v1_Part01.nonhalt11087)))) :::
    (forever (pass_no EqvJoin03.TM3930.eqv (pass_no EqvJoin04.TM5083.eqv (neg NG_v1_Part01.nonhalt11087)))) :::
    (forever (pass_no EqvJoin03.TM3931.eqv (neg NG_v1_Part01.nonhalt10851))) :::
    (forever (pass_no EqvJoin03.TM3932.eqv (pass_no EqvJoin04.TM5083.eqv (neg NG_v1_Part01.nonhalt11087)))) :::
    (forever (pass_no EqvJoin03.TM3933.eqv (pass_no EqvJoin04.TM5083.eqv (neg NG_v1_Part01.nonhalt11087)))) :::
    (forever (pass_no EqvJoin02.TM2486.eqv (neg CPS_LRU_v4.nonhalt67436))) :::
    (forever (neg FractalType1v5.TM12.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm596)) eq_refl) :::
    (forever (neg CTLv1.nonhalt15456)) :::
    (forever (neg CTLv1.nonhalt15700)) :::
    (forever (pass_no Eqv_v2.TM50.eqv (neg IndBGAS_Part01.nonhalt62))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm13)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm74)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM871.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3617.eqv) (pass EqvJoin02.TM1938.eqv (at_slot (slot RWLAccHaltv2_First.tm74))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2398.eqv (neg HLv2_Part01.nonhalt43))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76883)) :::
    (forever (neg M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.TM1.nonhalt)) :::
    (one (pass Eqv.TM29.eqv (root k5119)) eq_refl) :::
    k5119 ::: nilC).
Qed.

Lemma part075
    (k5206 : Known (TM_from_str (List.nth 86 block075 ""))) : Covers (List.map TM_from_str block075).
Proof.
  exact (
    (forever (neg SBCv6.TM13.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1997.eqv (neg SBCv1_6x2_solved.nonhalt103))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt58)) :::
    (forever (neg BTCv3.TM4.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76963)) :::
    (forever (pass_no EqvJoin01.TM1393.eqv (neg Indv4_Part01.nonhalt4))) :::
    (one (pass EqvJoin01.TM448.eqv (at_slot (slot RWLAccHaltv3_Part02.tm451))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM449.eqv (neg CTLv1.nonhalt23723))) :::
    (forever (neg SBCv8.TM20.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm176)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt73719)) :::
    (forever (pass_no EqvJoin04.TM4852.eqv (neg RWL_mod_v5_Part03.nonhalt77063))) :::
    (forever (pass_no Eqv_v2.TM1555.eqv (neg IndSBCv1.nonhalt53))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt0)) :::
    (forever (pass_no EqvJoin04.TM5021.eqv (pass_no Eqv_v2.TM1997.eqv (neg SBCv1_6x2_solved.nonhalt103)))) :::
    (forever (pass_no EqvJoin03.TM3934.eqv (pass_no Eqv_v2.TM1997.eqv (neg SBCv1_6x2_solved.nonhalt103)))) :::
    (forever (pass_no EqvJoin03.TM3935.eqv (neg SBCv1_6x2_solved.nonhalt58))) :::
    (forever (pass_no EqvJoin03.TM3936.eqv (neg SBCv1_6x2_solved.nonhalt58))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt234)) :::
    (forever (pass_no EqvJoin04.TM4853.eqv (neg SBCv1_6x2_solved.nonhalt234))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt302)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt131)) :::
    (forever (pass_no EqvJoin02.TM2487.eqv (neg SBCv1_6x2_solved.nonhalt131))) :::
    (forever (neg CPS_LRU_v4.nonhalt63129)) :::
    (forever (neg CTLv1.nonhalt24200)) :::
    (forever (neg RRBAv1_Part01.tm94)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76106)) :::
    (forever (neg NG_v1_Part01.nonhalt9669)) :::
    (forever (pass_no EqvJoin02.TM2488.eqv (neg NG_v1_Part01.nonhalt9669))) :::
    (forever (neg FractalMisc.TM14.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm65)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm95)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt74277)) :::
    (forever (neg RWL_mod_v4.nonhalt64713)) :::
    (forever (pass_no EqvJoin04.TM4587.eqv (neg CPS_LRU_v4.nonhalt63129))) :::
    (forever (neg CTLv1.nonhalt22898)) :::
    (forever (neg RWL_mod_v3.nonhalt57355)) :::
    (forever (neg PR_BouncerChaoticEdge.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1302.eqv (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))) :::
    (forever (pass_no Eqv_v2.TM603.eqv (neg RRBAv3.tm445))) :::
    (forever (neg FARv1_Part01.nonhalt56)) :::
    (one (pass EqvJoin02.TM2489.eqv (at_slot (slot RWLAccHaltv3_Part02.tm493))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt2557)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm76)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2490.eqv (neg NG_v1_Part01.nonhalt2557))) :::
    (forever (neg RRBAv1_Part02.tm160)) :::
    (forever (pass_no Eqv_v2.TM72.eqv (neg SOMDCv9.TM12.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4921.eqv (neg CTLv1.nonhalt33397))) :::
    (forever (neg FractalType6.TM7.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4711.eqv (neg FractalType6.TM7.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2491.eqv (pass_no EqvJoin04.TM4711.eqv (neg FractalType6.TM7.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM2492.eqv (pass_no EqvJoin04.TM4711.eqv (neg FractalType6.TM7.nonhalt)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76871)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76981)) :::
    (one (pos M_1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RDHHH.halt) eq_refl) :::
    (forever (neg SOMDCv8.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1076.eqv (neg RWL_mod_v4.nonhalt74546))) :::
    (forever (neg CTLv1.nonhalt15553)) :::
    (forever (pass_no EqvJoin02.TM2493.eqv (neg CTLv1.nonhalt15553))) :::
    (forever (pass_no EqvJoin02.TM1617.eqv (pass_no EqvJoin02.TM2493.eqv (neg CTLv1.nonhalt15553)))) :::
    (forever (neg CTLv1.nonhalt15348)) :::
    (forever (neg TranslatedBell.TM3.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm234)) eq_refl) :::
    (one (pass Eqv_v2.TM2427.eqv (at_slot (slot RWLAccHaltv4_Part01.tm227))) eq_refl) :::
    (one (pass EqvJoin02.TM2494.eqv (at_slot (slot RWLAccHaltv4_Part01.tm234))) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt568)) :::
    (forever (neg TCv1_Part01.tm93)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1242.eqv) (at_slot (slot RWLAccHaltv8_Part01_tm18_tm20.tm20))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm369)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2495.eqv (neg CTLv1.nonhalt15456))) :::
    (forever (pass_no EqvJoin01.TM95.eqv (neg CTLv1.nonhalt15456))) :::
    (one (pass EqvJoin04.TM5196.eqv (at_slot (slot RWLAccHaltv4_Part01.tm234))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2496.eqv (neg CTLv1.nonhalt15700))) :::
    (forever (neg CTLv1.nonhalt3543)) :::
    (forever (pass_no EqvJoin01.TM96.eqv (neg CTLv1.nonhalt15700))) :::
    (forever (neg NG_v1_Part02.nonhalt12978)) :::
    (forever (neg RWL_mod_v4.nonhalt75401)) :::
    (forever (pass_no Eqv_v2.TM2092.eqv (neg SBCv2.nonhalt27))) :::
    (forever (neg CTLv1.nonhalt23981)) :::
    (forever (neg CTLv1.nonhalt9709)) :::
    (forever (pass_no EqvJoin02.TM1618.eqv (neg CTLv1.nonhalt9709))) :::
    (forever (neg NG_v1_Part02.nonhalt12972)) :::
    (forever (neg NG_v1_Part02.nonhalt13151)) :::
    (forever (neg LongLoopv2.TM23.nonhalt)) :::
    (forever (neg RRBAv1_Part02.tm167)) :::
    (one (pass Eqv_v3.TM1.eqv (root k5206)) eq_refl) :::
    k5206 :::
    (forever (neg NG_v1_Part03.nonhalt13607)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3937.eqv) (neg CTLv1.nonhalt10508))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77250)) :::
    (forever (neg CTLv1.nonhalt10508)) :::
    (forever (neg SBCv2.nonhalt15)) :::
    (forever (pass_no Eqv_v2.TM414.eqv (neg SBCv2.nonhalt26))) :::
    (forever (pass_no Eqv_v2.TM2159.eqv (neg SBCv2_6x2_solved.nonhalt182))) :::
    (forever (pass_no EqvJoin03.TM3939.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3938.eqv) (pass_no Eqv_v2.TM2159.eqv (neg SBCv2_6x2_solved.nonhalt182))))) :::
    (forever (pass_no EqvJoin01.TM1222.eqv (neg CPS_LRU_v4.nonhalt64361))) :::
    (forever (pass_no EqvJoin02.TM1619.eqv (neg NG_v1_Part02.nonhalt13151))) :::
    (forever (neg NG_v1_Part01.nonhalt11414)) :::
    (forever (neg FARv1_Part01.nonhalt125)) :::
    (forever (pass_no Eqv_v2.TM652.eqv (neg RWL_mod_v5_Part04.nonhalt77252))) :::
    (forever (neg CTLv1.nonhalt24452)) :::
    (forever (neg FARv2.nonhalt26)) :::
    (forever (neg FT7Pair.TM22.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1910.eqv) (neg NG_v1_Part02.nonhalt12410))) :::
    (forever (neg CTLv1.nonhalt21870)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM266.eqv) (pass_no Eqv_v3.TM570.eqv (neg FIBv6.TM2.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM17.eqv (neg FIBv6.TM2.nonhalt))) :::
    (forever (neg CPS_LRU_v3.nonhalt42753)) :::
    (forever (pass_no Eqv_v2.TM783.eqv (neg SBCv2_6x2_solved.nonhalt93))) :::
    (forever (pass_no Eqv_v2.TM2373.eqv (neg SBCv2_6x2_solved.nonhalt19))) :::
    (forever (pass_no EqvJoin04.TM4712.eqv (pass_no Eqv_v2.TM783.eqv (neg SBCv2_6x2_solved.nonhalt93)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4713.eqv) (pass_no EqvJoin04.TM4922.eqv (pass_no Eqv_v2.TM2373.eqv (neg SBCv2_6x2_solved.nonhalt19))))) :::
    (forever (pass_no EqvJoin04.TM4922.eqv (pass_no Eqv_v2.TM2373.eqv (neg SBCv2_6x2_solved.nonhalt19)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt5)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt177)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt70)) :::
    (forever (neg FARv2.nonhalt19)) :::
    (forever (neg RWL_mod_v3.nonhalt56736)) :::
    (forever (neg HLv3.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1620.eqv (neg HLv3.TM4.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm661)) eq_refl) :::
    (forever (neg Loop4Mono.TM49.nonhalt)) :::
    (forever (neg RRBAv1_Part02.tm162)) :::
    (forever (neg SOMDCv8.TM2.nonhalt)) :::
    (forever (neg FractalType1v2.nonhalt1)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM20.eqv) (pass_no EqvJoin04.TM5015.eqv (neg SqrtSk17Like.TM8.nonhalt)))) :::
    (forever (neg RRBAv5.tm730)) :::
    (forever (neg CPS_LRU_v4.nonhalt66755)) :::
    (forever (neg PR_ChaoticAckBell.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1376.eqv (neg SBCv2.nonhalt15))) :::
    (forever (pass_no Eqv_v2.TM183.eqv (neg SBCv2.nonhalt26))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt28)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2730)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM840.eqv (neg FractalInv_v2.TM3.nonhalt))) :::
    (forever (neg M_1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_HHH0LA.TM1.nonhalt)) :::
    (forever (neg Loop4Mono.TM13.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4714.eqv (neg Loop4Mono.TM13.nonhalt))) ::: nilC).
Qed.

Lemma part074
    (k5315 : Known (TM_from_str (List.nth 58 block074 "")))
    (k5360 : Known (TM_from_str (List.nth 103 block074 "")))
    (k5378 : Known (TM_from_str (List.nth 121 block074 "")))
    (k5385 : Known (TM_from_str (List.nth 128 block074 ""))) : Covers (List.map TM_from_str block074).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv6.tm134)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12507)) :::
    (forever (neg NG_v1_Part02.nonhalt12606)) :::
    (forever (neg TCv2_Part16.tm65)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77142)) :::
    (forever (pass_no EqvJoin02.TM2497.eqv (neg RWL_mod_v5_Part04.nonhalt77142))) :::
    (one (at_slot (slot RWLAccHaltv7_Part02_tm40_tm41.tm41)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm771)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1743)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm142)) eq_refl) :::
    (one (pass EqvJoin03.TM3940.eqv (at_slot (slot RWLAccHaltv1.tm142))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm286)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM690.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5016.eqv) (neg SBCv2.nonhalt12)))) :::
    (forever (pass_no Eqv_v2.TM1963.eqv (neg SBCv2.nonhalt12))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM128.eqv) (pass Eqv_v3.TM584.eqv (pos CSv1.TM22H.halt))) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt478)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm292)) eq_refl) :::
    (one (pass EqvJoin02.TM2498.eqv (at_slot (slot RWLAccHaltv3_Part01.tm292))) eq_refl) :::
    (forever (neg SOMDCv1.TM16.nonhalt)) :::
    (forever (neg SOMDCv1.TM18.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76195)) :::
    (forever (pass_no EqvJoin02.TM1932.eqv (neg CPS_LRU_v4.nonhalt67100))) :::
    (forever (pass_no EqvJoin04.TM5066.eqv (neg NG_v1_Part01.nonhalt9512))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2499.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM265.eqv) (pass_no EqvJoin03.TM3155.eqv (neg RRBAv4.tm786))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM265.eqv) (pass_no EqvJoin03.TM3155.eqv (neg RRBAv4.tm786)))) :::
    (forever (pass_no Eqv_v2.TM759.eqv (neg SBCv2_6x2_solved.nonhalt68))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1621.eqv) (neg SBCv2_6x2_solved.nonhalt4))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm41)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_Misc.TM26.eqv) (pass_no Eqv_Misc.TM27.eqv (pass_no Eqv_v3.TM104.eqv (neg SOC_Long49b.SOC20.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM28.eqv (neg SBCv2_6x2_solved.nonhalt17))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt4)) :::
    (forever (pass_no Eqv_Misc.TM30.eqv (neg Long49.Long49.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM702.eqv (neg FARv1_Part01.nonhalt91))) :::
    (forever (neg Indv3_Part01.nonhalt5)) :::
    (one (pass Eqv_v2.TM241.eqv (pos CSv1.TM22H.halt)) eq_refl) :::
    (forever (neg CTLv1.nonhalt23810)) :::
    (forever (pass_no EqvJoin02.TM2500.eqv (neg FARv3.nonhalt223))) :::
    (forever (neg RWL_mod_v4.nonhalt62444)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1622.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1940.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3941.eqv) (pass_no EqvJoin03.TM3942.eqv (neg NG_v1_Part02.nonhalt13020)))) :::
    (forever (neg SBCv7.TM9.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1605.eqv) (pass_no Eqv_v3.TM604.eqv (neg LongLoopv2.TM16.nonhalt)))) :::
    (forever (neg FARv3.nonhalt241)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm628)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1395.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2986.eqv) (pass_no Eqv_v2.TM1229.eqv (neg FARv3.nonhalt241))))) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM606.eqv) (pass EqvJoin03.TM2984.eqv (pass (@iff_sym _ _ EqvJoin03.TM2985.eqv) (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628)))))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12892)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM607.eqv) (neg CPS_LRU_v4.nonhalt67253))) :::
    (forever (pass_no EqvJoin02.TM2501.eqv (neg RWL_mod_v4.nonhalt62444))) :::
    (forever (neg RWL_mod_v4.nonhalt61971)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77002)) :::
    (forever (neg RWL_mod_v4.nonhalt61784)) :::
    (forever (pass_no Eqv_Misc.TM47.eqv (neg M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt73884)) :::
    (forever (neg NG_v1_Part02.nonhalt13020)) :::
    (forever (pass_no EqvJoin03.TM3942.eqv (neg NG_v1_Part02.nonhalt13020))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76463)) :::
    (forever (pass_no Eqv_v2.TM706.eqv (neg LongLoopv2.TM2.nonhalt))) :::
    k5315 :::
    (forever (pass_no Eqv_v2.TM192.eqv (neg IndSBCv1.nonhalt14))) :::
    (forever (neg FIBv8Next.TM32.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM343.eqv (pass_no EqvJoin04.TM4232.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26)))))) :::
    (forever (pass_no EqvJoin02.TM2502.eqv (neg SBCv7.TM9.nonhalt))) :::
    (forever (neg SBCv7.TM18.nonhalt)) :::
    (forever (neg SBCv13.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM517.eqv (neg SBCv11.TM10f.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2503.eqv (neg SBCv7.TM9.nonhalt))) :::
    (forever (neg SBCv7.TM37.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt42)) :::
    (forever (neg SBCv7.TM4.nonhalt)) :::
    (forever (neg SBCv7.TM3.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt26)) :::
    (forever (neg NG_v1_Part01.nonhalt12165)) :::
    (forever (pass_no EqvJoin02.TM2504.eqv (neg SBCv7.TM18.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt12864)) :::
    (forever (neg NG_v1_Part02.nonhalt12974)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1940.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26))))) :::
    (forever (neg SBCv11.TM10e.nonhalt)) :::
    (forever (neg SBCv11.TM10f.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM130.eqv (neg LongLoopv2.TM17.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM365.eqv (neg LongLoopv2.TM16.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM458.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1605.eqv) (pass_no Eqv_v3.TM604.eqv (neg LongLoopv2.TM16.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1692.eqv (neg Loop12.TM13.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2147.eqv (neg LongLoopv3_Short.TM12.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM240.eqv) (pass_no Eqv.TM99.eqv (neg LongLoopv3_TM1.TM3.nonhalt)))) :::
    (one (pass EqvJoin02.TM2505.eqv (at_slot (slot RWLAccHaltv5.tm349))) eq_refl) :::
    (one (pass EqvJoin02.TM2506.eqv (at_slot (slot RWLAccHaltv5.tm349))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76524)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM605.eqv) (pass_no EqvJoin01.TM1065.eqv (neg CPS_LRU_v4.nonhalt69165)))) :::
    (forever (neg NG_v1_Part01.nonhalt11614)) :::
    (forever (neg CTLv2_Part03.nonhalt214)) :::
    (forever (neg HLv2_Part01.nonhalt52)) :::
    (forever (neg HLv2_Part01.nonhalt53)) :::
    (forever (pass_no Eqv_v2.TM1289.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2529.eqv) (pass_no EqvJoin04.TM4820.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3703.eqv) (neg IndSBCv1.nonhalt5)))))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt57)) :::
    (forever (pass_no Eqv_v2.TM1958.eqv (pass_no EqvJoin03.TM3704.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3703.eqv) (neg IndSBCv1.nonhalt5))))) :::
    (forever (neg IndSBCv1.nonhalt78)) :::
    (forever (pass_no Eqv_v2.TM1144.eqv (neg IndSBCv1.nonhalt5))) :::
    (forever (pass_no Eqv_v2.TM1709.eqv (neg SBCv7.TM31.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM742.eqv (neg SBCv2_6x2_solved.nonhalt31))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt18)) :::
    (forever (pass_no EqvJoin02.TM2507.eqv (neg FractalType1v1_6x2_solved.nonhalt18))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt43)) :::
    k5360 :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt46)) :::
    (forever (pass_no EqvJoin02.TM2508.eqv (neg FractalType1v1_6x2_solved.nonhalt46))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt22)) :::
    (forever (neg M_1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LCHHH.nonhalt)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt78)) :::
    (forever (pass_no EqvJoin02.TM1623.eqv (pass_no EqvJoin02.TM2508.eqv (neg FractalType1v1_6x2_solved.nonhalt46)))) :::
    (forever (neg FractalType1v2.nonhalt0)) :::
    (forever (pass_no EqvJoin02.TM2509.eqv (neg FractalType1v2.nonhalt0))) :::
    (forever (neg FractalType1v2.nonhalt3)) :::
    (forever (pass_no EqvJoin02.TM2510.eqv (neg FractalType1v2.nonhalt3))) :::
    (forever (pass_no EqvJoin02.TM2511.eqv (neg FractalType1v1_6x2_solved.nonhalt46))) :::
    (forever (pass_no Eqv_v2.TM727.eqv (neg SBCv3.TM142.nonhalt))) :::
    (forever (neg SBCv3.TM141.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt8303)) :::
    (forever (neg NG_v1_Part01.nonhalt11098)) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM638.eqv) (pass EqvJoin03.TM3134.eqv (pass (@iff_sym _ _ EqvJoin03.TM2985.eqv) (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM637.eqv) (pass EqvJoin03.TM3133.eqv (pass (@iff_sym _ _ EqvJoin03.TM2985.eqv) (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628)))))) eq_refl) :::
    k5378 :::
    (one (at_slot (slot RWLAccHaltv1.tm1535)) eq_refl) :::
    (forever (neg BECv10.TM12.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM493.eqv (neg BECv10.TM12.nonhalt))) :::
    (forever (neg BECv5.TM2.nonhalt)) :::
    (forever (neg BECv5.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13609)) :::
    k5385 :::
    (forever (pass_no EqvJoin03.TM3943.eqv (neg NG_v1_Part01.nonhalt11470))) :::
    (forever (pass_no EqvJoin02.TM2512.eqv (neg NG_v1_Part01.nonhalt11656))) ::: nilC).
Qed.

Lemma part073 : Covers (List.map TM_from_str block073).
Proof.
  exact (
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM683.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3703.eqv) (neg IndSBCv1.nonhalt5)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2513.eqv) (neg CTLv1.nonhalt24772))) :::
    (forever (neg CTLv1.nonhalt24772)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2514.eqv) (neg RWL_mod_v2.nonhalt32388))) :::
    (forever (neg LongNv1.TM1.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77079)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77082)) :::
    (forever (neg RWL_mod_v2.nonhalt32388)) :::
    (forever (neg CTLv1.nonhalt21526)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77076)) :::
    (forever (pass_no EqvJoin02.TM2515.eqv (neg RWL_mod_v5_Part03.nonhalt77076))) :::
    (forever (pass_no EqvJoin01.TM97.eqv (neg CTLv1.nonhalt21526))) :::
    (forever (pass_no EqvJoin03.TM3944.eqv (neg CTLv1.nonhalt21526))) :::
    (forever (pass_no EqvJoin04.TM4854.eqv (neg CTLv1.nonhalt21526))) :::
    (forever (pass_no EqvJoin03.TM3945.eqv (pass_no EqvJoin04.TM4854.eqv (neg CTLv1.nonhalt21526)))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77114)) :::
    (forever (neg CTLv2_Tail.nonhalt634)) :::
    (forever (neg CTLv1.nonhalt22604)) :::
    (forever (neg CTLv1.nonhalt22996)) :::
    (forever (neg FractalType0.TM40.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2516.eqv (neg FractalType0.TM40.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1624.eqv (neg FractalType0.TM40.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1625.eqv (pass_no EqvJoin02.TM2516.eqv (neg FractalType0.TM40.nonhalt)))) :::
    (forever (neg NG_v1_Part01.nonhalt11622)) :::
    (forever (neg CTLv1.nonhalt22727)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM239.eqv) (pass_no EqvJoin02.TM1625.eqv (pass_no EqvJoin02.TM2516.eqv (neg FractalType0.TM40.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1378.eqv) (pass_no EqvJoin02.TM1624.eqv (neg FractalType0.TM40.nonhalt)))) :::
    (forever (pass_no EqvJoin01.TM450.eqv (neg RWL_mod_v5_Part04.nonhalt77110))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77080)) :::
    (forever (pass_no EqvJoin02.TM2517.eqv (neg RWL_mod_v5_Part04.nonhalt77080))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1481.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4855.eqv) (neg FractalType0.TM40.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2463.eqv) (pass_no EqvJoin02.TM2017.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4855.eqv) (neg FractalType0.TM40.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM667.eqv (pass_no EqvJoin02.TM2516.eqv (neg FractalType0.TM40.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM15.eqv (neg FractalType0.TM40.nonhalt))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt30)) :::
    (forever (neg SBCv3.TM120.nonhalt)) :::
    (forever (neg SBCv3.TM122.nonhalt)) :::
    (forever (neg CTLv1.nonhalt21580)) :::
    (forever (neg HLv2_Part01.nonhalt43)) :::
    (forever (pass_no EqvJoin01.TM754.eqv (neg NG_v1_Part03.nonhalt13607))) :::
    (forever (neg CPS_LRU_v4.nonhalt63641)) :::
    (one (pass EqvJoin01.TM837.eqv (at_slot (slot RWLAccHaltv1.tm395))) eq_refl) :::
    (forever (neg TCv1_Part01.tm133)) :::
    (forever (neg FARv3.nonhalt192)) :::
    (forever (neg FractalType1v4.TM24.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2518.eqv (neg FractalType1v4.TM24.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1072.eqv) (pass_no EqvJoin03.TM3410.eqv (pass_no EqvJoin01.TM1051.eqv (neg FARv3.nonhalt192))))) :::
    (forever (neg CounterClass1.CounterClass1.TM16.nonhalt)) :::
    (forever (neg Sk17.TM4.nonhalt)) :::
    (forever (neg CTLv1.nonhalt18933)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt312)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3793.eqv) (neg SBCv1_6x2_solved.nonhalt319))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt2)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt331)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2254.eqv) (neg SBCv1_6x2_solved.nonhalt42))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2255.eqv) (neg SBCv1_6x2_solved.nonhalt235))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2024.eqv) (neg SBCv1_6x2_solved.nonhalt328))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3804.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3805.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2320.eqv) (neg SBCv1_6x2_solved.nonhalt61))) :::
    (forever (pass_no EqvJoin03.TM3946.eqv (neg CTLCertv1.tm147))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3794.eqv) (neg SBCv1_6x2_solved.nonhalt319))) :::
    (forever (neg FARv3.nonhalt250)) :::
    (forever (neg NG_v1_Part02.nonhalt12885)) :::
    (forever (pass_no Eqv_v2.TM1488.eqv (neg Loop4Mono.TM13.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2378.eqv) (pass_no EqvJoin04.TM4714.eqv (neg Loop4Mono.TM13.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM5115.eqv (neg CTLv2_Part02.nonhalt135))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm80)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm5)) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt27)) :::
    (forever (neg TCv1_Part01.tm145)) :::
    (one (pass EqvJoin03.TM3947.eqv (at_slot (slot RWLAccHaltv5.tm5))) eq_refl) :::
    (one (pass EqvJoin03.TM3948.eqv (at_slot (slot RWLAccHaltv5.tm5))) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt193)) :::
    (forever (pass_no Eqv_v2.TM1099.eqv (neg SBCv2_6x2_solved.nonhalt145))) :::
    (one (pass EqvJoin04.TM4959.eqv (at_slot (slot RWLAccHaltv3_Part02.tm487))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM98.eqv (neg RWL_mod_v5_Part04.nonhalt77142))) :::
    (forever (pass_no EqvJoin01.TM99.eqv (pass_no EqvJoin02.TM2497.eqv (neg RWL_mod_v5_Part04.nonhalt77142)))) :::
    (forever (neg CPS_LRU_v4.nonhalt64706)) :::
    (one (pass Eqv_RegularPairs.TM101.eqv (pos PR_SOBC.TM2.halt)) eq_refl) :::
    (one (pass EqvJoin03.TM3949.eqv (at_slot (slot RWLAccHaltv5.tm5))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1915.eqv (neg FractalType1v3.TM17.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2519.eqv (neg NG_v1_Part03.nonhalt13609))) :::
    (forever (pass_no EqvJoin02.TM2520.eqv (neg NG_v1_Part03.nonhalt13609))) :::
    (forever (pass_no EqvJoin02.TM2521.eqv (neg NG_v1_Part03.nonhalt13609))) :::
    (forever (neg CPS_LRU_v4.nonhalt68230)) :::
    (forever (neg NG_v1_Part01.nonhalt12345)) :::
    (forever (pass_no Eqv_v2.TM1221.eqv (neg SBCv1_6x2_solved.nonhalt139))) :::
    (forever (neg Indv3_Part02.nonhalt494)) :::
    (forever (pass_no EqvJoin04.TM4856.eqv (pass_no EqvJoin04.TM4952.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) ::: nilC).
Qed.

Lemma part072
    (k7482 : Known (TM_from_str (List.nth 94 block052 "")))
    (k5641 : Known (TM_from_str (List.nth 163 block072 ""))) : Covers (List.map TM_from_str block072).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv2_First.tm161)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3950.eqv (neg NG_v1_Part01.nonhalt11470))) :::
    (forever (pass_no Eqv_v3.TM247.eqv (neg PR54Anchor.TM1.nonhalt))) :::
    (forever (neg NG_v1_Part03.nonhalt13687)) :::
    (one (pass EqvJoin01.TM969.eqv (at_slot (slot RWLAccHaltv3_Part02.tm450))) eq_refl) :::
    (one (pass EqvJoin02.TM2522.eqv (pass EqvJoin01.TM969.eqv (at_slot (slot RWLAccHaltv3_Part02.tm450)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm21)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2530.eqv) (pass EqvJoin01.TM892.eqv (at_slot (slot RWLAccHaltv1.tm258)))) eq_refl) :::
    (one (pass EqvJoin02.TM2523.eqv (pass (@iff_sym _ _ EqvJoin02.TM2530.eqv) (pass EqvJoin01.TM892.eqv (at_slot (slot RWLAccHaltv1.tm258))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1335.eqv (neg RWL_mod_v5_Part03.nonhalt76986))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm12)) eq_refl) :::
    (forever (neg SOC_3_3_v3.TM33.nonhalt)) :::
    (forever (neg SOC_3_3_v3.TM32.nonhalt)) :::
    (forever (neg CTLv1.nonhalt11902)) :::
    (forever (neg SOC_2_3_v1.TM48.nonhalt)) :::
    (one (pass EqvJoin01.TM547.eqv (at_slot (slot RWLAccHaltv5.tm349))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1078.eqv (pass_no Eqv_Misc.TM47.eqv (neg M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.nonhalt)))) :::
    (one (pass Eqv_v2.TM1972.eqv (pass (@iff_sym _ _ Eqv_v2.TM1692.eqv) (root (forever (pass_no Eqv_v2.TM1692.eqv (neg Loop12.TM13.nonhalt)))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM427.eqv (neg SBCv7.TM37.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM100.eqv (neg NG_v1_Part02.nonhalt12864))) :::
    (forever (neg LongLoopv2.TM2.nonhalt)) :::
    (one (pass EqvJoin01.TM101.eqv (pass EqvJoin02.TM2505.eqv (at_slot (slot RWLAccHaltv5.tm349)))) eq_refl) :::
    (one (pass EqvJoin01.TM102.eqv (pass EqvJoin02.TM2506.eqv (at_slot (slot RWLAccHaltv5.tm349)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM103.eqv (neg RWL_mod_v5_First.nonhalt76524))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt33)) :::
    (forever (neg CTLv1.nonhalt10062)) :::
    (forever (neg CTLv1.nonhalt17498)) :::
    (forever (neg CTLv1.nonhalt37096)) :::
    (forever (pass_no Eqv_v2.TM2509.eqv (neg SOC_2_3_v4.TM46.nonhalt))) :::
    (forever (neg LongLoopv2.TM20.nonhalt)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt18)) :::
    (forever (pass_no EqvJoin02.TM2524.eqv (neg CubicCapLoop.CubicCapLoop.TM12.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2478)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm338)) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt209)) :::
    (forever (neg NG_v1_Part01.nonhalt11450)) :::
    (forever (neg PR54Anchor.TM1.nonhalt)) :::
    (forever (neg CTLv1.nonhalt19034)) :::
    (forever (pass_no Eqv_v3.TM168.eqv (pass_no Eqv_v3.TM169.eqv (pass_no Eqv_v3.TM170.eqv (pass_no Eqv_v3.TM171.eqv (neg SOMDC_Class1.TM50.nonhalt)))))) :::
    (forever (neg SOMDC_Class1.TM50.nonhalt)) :::
    (forever (neg Indv6.tm468)) :::
    (one (pos SOBCv8.TM27.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm163)) eq_refl) :::
    (forever (neg Indv4_Part02.nonhalt40)) :::
    (forever (neg CTLv1.nonhalt21134)) :::
    (forever (neg IndSBCv1.nonhalt93)) :::
    (one (pass EqvJoin02.TM2525.eqv (at_slot (slot RWLAccHaltv2_First.tm34))) eq_refl) :::
    (one (pass EqvJoin02.TM2526.eqv (pos CubicCapHalt_halt24.halt25)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt120)) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt146)) :::
    (forever (pass_no Eqv_v2.TM2324.eqv (neg SBCv2_6x2_solved.nonhalt4))) :::
    (forever (pass_no Eqv_v2.TM189.eqv (pass_no Eqv_Misc.TM30.eqv (neg Long49.Long49.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1889.eqv (neg SBCv2_6x2_solved.nonhalt17))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2603.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1621.eqv) (neg SBCv2_6x2_solved.nonhalt4)))) :::
    (one (pass EqvJoin01.TM104.eqv (at_slot (slot RWLAccHaltv3_Part01.tm41))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2143.eqv (pass_no (@iff_sym _ _ Eqv_Misc.TM26.eqv) (pass_no Eqv_Misc.TM27.eqv (pass_no Eqv_v3.TM104.eqv (neg SOC_Long49b.SOC20.nonhalt)))))) :::
    (one (pass Eqv_v2.TM1637.eqv (pos SOBCv5.TM61.halt)) eq_refl) :::
    (one (pass EqvJoin02.TM1626.eqv (at_slot (slot RWLAccHaltv3_Part01.tm41))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM148.eqv) (pass_no (@iff_sym _ _ Eqv_Misc.TM26.eqv) (pass_no Eqv_Misc.TM27.eqv (pass_no Eqv_v3.TM104.eqv (neg SOC_Long49b.SOC20.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5071.eqv) (neg RWL_mod_v3.nonhalt58533))) :::
    (forever (neg RWL_mod_v4.nonhalt74316)) :::
    (forever (pass_no Eqv_v2.TM2188.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM643.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2790.eqv) (pass_no Eqv_v2.TM2353.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2603.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1621.eqv) (neg SBCv2_6x2_solved.nonhalt4)))))))) :::
    (forever (neg Indv3_Part01.nonhalt111)) :::
    (forever (neg CTLv2_Part04.nonhalt386)) :::
    (forever (neg M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.nonhalt)) :::
    (one (pos Fast24.TM24.halt) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt491)) :::
    (forever (neg M_1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_HHH1LA.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11459)) :::
    (one (pass Eqv_v2.TM2552.eqv (pos M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC.TM1.halt)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm477)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1395.eqv (neg RWL_mod_v1.nonhalt12269))) :::
    (forever (pass_no EqvJoin01.TM838.eqv (neg NG_v1_Part01.nonhalt11569))) :::
    (one (pass EqvJoin01.TM839.eqv (at_slot (slot RWLAccHaltv5.tm362))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM452.eqv (pass_no EqvJoin02.TM2103.eqv (neg CTLv1.nonhalt11257)))) :::
    (forever (pass_no EqvJoin01.TM453.eqv (neg CTLv1.nonhalt11257))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm495)) eq_refl) :::
    (one (pos SOBCv8.TM12.halt) eq_refl) :::
    (one (pos SOBCv8.TM13.halt) eq_refl) :::
    (forever (neg TCv1_Part01.tm90)) :::
    (forever (pass_no Eqv_v2.TM1382.eqv (pass_no EqvJoin04.TM4667.eqv (pass_no Eqv_v2.TM2437.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3467.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1850.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2376.eqv) (pass_no EqvJoin02.TM1593.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2377.eqv) (pass_no EqvJoin02.TM1593.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))))))) :::
    (forever (pass_no EqvJoin02.TM1627.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2376.eqv) (pass_no EqvJoin02.TM1593.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))))) :::
    (forever (neg IndSBCv1.nonhalt53)) :::
    (forever (pass_no Eqv_v2.TM2450.eqv (pass_no Eqv_Misc.TM36.eqv (neg LongAccv1_Part02_tm28_tm28.tm28)))) :::
    (one (pass Eqv_v2.TM723.eqv (pass Eqv_Misc.TM13.eqv (root k7482))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM576.eqv) (pass_no EqvJoin01.TM483.eqv (neg RWL_mod_v5_Part03.nonhalt76757)))) :::
    (forever (neg Indv7.tm4)) :::
    (forever (neg Indv4_Part01.nonhalt1)) :::
    (forever (pass_no EqvJoin03.TM3951.eqv (neg Indv4_Part01.nonhalt1))) :::
    (forever (pass_no EqvJoin03.TM3952.eqv (neg Indv4_Part01.nonhalt1))) :::
    (forever (pass_no EqvJoin03.TM3953.eqv (neg Indv4_Part01.nonhalt1))) :::
    (forever (pass_no EqvJoin03.TM3954.eqv (neg Indv4_Part01.nonhalt1))) :::
    (forever (neg CPS_LRU_v3.nonhalt46838)) :::
    (forever (neg CPS_LRU_v3.nonhalt49332)) :::
    (forever (pass_no EqvJoin04.TM4715.eqv (neg IndSBCv1.nonhalt93))) :::
    (forever (neg FractalMisc.TM15.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM105.eqv (neg FractalMisc.TM15.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5102.eqv) (neg CTLv2_Part02.nonhalt96))) :::
    (forever (pass_no EqvJoin02.TM2527.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5102.eqv) (neg CTLv2_Part02.nonhalt96)))) :::
    (one (pass EqvJoin02.TM2528.eqv (pass EqvJoin01.TM969.eqv (at_slot (slot RWLAccHaltv3_Part02.tm450)))) eq_refl) :::
    (forever (neg CTLv1.nonhalt23008)) :::
    (forever (neg CGAS_others.TM3.nonhalt)) :::
    (one (pass EqvJoin02.TM2529.eqv (at_slot (slot RWLAccHaltv3_Part01.tm21))) eq_refl) :::
    (one (pass EqvJoin01.TM892.eqv (at_slot (slot RWLAccHaltv1.tm258))) eq_refl) :::
    (one (pass EqvJoin02.TM2531.eqv (pass (@iff_sym _ _ EqvJoin02.TM2530.eqv) (pass EqvJoin01.TM892.eqv (at_slot (slot RWLAccHaltv1.tm258))))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12447)) :::
    (one (pass EqvJoin02.TM1934.eqv (at_slot (slot RWLAccHaltv2_First.tm74))) eq_refl) :::
    (forever (neg FractalMisc.TM5.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt10198)) :::
    (forever (pass_no EqvJoin01.TM840.eqv (neg NG_v1_Part01.nonhalt8462))) :::
    (forever (neg SOC_3_3_v2.TM91.nonhalt)) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3862.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2533.eqv (neg SOC_2_2.TM2.nonhalt))) :::
    (forever (neg NG_v1_Part02.nonhalt12469)) :::
    (forever (pass_no EqvJoin02.TM2534.eqv (neg SOC_2_2.TM2.nonhalt))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt160)) :::
    (forever (pass_no EqvJoin02.TM2535.eqv (neg SBCv2_6x2_solved.nonhalt79))) :::
    (forever (pass_no EqvJoin03.TM3956.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3955.eqv) (neg SBCv2_6x2_solved.nonhalt160)))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3863.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498))) eq_refl) :::
    (one (pass Eqv_v3.TM194.eqv (pos SOBCv8.TM23.halt)) eq_refl) :::
    (one (pos SOBCv8.TM24.halt) eq_refl) :::
    (one (pos SOBCv8.TM21.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm472)) eq_refl) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm10.tm10)) eq_refl) :::
    (one (pos SOBCv8.TM23.halt) eq_refl) :::
    (forever (neg SBCv2_6x2_solved.nonhalt81)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt146)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt125)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt170)) :::
    (forever (neg NG_v1_Part02.nonhalt12526)) :::
    (forever (neg RRBAv1_Part02.tm161)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2417.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3897.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3898.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (neg NG_v1_Part01.nonhalt12392)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3795.eqv) (neg SBCv1_6x2_solved.nonhalt319))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3864.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498))) eq_refl) :::
    (forever (neg FARv1_Part04_nonhalt154.nonhalt154)) :::
    (forever (neg NG_v1_Part02.nonhalt12470)) :::
    (forever (pass_no Eqv_v2.TM768.eqv (neg FARv1_Part01.nonhalt28))) :::
    (forever (neg SOC_2_3_v4.TM19.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2536.eqv (neg SOC_3_3_v1.tm54))) :::
    (forever (pass_no Eqv_v3.TM341.eqv (pass_no Eqv_v3.TM342.eqv (pass_no Eqv_v3.TM343.eqv (neg SOC_2_3_v4.TM19.nonhalt))))) :::
    (forever (neg LongAccv1_Part02_tm24.tm24)) :::
    (forever (neg SOC_2_4_v5.TM66.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3957.eqv (neg CPS_LRU_v4.nonhalt68024))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2234.eqv) (pass_no EqvJoin02.TM2533.eqv (neg SOC_2_2.TM2.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM698.eqv (pass_no EqvJoin02.TM2534.eqv (neg SOC_2_2.TM2.nonhalt)))) :::
    (forever (neg TCv1_Part01.tm59)) :::
    (forever (neg NG_v1_Part01.nonhalt8351)) :::
    (forever (neg Loop3v2.TM40.nonhalt)) :::
    (one (pos TetraBell.TM1.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm238)) eq_refl) :::
    (one (pass EqvJoin02.TM2537.eqv (pass (@iff_sym _ _ EqvJoin02.TM2538.eqv) (at_slot (slot RWLAccHaltv4_Part01.tm242)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm242)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3958.eqv (neg CTLv1.nonhalt23810))) :::
    (forever (neg RRBAv4.tm1776)) :::
    (forever (neg RRBAv4.tm1748)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5116.eqv) (pass_no Eqv_v2.TM1219.eqv (neg RRBAv4.tm378)))) :::
    (forever (pass_no Eqv_v2.TM1219.eqv (neg RRBAv4.tm378))) :::
    (forever (neg RRBAv4.tm575)) :::
    k5641 :::
    (one (pass Eqv_v3.TM446.eqv (root k5641)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4716.eqv (neg SOC_2_4_v5.TM66.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4717.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (forever (pass_no EqvJoin02.TM2539.eqv (pass_no EqvJoin04.TM4716.eqv (neg SOC_2_4_v5.TM66.nonhalt)))) :::
    (forever (neg SOC_2_4_v3.TM52.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM178.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4718.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (forever (pass_no EqvJoin02.TM1628.eqv (neg SOC_2_4_v5.TM178.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1629.eqv (pass_no EqvJoin04.TM4718.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) :::
    (forever (neg SOC_2_4_v6.TM179.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM56.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3959.eqv) (pass_no EqvJoin04.TM4588.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4850.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))))) :::
    (forever (neg SOC_2_4_v5.TM59.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4588.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4850.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (one (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94))) eq_refl) :::
    (forever (neg IndBGAS_Only_nonhalt134.nonhalt134)) :::
    (forever (pass_no Eqv_v4.TM16.eqv (neg IndBGAS_Only_nonhalt134.nonhalt134))) ::: nilC).
Qed.

Lemma part071
    (k5689 : Known (TM_from_str (List.nth 30 block071 "")))
    (k5713 : Known (TM_from_str (List.nth 54 block071 "")))
    (k12203 : Known (TM_from_str (List.nth 84 block026 ""))) : Covers (List.map TM_from_str block071).
Proof.
  exact (
    (one (pos CubicMachines_TM39.TM49.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm14)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2097)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2020)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1573)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm956)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2104)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2626.eqv) (pass_no EqvJoin03.TM3970.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))))))) :::
    (forever (pass_no EqvJoin04.TM4624.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1848.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3971.eqv) (pass_no EqvJoin03.TM3970.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3960.eqv) (pass_no EqvJoin04.TM4624.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))))))) :::
    (forever (pass_no EqvJoin02.TM1630.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3961.eqv) (pass_no EqvJoin04.TM4624.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2541.eqv) (neg NG_v1_Part02.nonhalt13148))) :::
    (forever (neg NG_v1_Part02.nonhalt13148)) :::
    (one (pos TetraBell.TM10.halt) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt516)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4628.eqv) (neg CTLv2_Part09.nonhalt534))) :::
    (forever (neg Indv4_Part03.nonhalt51)) :::
    (forever (pass_no EqvJoin04.TM4719.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4628.eqv) (neg CTLv2_Part09.nonhalt534)))) :::
    (forever (neg NG_v1_Part01.nonhalt9114)) :::
    (forever (pass_no EqvJoin04.TM4720.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4628.eqv) (neg CTLv2_Part09.nonhalt534)))) :::
    (forever (pass_no EqvJoin04.TM4589.eqv (pass_no EqvJoin04.TM4720.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4628.eqv) (neg CTLv2_Part09.nonhalt534))))) :::
    (forever (pass_no EqvJoin04.TM4590.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4628.eqv) (neg CTLv2_Part09.nonhalt534)))) :::
    (forever (pass_no EqvJoin04.TM4721.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4628.eqv) (neg CTLv2_Part09.nonhalt534)))) :::
    (forever (pass_no EqvJoin04.TM4722.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4628.eqv) (neg CTLv2_Part09.nonhalt534)))) :::
    (forever (neg CTLv1.nonhalt10927)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1015)) eq_refl) :::
    (forever (neg CTLv1.nonhalt9237)) :::
    k5689 :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3962.eqv) (neg RWL_mod_v4.nonhalt73856))) :::
    (forever (neg RWL_mod_v4.nonhalt73856)) :::
    (forever (pass_no EqvJoin03.TM3963.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3962.eqv) (neg RWL_mod_v4.nonhalt73856)))) :::
    (forever (neg NG_v1_Part01.nonhalt10425)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm681)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12374)) :::
    (forever (neg CTLv1.nonhalt17255)) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM77.eqv) (pass_no (@iff_sym _ _ Eqv.TM76.eqv) (pass_no (@iff_sym _ _ Eqv.TM75.eqv) (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt)))))))) :::
    (forever (neg CTLv2_Part08.nonhalt405)) :::
    (forever (neg NG_v1_Part01.nonhalt12265)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77191)) :::
    (forever (neg FractalType0.TM20.nonhalt)) :::
    (one (pass Eqv_v2.TM1434.eqv (at_slot (slot UBRRBAHaltv1.tm6))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2542.eqv (neg NG_v1_Part02.nonhalt12469))) :::
    (forever (pass_no EqvJoin02.TM2543.eqv (neg NG_v1_Part01.nonhalt11772))) :::
    (forever (neg NG_v1_Part01.nonhalt8865)) :::
    (forever (neg Indv5_Part01.nonhalt15)) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM75.eqv) (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt)))))) :::
    (forever (neg NG_v1_Part01.nonhalt11887)) :::
    (forever (pass_no EqvJoin03.TM3964.eqv (neg NG_v1_Part01.nonhalt11887))) :::
    (forever (neg IndBGAS_Part01.nonhalt59)) :::
    (forever (neg SBCv6.TM14.nonhalt)) :::
    (forever (neg SBCv6.TM12.nonhalt)) :::
    k5713 :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM756.eqv) (pass_no EqvJoin02.TM2692.eqv (neg CTLv1.nonhalt21861)))) :::
    (forever (neg CTLv1.nonhalt17842)) :::
    (forever (pass_no EqvJoin03.TM3965.eqv (neg CTLv1.nonhalt17842))) :::
    (forever (pass_no EqvJoin01.TM549.eqv (neg TCv1_Part01.tm325))) :::
    (one (pos SOBCv8.TM14.halt) eq_refl) :::
    (forever (neg TCv1_Part01.tm149)) :::
    (forever (neg CPS_LRU_v3.nonhalt57619)) :::
    (forever (neg CPS_LRU_v4.nonhalt66463)) :::
    (forever (pass_no EqvJoin02.TM2544.eqv (neg CPS_LRU_v4.nonhalt66463))) :::
    (forever (neg TCv2_Part01.tm3)) :::
    (one (at_slot (slot RWLAccHaltv6.tm131)) eq_refl) :::
    (one (pass EqvJoin02.TM2545.eqv (at_slot (slot RWLAccHaltv6.tm131))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10693)) :::
    (forever (neg NG_v1_Part01.nonhalt12286)) :::
    (forever (neg SOBCv8.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3966.eqv (neg TCv2_Part01.tm3))) :::
    (forever (neg CPS_LRU_v4.nonhalt67901)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt38)) :::
    (forever (neg FractalType1v2.nonhalt17)) :::
    (forever (pass_no EqvJoin03.TM3967.eqv (neg FractalType1v1_6x2_solved.nonhalt38))) :::
    (forever (pass_no EqvJoin03.TM3968.eqv (neg FractalType1v2.nonhalt17))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt31)) :::
    (forever (neg RWL_mod_v4.nonhalt67466)) :::
    (forever (pass_no EqvJoin02.TM2546.eqv (neg FractalType1v1_6x2_solved.nonhalt31))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt55)) :::
    (forever (pass_no EqvJoin02.TM2547.eqv (neg FractalType1v1_6x2_solved.nonhalt55))) :::
    (forever (neg CTLv1.nonhalt16324)) :::
    (forever (pass_no EqvJoin03.TM3969.eqv (neg CTLv1.nonhalt16324))) :::
    (forever (pass_no EqvJoin04.TM4591.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4628.eqv) (neg CTLv2_Part09.nonhalt534)))) :::
    (one (pass EqvJoin01.TM105.eqv (at_slot (slot RWLAccHaltv6.tm14))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3970.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2165.eqv) (pass_no EqvJoin02.TM1630.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3971.eqv) (pass_no EqvJoin03.TM3970.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM961.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5082.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3885.eqv) (pass_no Eqv_v2.TM1486.eqv (neg FractalType2.nonhalt10)))))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76921)) :::
    (one (at_slot (slot RWLAccHaltv1.tm966)) eq_refl) :::
    (one (pass EqvJoin02.TM2548.eqv (at_slot (slot RWLAccHaltv1.tm966))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11443)) :::
    (one (pos M_1RB0RA_0RC0LE_1LC0LD_1RA1LF_HHH1LD_1LD1LB.halt) eq_refl) :::
    (forever (neg Indv3_Part02.nonhalt352)) :::
    (forever (neg RWL_mod_v4.nonhalt69199)) :::
    (forever (neg RWL_mod_v4.nonhalt64319)) :::
    (forever (neg RWL_mod_v4.nonhalt64364)) :::
    (forever (neg RWL_mod_v4.nonhalt69278)) :::
    (forever (neg CPS_LRU_v3.nonhalt48845)) :::
    (forever (neg RWL_mod_v4.nonhalt64335)) :::
    (forever (neg RWL_mod_v4.nonhalt74789)) :::
    (forever (pass_no EqvJoin04.TM5000.eqv (neg FractalType0.TM20.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3972.eqv (pass_no EqvJoin04.TM5000.eqv (neg FractalType0.TM20.nonhalt)))) :::
    (forever (neg CPS_LRU_v4.nonhalt68235)) :::
    (forever (neg SOBCv8.TM26.nonhalt)) :::
    (forever (neg TCv1_Part01.tm258)) :::
    (forever (neg BECv1_6x2_solved.nonhalt114)) :::
    (forever (neg BECv1_6x2_solved.nonhalt119)) :::
    (forever (neg SOC_4_4.TM2.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt9529)) :::
    (one (pos SOBCv8.TM3.halt) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt67542)) :::
    (forever (pass_no EqvJoin04.TM5079.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5070.eqv) (neg NG_v1_Part01.nonhalt9816)))) :::
    (one (pos SqrtSk17Like_v3.TM1.halt) eq_refl) :::
    (one (pass Eqv_v3.TM639.eqv (pass Eqv.TM70.eqv (root k12203))) eq_refl) :::
    (forever (pass_no Eqv_Misc.TM64.eqv (neg PR54Anchor.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM357.eqv (pass_no Eqv_Misc.TM64.eqv (neg PR54Anchor.TM1.nonhalt)))) ::: nilC).
Qed.

Lemma part070
    (k5812 : Known (TM_from_str (List.nth 35 block070 "")))
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k12203 : Known (TM_from_str (List.nth 84 block026 ""))) : Covers (List.map TM_from_str block070).
Proof.
  exact (
    (forever (neg SOTCv2.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt13334)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1907.eqv) (neg RRBAv9.tm8))) :::
    (one (pos Return436.TM436.halt) eq_refl) :::
    (forever (neg FractalType0.TM3.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt73405)) :::
    (forever (neg CPS_LRU_v3.nonhalt48079)) :::
    (forever (pass_no EqvJoin03.TM3973.eqv (neg CTLCertv1.tm147))) :::
    (forever (neg FARv4.nonhalt84)) :::
    (forever (pass_no EqvJoin03.TM3974.eqv (neg Loop4Mono.TM45.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2549.eqv (neg NG_v1_Part01.nonhalt12374))) :::
    (forever (neg RWL_mod_v3.nonhalt44278)) :::
    (forever (neg RWL_mod_v3.nonhalt54535)) :::
    (forever (neg RWL_mod_v3.nonhalt53245)) :::
    (forever (neg RWL_mod_v3.nonhalt53477)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt65)) :::
    (one (pos SOBCv5.TM55.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM106.eqv (neg NG_v1_Part01.nonhalt10425))) :::
    (forever (pass_no EqvJoin01.TM107.eqv (neg NG_v1_Part01.nonhalt12374))) :::
    (forever (neg RWL_mod_v4.nonhalt68267)) :::
    (forever (neg NG_v1_Part01.nonhalt11375)) :::
    (forever (neg NG_v1_Part01.nonhalt12015)) :::
    (forever (neg CounterFinned.TM8.nonhalt)) :::
    (forever (neg BC.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM108.eqv (pass_no EqvJoin03.TM3973.eqv (neg CTLCertv1.tm147)))) :::
    (forever (pass_no Eqv_v2.TM234.eqv (neg FARv4.nonhalt84))) :::
    (forever (neg BTCv3.TM10.nonhalt)) :::
    (one (pos SBCv9.TM1.halt) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt158)) :::
    (forever (pass_no EqvJoin01.TM1350.eqv (neg TCv1_Part02.tm354))) :::
    (forever (pass_no EqvJoin03.TM3975.eqv (neg CTLv2_Part03.nonhalt315))) :::
    (forever (pass_no EqvJoin03.TM3976.eqv (pass_no EqvJoin03.TM3975.eqv (neg CTLv2_Part03.nonhalt315)))) :::
    (forever (neg BLECv2.TM2.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt74792)) :::
    (forever (neg CTLv2_Part03.nonhalt375)) :::
    k5812 :::
    (one (pass Eqv_v2.TM2453.eqv (pass Eqv_WordPairs.TM77.eqv (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2839)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9193)) :::
    (forever (pass_no EqvJoin04.TM4857.eqv (neg NG_v1_Part01.nonhalt9193))) :::
    (forever (pass_no EqvJoin03.TM3977.eqv (neg NG_v1_Part01.nonhalt9193))) :::
    (one (pos M_1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RAHHH.TM1.halt) eq_refl) :::
    (forever (neg CTLv1.nonhalt10544)) :::
    (forever (pass_no EqvJoin02.TM2550.eqv (neg CTLv1.nonhalt10544))) :::
    (one (pass EqvJoin02.TM1631.eqv (at_slot (slot RWLAccHaltv2_First.tm124))) eq_refl) :::
    (one (pass EqvJoin04.TM5005.eqv (at_slot (slot RWLAccHaltv2_First.tm128))) eq_refl) :::
    (forever (neg CTLv1.nonhalt24172)) :::
    (forever (neg CPS_LRU_v4.nonhalt68537)) :::
    (forever (pass_no EqvJoin02.TM2551.eqv (neg CPS_LRU_v4.nonhalt68537))) :::
    (forever (neg BGASv2.TM19.nonhalt)) :::
    (forever (neg BGASv2.TM21.nonhalt)) :::
    (forever (neg IndBECv1.Others.nonhalt23)) :::
    (one (pass EqvJoin02.TM1632.eqv (at_slot (slot RWLAccHaltv1.tm2839))) eq_refl) :::
    (one (pass EqvJoin03.TM3978.eqv (at_slot (slot RWLAccHaltv1.tm2839))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM109.eqv (neg RWL_mod_v4.nonhalt74792))) :::
    (forever (neg NG_v1_Part01.nonhalt9796)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm6)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2552.eqv (neg IndBECv1.Others.nonhalt23))) :::
    (forever (pass_no EqvJoin02.TM2553.eqv (neg IndBECv1.Others.nonhalt23))) :::
    (one (pass Eqv_WordPairs.TM77.eqv (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151))) eq_refl) :::
    (one (pass Eqv_v3.TM537.eqv (pass Eqv_v3.TM538.eqv (pass Eqv_WordPairs.TM77.eqv (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151))))) eq_refl) :::
    (one (pass Eqv_v3.TM538.eqv (pass Eqv_WordPairs.TM77.eqv (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM110.eqv (pass_no EqvJoin04.TM4857.eqv (neg NG_v1_Part01.nonhalt9193)))) :::
    (forever (pass_no EqvJoin01.TM111.eqv (pass_no EqvJoin03.TM3977.eqv (neg NG_v1_Part01.nonhalt9193)))) :::
    (forever (pass_no Eqv_v2.TM2347.eqv (neg CTLv2_Part08.nonhalt492))) :::
    (forever (neg TCv1_Part01.tm78)) :::
    (one (pass Eqv.TM69.eqv (pass (@iff_sym _ _ Eqv_v3.TM543.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2575.eqv) (pass Eqv_v3.TM621.eqv (pass Eqv.TM70.eqv (root k12203)))))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5069.eqv (pass_no EqvJoin04.TM5079.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5070.eqv) (neg NG_v1_Part01.nonhalt9816))))) :::
    (one (pass EqvJoin01.TM841.eqv (at_slot (slot RWLAccHaltv3_Part01.tm151))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1819.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4659.eqv) (neg SBCv3.TM103.nonhalt)))) :::
    (forever (neg FractalMisc.TM4.nonhalt)) :::
    (forever (neg SBCv6.TM3.nonhalt)) ::: nilC).
Qed.

Lemma part069
    (k5854 : Known (TM_from_str (List.nth 5 block069 ""))) : Covers (List.map TM_from_str block069).
Proof.
  exact (
    (forever (pass_no EqvJoin01.TM842.eqv (pass_no EqvJoin04.TM4910.eqv (neg NG_v1_Part01.nonhalt8462)))) :::
    (forever (pass_no Eqv.TM98.eqv (neg RRBAv1_Part02.tm161))) :::
    (forever (pass_no EqvJoin01.TM550.eqv (neg NG_v1_Part01.nonhalt10586))) :::
    (forever (neg NG_v1_Part02.nonhalt12816)) :::
    (forever (neg CTLv2_Part02.nonhalt110)) :::
    k5854 :::
    (forever (pass_no Eqv_v2.TM574.eqv (neg SBCv2_6x2_solved.nonhalt72))) :::
    (one (pass EqvJoin02.TM1927.eqv (at_slot (slot RWLAccHaltv2_First.tm74))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3979.eqv (neg SBCv1_6x2_solved.nonhalt234))) :::
    (forever (pass_no EqvJoin02.TM2554.eqv (neg SBCv1_6x2_solved.nonhalt131))) :::
    (forever (pass_no EqvJoin03.TM3980.eqv (neg NG_v1_Part01.nonhalt9512))) :::
    (forever (neg NG_v1_Part03.nonhalt13537)) :::
    (one (pass EqvJoin02.TM2555.eqv (at_slot (slot RWLAccHaltv3_Part01.tm247))) eq_refl) :::
    (one (pass EqvJoin02.TM2556.eqv (at_slot (slot RWLAccHaltv3_Part01.tm247))) eq_refl) :::
    (forever (neg Indv3_Part02.nonhalt533)) :::
    (forever (pass_no EqvJoin02.TM2557.eqv (neg CPS_LRU_v4.nonhalt67386))) :::
    (forever (pass_no EqvJoin02.TM2558.eqv (neg CPS_LRU_v4.nonhalt67386))) :::
    (forever (neg CPS_LRU_v4.nonhalt66330)) :::
    (forever (neg RWL_mod_v4.nonhalt67955)) :::
    (forever (neg CTLv1.nonhalt10075)) :::
    (forever (neg NG_v1_Part01.nonhalt11676)) :::
    (forever (neg FARv4.nonhalt81)) ::: nilC).
Qed.

Lemma part068
    (k10634 : Known (TM_from_str (List.nth 1 block036 "")))
    (k5882 : Known (TM_from_str (List.nth 11 block068 ""))) : Covers (List.map TM_from_str block068).
Proof.
  exact (
    (forever (neg RWL_mod_v5_First.nonhalt75911)) :::
    (forever (neg CTLv1.nonhalt20194)) :::
    (forever (neg NG_v1_Part01.nonhalt11982)) :::
    (forever (neg NG_v1_Part01.nonhalt9111)) :::
    (forever (pass_no EqvJoin03.TM3981.eqv (neg NG_v1_Part02.nonhalt12722))) :::
    (forever (pass_no EqvJoin03.TM3982.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3757.eqv) (neg NG_v1_Part03.nonhalt13570)))) :::
    (forever (pass_no EqvJoin02.TM2559.eqv (neg FARv3.nonhalt223))) :::
    (one (pass Eqv_v2.TM1119.eqv (root k10634)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1633.eqv (pass_no EqvJoin03.TM3883.eqv (neg Indv3_Part05.nonhalt1389)))) :::
    (forever (neg CTLv1.nonhalt21970)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4687.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    k5882 :::
    (forever (neg NG_v1_Part01.nonhalt10522)) :::
    (forever (neg PR_BouncerChaoticEdge.TM1.nonhalt)) :::
    (forever (neg RWL_mod_v3.nonhalt55779)) :::
    (forever (neg CTLv1.nonhalt23948)) :::
    (forever (pass_no EqvJoin02.TM2560.eqv (neg CTLv1.nonhalt23948))) :::
    (forever (neg RRBAv4.tm1228)) :::
    (forever (neg RRBAv4.tm1205)) :::
    (forever (pass_no EqvJoin02.TM2561.eqv (neg RRBAv4.tm1228))) :::
    (forever (pass_no EqvJoin02.TM2562.eqv (neg RRBAv4.tm1205))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm20)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77007)) :::
    (forever (pass_no EqvJoin01.TM551.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2474.eqv) (neg CPS_LRU_v3.nonhalt42049)))) :::
    (forever (pass_no EqvJoin01.TM552.eqv (neg CPS_LRU_v3.nonhalt42049))) :::
    (forever (pass_no Eqv_v2.TM447.eqv (pass_no (@iff_sym _ _ Eqv.TM21.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM251.eqv) (neg LongLoopv3_TM1.TM3.nonhalt))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm14)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM112.eqv (pass_no EqvJoin02.TM1593.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))) :::
    (forever (pass_no EqvJoin01.TM114.eqv (pass_no EqvJoin02.TM1591.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))) :::
    (forever (pass_no EqvJoin01.TM115.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367))))))) :::
    (forever (pass_no EqvJoin01.TM116.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))) :::
    (forever (pass_no EqvJoin01.TM117.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2372.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2373.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))) :::
    (forever (neg HLv2_Part01.nonhalt44)) :::
    (forever (neg M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.nonhalt)) :::
    (one (pass EqvJoin01.TM118.eqv (pass EqvJoin02.TM1596.eqv (at_slot (slot RWLAccHaltv3_Part02.tm404)))) eq_refl) :::
    (one (pass EqvJoin01.TM119.eqv (pass EqvJoin02.TM1595.eqv (at_slot (slot RWLAccHaltv3_Part02.tm404)))) eq_refl) :::
    (one (pass EqvJoin01.TM120.eqv (pass EqvJoin02.TM1594.eqv (at_slot (slot RWLAccHaltv3_Part02.tm404)))) eq_refl) :::
    (one (pass EqvJoin01.TM121.eqv (at_slot (slot RWLAccHaltv3_Part02.tm404))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4858.eqv (neg FARv3.nonhalt223))) :::
    (forever (pass_no EqvJoin02.TM1634.eqv (pass_no EqvJoin02.TM2559.eqv (neg FARv3.nonhalt223)))) :::
    (forever (pass_no EqvJoin02.TM2563.eqv (neg FARv3.nonhalt223))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2374.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4581.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2375.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1592.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM113.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4674.eqv) (neg RWL_mod_v5_First.nonhalt76367)))))))) :::
    (forever (pass_no EqvJoin01.TM122.eqv (neg Indv3_Part05.nonhalt1389))) :::
    (forever (pass_no EqvJoin01.TM123.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3882.eqv) (pass_no EqvJoin03.TM3881.eqv (neg Indv3_Part05.nonhalt1389))))) :::
    (forever (pass_no EqvJoin01.TM124.eqv (pass_no EqvJoin02.TM1597.eqv (pass_no EqvJoin03.TM3881.eqv (neg Indv3_Part05.nonhalt1389))))) :::
    (forever (pass_no EqvJoin01.TM125.eqv (pass_no EqvJoin03.TM3883.eqv (neg Indv3_Part05.nonhalt1389)))) :::
    (forever (pass_no EqvJoin01.TM126.eqv (pass_no EqvJoin03.TM3881.eqv (neg Indv3_Part05.nonhalt1389)))) :::
    (forever (neg Loop4v2.TM23.nonhalt)) :::
    (forever (neg Loop4v2.TM60.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11240)) :::
    (forever (neg RWL_mod_v2.nonhalt33031)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77255)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76653)) :::
    (forever (neg CTLv1.nonhalt22099)) :::
    (forever (neg NG_v1_Part02.nonhalt13204)) ::: nilC).
Qed.

Lemma part067
    (k12203 : Known (TM_from_str (List.nth 84 block026 "")))
    (k5961 : Known (TM_from_str (List.nth 32 block067 "")))
    (k5963 : Known (TM_from_str (List.nth 34 block067 ""))) : Covers (List.map TM_from_str block067).
Proof.
  exact (
    (forever (neg CTLv2_Part07_nonhalt399.nonhalt400)) :::
    (forever (neg CPS_LRU_v4.nonhalt68834)) :::
    (forever (pass_no EqvJoin02.TM2564.eqv (neg CPS_LRU_v4.nonhalt68834))) :::
    (forever (neg CTLv1.nonhalt18350)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76252)) :::
    (forever (neg CTLv1.nonhalt16701)) :::
    (forever (neg NG_v1_Part01.nonhalt9719)) :::
    (forever (neg RWL_mod_v4.nonhalt65243)) :::
    (forever (neg TranslatedBellv3.TM5.nonhalt)) :::
    (one (pass EqvJoin01.TM127.eqv (pass EqvJoin02.TM1589.eqv (pass EqvJoin04.TM4694.eqv (at_slot (slot RWLAccHaltv1.tm1495))))) eq_refl) :::
    (one (pass EqvJoin01.TM128.eqv (pass EqvJoin04.TM4694.eqv (at_slot (slot RWLAccHaltv1.tm1495)))) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt40913)) :::
    (forever (pass_no Eqv_v2.TM202.eqv (neg IndBGAS_Part01.nonhalt133))) :::
    (forever (neg RRBAv4.tm1691)) :::
    (forever (neg FractalType0.TM51.nonhalt)) :::
    (forever (neg FractalType0.TM50.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2291.eqv) (pass_no EqvJoin04.TM4686.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt19)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3826.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3851.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4579.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4831.eqv) (neg SBCv1_6x2_solved.nonhalt339))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3827.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4832.eqv) (neg SBCv1_6x2_solved.nonhalt339))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt139)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3828.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))))))))))) :::
    (forever (neg FractalType0.TM38.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM582.eqv (neg FractalType0.TM39.nonhalt))) :::
    (forever (neg FractalType0.TM39.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM129.eqv (pass_no EqvJoin02.TM1590.eqv (neg CPS_LRU_v3.nonhalt49224)))) :::
    (forever (pass_no EqvJoin01.TM130.eqv (neg CPS_LRU_v3.nonhalt49224))) :::
    (forever (pass_no EqvJoin02.TM2565.eqv (neg CPS_LRU_v3.nonhalt49224))) :::
    (one (pass Eqv_v4.TM17.eqv (pass (@iff_sym _ _ Eqv_v3.TM543.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2575.eqv) (pass Eqv_v3.TM621.eqv (pass Eqv.TM70.eqv (root k12203)))))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10739)) :::
    k5961 :::
    (one (pass Eqv_v3.TM422.eqv (root k5963)) eq_refl) :::
    k5963 :::
    (forever (neg CPS_LRU_v4.nonhalt66419)) :::
    (forever (neg M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.TM1.nonhalt)) :::
    (forever (neg SBCv2.nonhalt8)) :::
    (forever (neg CPS_LRU_v4.nonhalt63218)) :::
    (forever (pass_no EqvJoin02.TM2566.eqv (neg TCv1_Part01.tm160))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76778)) :::
    (forever (neg IndBECv1.Eat2Digit.nonhalt4)) :::
    (forever (neg IndBECv1.Eat2Digit.nonhalt2)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76795)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76335)) :::
    (forever (neg NG_v1_Part02.nonhalt13004)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1588)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76209)) :::
    (forever (neg BECv3.ShiftDigit.nonhalt2)) :::
    (forever (neg RWL_mod_v4.nonhalt72818)) :::
    (forever (pass_no EqvJoin02.TM2567.eqv (neg IndBECv1.Eat2Digit.nonhalt4))) :::
    (forever (pass_no EqvJoin02.TM2568.eqv (neg IndBECv1.Eat2Digit.nonhalt2))) :::
    (forever (pass_no EqvJoin04.TM5117.eqv (neg RWL_mod_v4.nonhalt72818))) :::
    (forever (pass_no EqvJoin04.TM5084.eqv (neg CTLv2_Tail.nonhalt624))) :::
    (forever (neg RRBAv4.tm942)) :::
    (forever (neg RWL_mod_v2.nonhalt32908)) :::
    (forever (pass_no EqvJoin03.TM3983.eqv (neg NG_v1_Part02.nonhalt12557))) :::
    (forever (neg SOC_3_3_v1.tm12)) :::
    (forever (pass_no EqvJoin02.TM1916.eqv (pass_no EqvJoin02.TM1945.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3671.eqv) (neg SBCv1_6x2_solved.nonhalt130))))) :::
    (forever (pass_no EqvJoin02.TM2569.eqv (neg SOC_2_4_v4.TM225.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1254.eqv (neg Loop4v1.TM22.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2570.eqv (pass_no Eqv_v2.TM1254.eqv (neg Loop4v1.TM22.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1637.eqv) (pass_no EqvJoin01.TM1324.eqv (neg Indv3_Part03.nonhalt912)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm566)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM481.eqv (neg M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.nonhalt))) :::
    (forever (neg RRBAv4.tm864)) ::: nilC).
Qed.

Lemma part066
    (k6025 : Known (TM_from_str (List.nth 30 block066 "")))
    (k6038 : Known (TM_from_str (List.nth 43 block066 ""))) : Covers (List.map TM_from_str block066).
Proof.
  exact (
    (one (pass EqvJoin02.TM2574.eqv (at_slot (slot RWLAccHaltv3_Part04.tm721))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3984.eqv (neg NG_v1_Part01.nonhalt11588))) :::
    (forever (pass_no EqvJoin04.TM5199.eqv (neg CTLv2_Part08.nonhalt454))) :::
    (forever (pass_no Eqv_v2.TM568.eqv (pass_no EqvJoin03.TM3023.eqv (pass_no Eqv_v2.TM1004.eqv (pass_no EqvJoin02.TM1671.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt))))))) :::
    (forever (pass_no Eqv_v2.TM980.eqv (neg Loop4v1.TM32.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM429.eqv) (pass_no EqvJoin03.TM4135.eqv (pass_no Eqv_v2.TM618.eqv (neg Loop4v1.TM32.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1691.eqv (neg Loop4v1.TM26.nonhalt))) :::
    (forever (neg Loop4v1.TM6.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1898.eqv (pass_no EqvJoin03.TM3024.eqv (pass_no Eqv_v2.TM1004.eqv (pass_no EqvJoin02.TM1671.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt))))))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1390)) eq_refl) :::
    (forever (neg Loop4v1.TM14.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM185.eqv (neg Loop4v1.TM33.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4859.eqv (neg Loop4v1.TM14.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM66.eqv (neg Loop4v1.TM12.nonhalt))) :::
    (one (pass Eqv_RegularPairs.TM103.eqv (pass Eqv_WordPairs.TM80.eqv (pos Halt_1RB1LB_1RC0RD.halt))) eq_refl) :::
    (forever (neg CTLv1.nonhalt38586)) :::
    (forever (neg SOC_2_4_v4.TM227.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2618.eqv (neg Loop3v2.TM42.nonhalt))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm100)) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm85)) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm97)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76834)) :::
    (forever (pass_no EqvJoin01.TM1341.eqv (neg Indv3_Part03.nonhalt882))) :::
    (forever (pass_no EqvJoin01.TM1388.eqv (neg Indv3_Part03.nonhalt690))) :::
    (one (pass EqvJoin02.TM2575.eqv (at_slot (slot RRBAHaltv1_Short.tm100))) eq_refl) :::
    (one (pass EqvJoin02.TM1635.eqv (at_slot (slot RRBAHaltv1_Short.tm85))) eq_refl) :::
    (forever (neg RRBAv4.tm1008)) :::
    (forever (neg RRBAv10.tm158)) :::
    (forever (neg NG_v1_Part02.nonhalt12779)) :::
    (forever (pass_no Eqv_v3.TM566.eqv (pass_no Eqv_v2.TM2618.eqv (neg Loop3v2.TM42.nonhalt)))) :::
    k6025 :::
    (forever (neg FARv3.nonhalt132)) :::
    (forever (neg CSv1.TM48.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3985.eqv (neg CSv1.TM48.nonhalt))) :::
    (forever (neg CSv1.TM22.nonhalt)) :::
    (forever (neg SBCv6.TM10.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm765)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1755.eqv (neg SOC_3_3_v3.TM107.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM599.eqv (pass_no Eqv_v2.TM1755.eqv (neg SOC_3_3_v3.TM107.nonhalt)))) :::
    (forever (neg NG_v1_Part02.nonhalt12756)) :::
    (forever (neg NG_v1_Part01.nonhalt11621)) :::
    (forever (neg RRBAv5.tm63)) :::
    (forever (neg RRBAv5.tm167)) :::
    k6038 :::
    (one (pass EqvJoin02.TM1908.eqv (pass EqvJoin02.TM1930.eqv (at_slot (slot RWLAccHaltv2_First.tm74)))) eq_refl) :::
    (forever (neg PR_BellLike.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM930.eqv (neg NG_v1_Part01.nonhalt10120))) :::
    (forever (neg CTLv1.nonhalt21893)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm650)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2242.eqv (neg M_1RB1RE_1LC1LE_1LD1LC_1RB0LD_1RF0RB_HHH0RA.nonhalt))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2576.eqv) (at_slot (slot RWLAccHaltv3_Part04.tm739))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1692)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm739)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM743.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2576.eqv) (at_slot (slot RWLAccHaltv3_Part04.tm739)))) eq_refl) ::: nilC).
Qed.

Lemma part065
    (k6060 : Known (TM_from_str (List.nth 11 block065 "")))
    (k6079 : Known (TM_from_str (List.nth 30 block065 ""))) : Covers (List.map TM_from_str block065).
Proof.
  exact (
    (forever (neg Loop4Mono.TM47.nonhalt)) :::
    (forever (neg Indv3_Part03.nonhalt729)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2249.eqv) (neg SBCv1_6x2_solved.nonhalt62))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM552.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3826.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))))) :::
    (forever (pass_no Eqv_v2.TM1472.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3827.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2273.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4677.eqv) (neg SBCv1_6x2_solved.nonhalt62)))) :::
    (forever (pass_no Eqv_v2.TM1669.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3828.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1579.eqv) (pass_no Eqv_v2.TM1131.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2250.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM150.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4580.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1572.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3831.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5009.eqv) (pass_no Eqv_v2.TM2180.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))))))))))) :::
    (forever (pass_no Eqv_v2.TM1179.eqv (neg SBCv2_6x2_solved.nonhalt139))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt215)) :::
    (forever (pass_no EqvJoin02.TM2577.eqv (neg RWL_mod_v5_Part03.nonhalt76812))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76380)) :::
    k6060 :::
    (forever (neg CTLv1.nonhalt17542)) :::
    (one (pos CubicCapHalt_halt24.halt28) eq_refl) :::
    (forever (neg BGASv2.TM20.nonhalt)) :::
    (forever (neg BGASv2.TM8.nonhalt)) :::
    (forever (neg CTLv1.nonhalt21714)) :::
    (forever (neg CTLv1.nonhalt24505)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4403.eqv) (neg RWL_mod_v4.nonhalt73271))) :::
    (forever (neg Indv3_Part01.nonhalt122)) :::
    (forever (neg NG_v1_Part02.nonhalt12750)) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM965.eqv) (pass EqvJoin01.TM528.eqv (at_slot (slot RWLAccHaltv1.tm1601)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM966.eqv) (pass EqvJoin03.TM3613.eqv (pass EqvJoin01.TM528.eqv (at_slot (slot RWLAccHaltv1.tm1601))))) eq_refl) :::
    (one (pass EqvJoin02.TM2578.eqv (at_slot (slot RWLAccHaltv1.tm2243))) eq_refl) :::
    (one (pass EqvJoin01.TM131.eqv (pass EqvJoin02.TM2578.eqv (at_slot (slot RWLAccHaltv1.tm2243)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM132.eqv (neg NG_v1_Part02.nonhalt12988))) :::
    (forever (neg NG_v1_Part01.nonhalt11946)) :::
    (forever (neg NG_v1_Part03.nonhalt13514)) :::
    (forever (neg SOCSS.TM16.nonhalt)) :::
    (forever (neg CTLv1.nonhalt24396)) :::
    k6079 :::
    (forever (pass_no EqvJoin01.TM1024.eqv (neg Indv5_Part01.nonhalt6))) :::
    (forever (neg SOC_2_4_v3.TM195.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm33)) eq_refl) :::
    (forever (neg FIBv3.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm741)) eq_refl) ::: nilC).
Qed.

Lemma part064 : Covers (List.map TM_from_str block064).
Proof.
  exact (
    (forever (neg CTLv1.nonhalt18630)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm43.tm43)) eq_refl) :::
    (one (pass EqvJoin03.TM3986.eqv (pos CubicCupHalt_halt1.halt35)) eq_refl) :::
    (forever (neg FractalType3.TM6.nonhalt)) :::
    (forever (neg Indv4_Part02.nonhalt42)) :::
    (forever (neg Indv4_Part01.nonhalt5)) :::
    (forever (pass_no EqvJoin02.TM2580.eqv (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2581.eqv) (pass_no EqvJoin02.TM2580.eqv (neg SOCv2_6x2_solved.nonhalt13)))) :::
    (forever (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))) :::
    (forever (pass_no Eqv_v2.TM1753.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1728.eqv) (pass_no Eqv_v2.TM380.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2581.eqv) (pass_no EqvJoin02.TM2580.eqv (neg SOCv2_6x2_solved.nonhalt13))))))) :::
    (forever (pass_no EqvJoin02.TM1636.eqv (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no EqvJoin02.TM2599.eqv (pass_no Eqv_v2.TM1683.eqv (neg CTLv2_Tail.nonhalt615)))) :::
    (forever (neg HLv1_native.nonhalt11)) :::
    (forever (neg SOC_2_3_v4.TM174.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2083.eqv (neg SOC_2_3_v3.TM147.nonhalt))) :::
    (forever (neg TranslatedBellv4.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2600.eqv (neg CTLv1.nonhalt18491))) :::
    (forever (pass_no Eqv_v2.TM2562.eqv (neg SOBCv2.TM6.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2147.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2148.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2149.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))))) :::
    (forever (pass_no EqvJoin01.TM1324.eqv (neg Indv3_Part03.nonhalt912))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2150.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2151.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))))) :::
    (forever (pass_no Eqv_v2.TM1812.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM690.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5016.eqv) (neg SBCv2.nonhalt12))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))) :::
    (one (pass EqvJoin01.TM133.eqv (at_slot (slot RWLAccHaltv3_Part02.tm566))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2571.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm566))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11935)) :::
    (forever (pass_no Eqv_v2.TM865.eqv (pass_no EqvJoin03.TM3023.eqv (pass_no Eqv_v2.TM1004.eqv (pass_no EqvJoin02.TM1671.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt))))))) :::
    (forever (neg Loop4v1.TM7.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3987.eqv (neg CTLv1.nonhalt22854))) :::
    (forever (pass_no EqvJoin03.TM3988.eqv (neg CTLv1.nonhalt22854))) :::
    (forever (pass_no EqvJoin02.TM2601.eqv (pass_no EqvJoin04.TM4668.eqv (neg CTLv1.nonhalt22854)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75882)) :::
    (forever (neg CTLv1.nonhalt36818)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3806.eqv) (pass_no EqvJoin04.TM4680.eqv (neg SBCv1_6x2_solved.nonhalt130)))) :::
    (forever (neg CTLv1.nonhalt23111)) :::
    (forever (pass_no EqvJoin01.TM931.eqv (neg RWL_mod_v5_Part03.nonhalt76971))) :::
    (forever (neg CPS_LRU_v4.nonhalt63632)) :::
    (forever (pass_no EqvJoin02.TM1905.eqv (neg RWL_mod_v5_Part04.nonhalt77272))) ::: nilC).
Qed.
