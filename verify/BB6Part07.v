From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import S2Expanded BB6Increment.
From BusyCoq Require BB164 BC BCv2 BECv10 BECv1_6x2_solved BECv3.
From BusyCoq Require BECv4 BECv8 BGASv2 BLECv1 BLECv3x BMO9.
From BusyCoq Require BTCv3 Bouncer_v1 CCA3 CCA9 CGASv1 CPS_LRU_v1.
From BusyCoq Require CPS_LRU_v3 CPS_LRU_v4 CSv1 CTLCertv1 CTLv1 CTLv2_Part01.
From BusyCoq Require CTLv2_Part02 CTLv2_Part03 CTLv2_Part08 CTLv2_Part09 CTLv2_Part10_nonhalt585 CTLv2_Tail.
From BusyCoq Require CounterClass1.CounterClass1 CounterClass2v3 CounterClass3v1 CounterCmp_v1 CounterFinned CubicCapHalt_halt24.
From BusyCoq Require CubicCupHaltFast CubicCupHalt_halt1 CubicCupHalt_halt25 CubicCupHalt_halt26 CubicMachines_v2 CubicMess_v2_Short.
From BusyCoq Require CubicMess_v2_TM4a Eqv EqvJoin01 EqvJoin02 EqvJoin03 EqvJoin04.
From BusyCoq Require Eqv_CSv1 Eqv_Misc Eqv_Misc_v2 Eqv_RegularPairs Eqv_WordPairs Eqv_v2.
From BusyCoq Require Eqv_v3 Eqv_v4 FARv1_Part01 FARv1_Part02 FARv1_Part03_nonhalt139 FARv1_Part04_nonhalt154.
From BusyCoq Require FARv2 FARv3 FARv4 FIB FIBv2 Fast13.
From BusyCoq Require FractalInv FractalMisc FractalType0 FractalType1v1_6x2_solved FractalType1v2 FractalType1v3.
From BusyCoq Require FractalType1v5 FractalType3 FractalType4 FractalType5v2 FractalType5v3 FractalType6.
From BusyCoq Require FractalType7 FractalType7v2 FractalType7v3 FractalType7v4 HLv1_native HLv2_Part01.
From BusyCoq Require HLv2_Part02 Halt_1RB1LB_1RC0RD IndBECv1 IndBGAS_Part01 IndBGAS_Part02 IndHaltv2.
From BusyCoq Require IndSBCv1 Indv1 Indv3_Part01 Indv3_Part02 Indv3_Part03 Indv3_Part04.
From BusyCoq Require Indv3_Part05 Indv4_Part02 Indv4_Part03 Indv5_Part01 Indv6 Indv7.
From BusyCoq Require InfiniteRect_v2 LMv2 Long56 LongAccHaltv1_Part01_tm1 LongAccHaltv1_Part01_tm15_tm15 LongAccv1_Part01_tm1.
From BusyCoq Require LongAccv1_Part02_tm25 LongAccv1_Part02_tm28_tm28 LongAccv1_Part02_tm30 LongAccv1_Short LongLoopv1 LongLoopv2.
From BusyCoq Require LongLoopv3_TM1 LongLoopv3_TM16_TM16 Loop3v2 Loop4Mono Loop4SSv1 Loop4v1.
From BusyCoq Require Loop4v2 Loop4v4 M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH M_1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LDHHH M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.
From BusyCoq Require M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA M_1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LAHHH M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.
From BusyCoq Require M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF NG_v1_Part01 NG_v1_Part02 NG_v1_Part03.
From BusyCoq Require Others_v1 Others_v4 PR115_119Dispatch PR143_145BEC PR70Mapped PR_BellLike.
From BusyCoq Require PR_ChaoticBell4 PR_LongTranslatedCycler_Siblings PR_SOBCv10 PR_SOBL PR_SOMDC23Halt PR_Sk1Class1.
From BusyCoq Require PR_TranslatedCounter RRBAHaltv1_Part03_tm41 RRBAHaltv1_Part03_tm62 RRBAHaltv1_Short RRBAv1_Part01 RRBAv1_Part02.
From BusyCoq Require RRBAv3 RRBAv4 RRBAv9 RWLAccHaltv1 RWLAccHaltv2_First RWLAccHaltv2_Last.
From BusyCoq Require RWLAccHaltv3_Part01 RWLAccHaltv3_Part02 RWLAccHaltv3_Part03 RWLAccHaltv3_Part04 RWLAccHaltv3_Part05 RWLAccHaltv3_Part07.
From BusyCoq Require RWLAccHaltv4_Part01 RWLAccHaltv4_Part02 RWLAccHaltv5 RWLAccHaltv6 RWLAccHaltv7_Part01_tm3 RWLAccHaltv7_Part01_tm9_tm20.
From BusyCoq Require RWLAccHaltv7_Part02_tm34 RWLAccHaltv8_Part01_tm5_tm6 RWLAccHaltv9_Part02_tm26 RWLAccHaltv9_Part02_tm39 RWLAccHaltv9_Short RWLAcc_v2_Part01.
From BusyCoq Require RWL_mod_v2 RWL_mod_v3 RWL_mod_v4 RWL_mod_v5_First RWL_mod_v5_Part03 RWL_mod_v5_Part04.
From BusyCoq Require RWL_mod_v5_Part05 SBCv1_6x2_solved SBCv2 SBCv2_6x2_solved SBCv3 SBCv4.
From BusyCoq Require SBCv6 SBCv6a SBCv6a2 SBCv7 SBCv8 SOBC157.
From BusyCoq Require SOBCv10 SOBCv13 SOBCv3 SOBCv5 SOBCv8 SOBCv9.
From BusyCoq Require SOC199 SOC23_Halt165 SOC43_Halt13 SOC8910 SOCMisc SOCSS.
From BusyCoq Require SOCSSv3 SOC_2_3_v1 SOC_2_3_v2 SOC_2_3_v3 SOC_2_3_v4 SOC_2_3_v5.
From BusyCoq Require SOC_2_4_v3 SOC_2_4_v4 SOC_2_4_v5 SOC_2_4_v6 SOC_2_4_v7 SOC_2_4_v8.
From BusyCoq Require SOC_2_5_v1_First SOC_2_5_v2 SOC_3_3_v1 SOC_3_3_v2 SOC_3_3_v3 SOC_3_3_v4.
From BusyCoq Require SOC_3_3_v5 SOC_3_4_v1 SOC_3_6_v1 SOC_4_3_v1 SOC_4_4 SOC_Long49b.
From BusyCoq Require SOCv1_6x2_solved SOCv2_6x2_solved SOMDC_Class1 SOMDCv10 SOMDCv3 SOMDCv7.
From BusyCoq Require Sk17 Sk1Class1_M5_Binary_early0 Sk1Class1_M5_Binary_entry99 Sk1Machines_v2 Sk1_106 Skelet1_v2.
From BusyCoq Require SqrtSk17Like TCv1_Part01 TCv2_Part02 TCv2_Part05 TCv2_Part07 TCv2_Part09.
From BusyCoq Require TCv2_Part10 Tern33 TetraBell UBRRBAHaltv1 UBRRBAHaltv2.

Local Infix ":::" := S2Core.add (at level 60, right associativity).

Lemma part015
    (k14482 : Known (TM_from_str (List.nth 72 block015 "")))
    (k14478 : Known (TM_from_str (List.nth 68 block015 ""))) : Covers (List.map TM_from_str block015).
Proof.
  exact (
    (one (pass Eqv_v2.TM762.eqv (pass (@iff_sym _ _ EqvJoin04.TM4492.eqv) (pass (@iff_sym _ _ Eqv_v2.TM319.eqv) (pass EqvJoin03.TM2882.eqv (at_slot (slot RWLAccHaltv2_First.tm46)))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1148.eqv (neg RWL_mod_v5_First.nonhalt75911))) :::
    (forever (neg CTLv1.nonhalt16910)) :::
    (one (at_slot (slot RWLAccHaltv9_Short.tm29)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM802.eqv (neg TCv1_Part01.tm78))) :::
    (one (pass EqvJoin04.TM5181.eqv (at_slot (slot RWLAccHaltv1.tm2839))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt73249)) :::
    (forever (pass_no EqvJoin04.TM4384.eqv (neg RWL_mod_v4.nonhalt73249))) :::
    (one (pass EqvJoin02.TM1845.eqv (pass EqvJoin04.TM5181.eqv (at_slot (slot RWLAccHaltv1.tm2839)))) eq_refl) :::
    (one (pass EqvJoin03.TM3400.eqv (pass EqvJoin04.TM5181.eqv (at_slot (slot RWLAccHaltv1.tm2839)))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11670)) :::
    (forever (pass_no EqvJoin04.TM4385.eqv (neg RWL_mod_v4.nonhalt73249))) :::
    (forever (neg NG_v1_Part01.nonhalt12174)) :::
    (forever (neg RWL_mod_v4.nonhalt73391)) :::
    (forever (pass_no EqvJoin03.TM3401.eqv (neg RWL_mod_v4.nonhalt73391))) :::
    (forever (neg NG_v1_Part01.nonhalt9806)) :::
    (forever (pass_no EqvJoin02.TM1846.eqv (neg RWL_mod_v4.nonhalt73249))) :::
    (forever (pass_no EqvJoin02.TM1847.eqv (pass_no EqvJoin04.TM4384.eqv (neg RWL_mod_v4.nonhalt73249)))) :::
    (forever (neg FractalType0.TM11.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt9629)) :::
    (forever (neg RWL_mod_v4.nonhalt73896)) :::
    (forever (pass_no EqvJoin03.TM3402.eqv (neg RWL_mod_v4.nonhalt73896))) :::
    (forever (pass_no EqvJoin01.TM1364.eqv (neg CPS_LRU_v4.nonhalt67901))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3403.eqv) (neg FractalType0.TM24.nonhalt))) :::
    (forever (neg FractalType0.TM24.nonhalt)) :::
    (forever (neg SOCSS.TM8.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5002.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3403.eqv) (neg FractalType0.TM24.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2305.eqv) (pass_no EqvJoin04.TM5002.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3403.eqv) (neg FractalType0.TM24.nonhalt))))) :::
    (forever (neg RWL_mod_v4.nonhalt75552)) :::
    (forever (pass_no EqvJoin03.TM3404.eqv (neg RWL_mod_v4.nonhalt75552))) :::
    (forever (pass_no EqvJoin03.TM3405.eqv (neg RWL_mod_v4.nonhalt75552))) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm722)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76192)) :::
    (forever (neg NG_v1_Part02.nonhalt13153)) :::
    (forever (neg NG_v1_Part01.nonhalt12029)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4631.eqv) (neg CTLv2_Part09.nonhalt533))) :::
    (forever (neg NG_v1_Part01.nonhalt11626)) :::
    (forever (pass_no EqvJoin04.TM4930.eqv (neg NG_v1_Part01.nonhalt11626))) :::
    (forever (pass_no EqvJoin04.TM4386.eqv (neg NG_v1_Part01.nonhalt11626))) :::
    (forever (neg CPS_LRU_v4.nonhalt68422)) :::
    (forever (pass_no EqvJoin03.TM3406.eqv (neg CPS_LRU_v4.nonhalt68422))) :::
    (forever (neg BC.TM5.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1340.eqv (neg RWL_mod_v4.nonhalt68267))) :::
    (forever (pass_no EqvJoin04.TM5176.eqv (neg CounterFinned.TM8.nonhalt))) :::
    (forever (neg M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.nonhalt)) :::
    (forever (neg CTLv1.nonhalt11082)) :::
    (forever (neg CPS_LRU_v3.nonhalt49471)) :::
    (forever (neg CPS_LRU_v4.nonhalt67351)) :::
    (forever (neg RWL_mod_v4.nonhalt69012)) :::
    (forever (neg CPS_LRU_v3.nonhalt47111)) :::
    (forever (neg RWL_mod_v4.nonhalt69184)) :::
    (forever (neg CPS_LRU_v3.nonhalt47453)) :::
    (forever (neg RWL_mod_v4.nonhalt68242)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2602.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3403.eqv) (neg FractalType0.TM24.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM140.eqv (neg FractalType0.TM24.nonhalt))) :::
    (forever (neg CPS_LRU_v4.nonhalt68455)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76103)) :::
    (forever (pass_no EqvJoin03.TM3407.eqv (neg RWL_mod_v5_First.nonhalt76103))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75962)) :::
    (forever (neg NG_v1_Part03.nonhalt13591)) :::
    (one (pass Eqv_v2.TM826.eqv (at_slot (slot UBRRBAHaltv1.tm12))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm557)) eq_refl) :::
    (one (pass Eqv_v3.TM21.eqv (root k14482)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM51.eqv (pass_no Eqv_v3.TM52.eqv (neg SOMDC_Class1.TM49.nonhalt)))) :::
    (forever (neg SOMDC_Class1.TM49.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt7375)) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt147)) :::
    (forever (neg CTLv2_Part09.nonhalt552)) :::
    k14478 :::
    (forever (neg InfiniteRect_v2.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM155.eqv (neg LongAccv1_Part02_tm28_tm28.tm28))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77184)) :::
    k14482 :::
    (forever (pass_no EqvJoin01.TM1354.eqv (neg CPS_LRU_v3.nonhalt49332))) :::
    (forever (pass_no EqvJoin01.TM1353.eqv (neg CPS_LRU_v3.nonhalt46838))) :::
    (forever (neg RRBAv1_Part01.tm91)) :::
    (forever (pass_no Eqv_v2.TM2118.eqv (neg IndSBCv1.nonhalt27))) :::
    (one (pass EqvJoin04.TM4791.eqv (at_slot (slot RWLAccHaltv3_Part01.tm12))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3408.eqv (neg NG_v1_Part01.nonhalt7375))) :::
    (forever (neg NG_v1_Part01.nonhalt11532)) :::
    (forever (pass_no EqvJoin03.TM3409.eqv (neg RWL_mod_v5_First.nonhalt76103))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm16)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1613)) eq_refl) :::
    (forever (neg M_1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LDHHH.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12990)) ::: nilC).
Qed.

Lemma part014
    (k6461 : Known (TM_from_str (List.nth 160 block061 "")))
    (k14528 : Known (TM_from_str (List.nth 33 block014 "")))
    (k5036 : Known (TM_from_str (List.nth 29 block076 "")))
    (k13219 : Known (TM_from_str (List.nth 234 block021 "")))
    (k14616 : Known (TM_from_str (List.nth 121 block014 "")))
    (k14617 : Known (TM_from_str (List.nth 122 block014 ""))) : Covers (List.map TM_from_str block014).
Proof.
  exact (
    (forever (neg FractalType1v5.TM9.nonhalt)) :::
    (one (pass Eqv_v2.TM1686.eqv (pass (@iff_sym _ _ Eqv_v2.TM128.eqv) (pass Eqv_v3.TM584.eqv (pos CSv1.TM22H.halt)))) eq_refl) :::
    (one (pass Eqv_v2.TM2594.eqv (pos CSv1.TM22H.halt)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM679.eqv (neg RWL_mod_v5_Part04.nonhalt77186))) :::
    (forever (neg RWL_mod_v4.nonhalt75430)) :::
    (forever (pass_no Eqv_v2.TM930.eqv (neg IndSBCv1.nonhalt37))) :::
    (forever (neg NG_v1_Part02.nonhalt13033)) :::
    (one (pass Eqv_v2.TM1305.eqv (root k6461)) eq_refl) :::
    (forever (neg Loop4Mono.TM42.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13604)) :::
    (forever (pass_no Eqv_Misc.TM28.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM148.eqv) (pass_no (@iff_sym _ _ Eqv_Misc.TM26.eqv) (pass_no Eqv_Misc.TM27.eqv (pass_no Eqv_v3.TM104.eqv (neg SOC_Long49b.SOC20.nonhalt))))))) :::
    (one (pos SOBCv5.TM61.halt) eq_refl) :::
    (one (pos SOBCv8.TM10.halt) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt8)) :::
    (one (pos SOBCv8.TM11.halt) eq_refl) :::
    (forever (neg CTLv1.nonhalt24342)) :::
    (forever (neg CTLv1.nonhalt12118)) :::
    (forever (neg TCv1_Part01.tm225)) :::
    (forever (neg NG_v1_Part03.nonhalt13639)) :::
    (forever (neg NG_v1_Part03.nonhalt13576)) :::
    (forever (pass_no EqvJoin01.TM954.eqv (neg CTLv1.nonhalt12236))) :::
    (forever (neg CTLv1.nonhalt18305)) :::
    (forever (neg SBCv3.TM121.nonhalt)) :::
    (forever (neg SBCv3.TM123.nonhalt)) :::
    (forever (neg IndBGAS_Part02.nonhalt18)) :::
    (forever (pass_no EqvJoin01.TM1051.eqv (neg FARv3.nonhalt192))) :::
    (forever (pass_no EqvJoin03.TM3410.eqv (pass_no EqvJoin01.TM1051.eqv (neg FARv3.nonhalt192)))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt19)) :::
    (forever (neg NG_v1_Part01.nonhalt11323)) :::
    (forever (neg TCv1_Part01.tm331)) :::
    (forever (pass_no EqvJoin04.TM4792.eqv (neg TCv1_Part01.tm331))) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm199)) eq_refl) :::
    (forever (neg FARv4.nonhalt69)) :::
    k14528 :::
    (forever (neg M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.TM2.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76880)) :::
    (forever (neg SBCv8.TM19.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm178)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68234)) :::
    (forever (pass_no EqvJoin03.TM3411.eqv (pass_no EqvJoin01.TM491.eqv (neg NG_v1_Part01.nonhalt9713)))) :::
    (forever (pass_no EqvJoin03.TM3412.eqv (pass_no EqvJoin01.TM491.eqv (neg NG_v1_Part01.nonhalt9713)))) :::
    (forever (neg FARv1_Part02.nonhalt134)) :::
    (one (pass Eqv_v2.TM693.eqv (root k5036)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt63833)) :::
    (forever (pass_no EqvJoin01.TM1058.eqv (neg NG_v1_Part01.nonhalt11757))) :::
    (forever (neg CTLv1.nonhalt24456)) :::
    (forever (pass_no EqvJoin03.TM3413.eqv (neg RWL_mod_v5_Part04.nonhalt77181))) :::
    (forever (neg Indv3_Part01.nonhalt37)) :::
    (forever (pass_no EqvJoin03.TM3414.eqv (neg Indv3_Part01.nonhalt37))) :::
    (forever (pass_no EqvJoin03.TM3415.eqv (neg RWL_mod_v5_Part04.nonhalt77249))) :::
    (forever (pass_no EqvJoin03.TM3416.eqv (neg RWL_mod_v5_Part04.nonhalt77249))) :::
    (forever (pass_no EqvJoin01.TM1191.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2480.eqv) (pass_no EqvJoin02.TM2479.eqv (neg CTLv2_Part01.nonhalt2))))) :::
    (forever (pass_no EqvJoin01.TM1192.eqv (neg CTLv2_Part01.nonhalt2))) :::
    (forever (pass_no EqvJoin01.TM1195.eqv (pass_no EqvJoin02.TM2479.eqv (neg CTLv2_Part01.nonhalt2)))) :::
    (forever (neg NG_v1_Part01.nonhalt9478)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4407.eqv) (pass_no EqvJoin04.TM4406.eqv (neg NG_v1_Part01.nonhalt9478)))) :::
    (forever (pass_no EqvJoin01.TM1249.eqv (pass_no EqvJoin02.TM2476.eqv (neg CTLv1.nonhalt36481)))) :::
    (forever (neg RWL_mod_v4.nonhalt74747)) :::
    (one (pass Eqv_v2.TM1853.eqv (at_slot (slot RRBAHaltv1_Short.tm55))) eq_refl) :::
    (one (pass EqvJoin04.TM4388.eqv (at_slot (slot RWLAccHaltv3_Part02.tm606))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3417.eqv (neg CTLv1.nonhalt34914))) :::
    (forever (pass_no EqvJoin03.TM3418.eqv (neg CTLv1.nonhalt34914))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4793.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5138.eqv) (neg SOCv2_6x2_solved.nonhalt87))) :::
    (forever (pass_no EqvJoin04.TM4958.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))) :::
    (forever (pass_no EqvJoin03.TM3419.eqv (pass_no EqvJoin04.TM4958.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))))) :::
    (forever (pass_no EqvJoin04.TM5055.eqv (pass_no Eqv_v2.TM1631.eqv (pass_no EqvJoin04.TM5128.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))))))) :::
    (one (pass EqvJoin04.TM4389.eqv (at_slot (slot RWLAccHaltv3_Part02.tm606))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13410)) :::
    (forever (neg CTLv1.nonhalt11381)) :::
    (forever (neg TCv2_Part10.tm58)) :::
    (forever (neg RWL_mod_v2.nonhalt34239)) :::
    (forever (neg CPS_LRU_v4.nonhalt67546)) :::
    (forever (neg SOMDCv3.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4390.eqv (neg NG_v1_Part01.nonhalt11333))) :::
    (forever (neg NG_v1_Part01.nonhalt11971)) :::
    (forever (pass_no EqvJoin03.TM3420.eqv (neg NG_v1_Part01.nonhalt11971))) :::
    (forever (neg SOC_3_3_v5.TM112.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm277)) eq_refl) :::
    (forever (neg Indv3_Part03.nonhalt868)) :::
    (forever (pass_no Eqv_v2.TM2549.eqv (neg TCv2_Part09.tm56))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5061.eqv) (neg SOCv2_6x2_solved.nonhalt111))) :::
    (one (at_slot (slot RWLAccHaltv9_Part02_tm26.tm26)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1073.eqv (pass_no EqvJoin02.TM2456.eqv (neg RWL_mod_v5_First.nonhalt76651)))) :::
    (one (pass EqvJoin04.TM4391.eqv (at_slot (slot RWLAccHaltv3_Part02.tm606))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4392.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5061.eqv) (neg SOCv2_6x2_solved.nonhalt111)))) :::
    (forever (neg CPS_LRU_v3.nonhalt45760)) :::
    (one (pass Eqv_v2.TM729.eqv (root k13219)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt63615)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76296)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm7)) eq_refl) :::
    (one (pass EqvJoin01.TM915.eqv (pass EqvJoin02.TM2531.eqv (pass (@iff_sym _ _ EqvJoin02.TM2530.eqv) (pass EqvJoin01.TM892.eqv (at_slot (slot RWLAccHaltv1.tm258)))))) eq_refl) :::
    (one (pass EqvJoin01.TM916.eqv (pass EqvJoin02.TM2523.eqv (pass (@iff_sym _ _ EqvJoin02.TM2530.eqv) (pass EqvJoin01.TM892.eqv (at_slot (slot RWLAccHaltv1.tm258)))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1911)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76998)) :::
    (forever (neg CPS_LRU_v4.nonhalt62514)) :::
    (one (at_slot (slot RWLAccHaltv1.tm648)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm589)) eq_refl) :::
    (forever (neg CTLv1.nonhalt22016)) :::
    (forever (pass_no EqvJoin01.TM1384.eqv (neg CTLv2_Part01.nonhalt11))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76045)) :::
    (forever (pass_no EqvJoin01.TM1244.eqv (neg Indv5_Part01.nonhalt25))) :::
    (forever (neg SBCv6a.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1345.eqv (neg NG_v1_Part02.nonhalt12770))) :::
    (forever (neg FARv3.nonhalt170)) :::
    (forever (neg RRBAv1_Part02.tm150)) :::
    (forever (pass_no EqvJoin04.TM4393.eqv (neg RRBAv1_Part01.tm134))) :::
    (forever (pass_no Eqv.TM1.eqv (neg LongLoopv2.TM4.nonhalt))) :::
    (forever (neg IndSBCv1.nonhalt96)) :::
    (forever (pass_no EqvJoin04.TM4794.eqv (neg IndSBCv1.nonhalt96))) :::
    (one (pass Eqv_v2.TM2351.eqv (at_slot (slot RWLAccHaltv9_Part02_tm39.tm39))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1052.eqv (neg RWL_mod_v5_First.nonhalt76651))) :::
    (forever (pass_no EqvJoin01.TM1074.eqv (pass_no EqvJoin02.TM2385.eqv (neg RWL_mod_v5_First.nonhalt76651)))) :::
    (forever (neg RRBAv1_Part01.tm76)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm53)) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm56)) eq_refl) :::
    (forever (neg RRBAv1_Part02.tm151)) :::
    (forever (pass_no Eqv_v3.TM138.eqv (neg LongLoopv2.TM4.nonhalt))) :::
    (forever (neg LongLoopv2.TM5.nonhalt)) :::
    (forever (neg LongLoopv2.TM4.nonhalt)) :::
    k14616 :::
    k14617 :::
    (forever (neg FractalMisc.TM6.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt69692)) :::
    (forever (pass_no EqvJoin02.TM1848.eqv (neg RWL_mod_v4.nonhalt69692))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4610.eqv) (pass_no EqvJoin03.TM3421.eqv (neg RWL_mod_v4.nonhalt69692)))) :::
    (forever (pass_no EqvJoin03.TM3421.eqv (neg RWL_mod_v4.nonhalt69692))) :::
    (forever (neg CTLv1.nonhalt24430)) :::
    (forever (neg RWL_mod_v4.nonhalt74769)) :::
    (forever (neg CTLv2_Tail.nonhalt629)) :::
    (forever (pass_no Eqv_v3.TM19.eqv (neg Long56.TM2.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM786.eqv (neg Long56.TM2.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm22)) eq_refl) :::
    (one (pass EqvJoin03.TM3422.eqv (at_slot (slot RWLAccHaltv3_Part01.tm22))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm3.tm15)) eq_refl) :::
    (forever (neg Long56.TM1.nonhalt)) :::
    (forever (neg Long56.TM2.nonhalt)) :::
    (forever (neg IndBECv1.Others.nonhalt32)) :::
    (forever (neg SOC_2_4_v7.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM373.eqv (neg PR143_145BEC.TM145.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt11002)) :::
    (forever (pass_no EqvJoin01.TM359.eqv (neg RWL_mod_v5_Part03.nonhalt76960))) :::
    (forever (neg SOC_3_3_v2.TM55.nonhalt)) :::
    (forever (neg RRBAv3.tm256)) :::
    (forever (pass_no Eqv_v3.TM207.eqv (neg FractalType7v3.TM18.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1464.eqv (neg FractalType1v5.TM8.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5062.eqv) (pass_no Eqv_v3.TM274.eqv (pass_no Eqv_v3.TM275.eqv (neg SOC_3_3_v5.TM114.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM307.eqv (neg SOC_3_3_v5.TM112.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3423.eqv (neg SOC_3_3_v1.tm21))) :::
    (forever (pass_no EqvJoin03.TM3424.eqv (neg SOC_3_3_v1.tm21))) :::
    (one (pass Eqv_v2.TM2516.eqv (at_slot (slot UBRRBAHaltv1.tm75))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12009)) :::
    (one (at_slot (slot RWLAccHaltv5.tm352)) eq_refl) :::
    (forever (neg FractalType7v4.TM20.nonhalt)) :::
    (forever (neg FractalType7v3.TM18.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM208.eqv (pass_no Eqv_v3.TM209.eqv (neg FractalType7.TM5.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2122.eqv (pass_no Eqv_v3.TM207.eqv (neg FractalType7v3.TM18.nonhalt)))) :::
    (forever (neg FractalType7v2.TM3.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM206.eqv (neg FractalType7v4.TM20.nonhalt))) :::
    (forever (neg FractalType7.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM205.eqv (pass_no Eqv_v3.TM206.eqv (neg FractalType7v4.TM20.nonhalt)))) :::
    (forever (neg FractalType7.TM5.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2162.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1951.eqv) (neg SBCv1_6x2_solved.nonhalt26)))) :::
    (forever (pass_no Eqv_v2.TM2320.eqv (pass_no EqvJoin04.TM4841.eqv (neg LongLoopv3_TM1.TM1.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3425.eqv (neg RRBAv3.tm471))) :::
    (forever (neg SOC_4_4.TM3.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13434)) :::
    (forever (neg CPS_LRU_v4.nonhalt67260)) :::
    (forever (neg SBCv3.TM7.nonhalt)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt192)) :::
    (forever (neg SBCv3.TM25.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1362.eqv (pass_no EqvJoin02.TM2317.eqv (neg TCv2_Part05.tm39)))) :::
    (forever (pass_no EqvJoin04.TM4539.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78)))) :::
    (forever (pass_no EqvJoin04.TM4544.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4690.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2342.eqv) (pass_no EqvJoin02.TM1922.eqv (pass_no EqvJoin04.TM4999.eqv (neg SBCv1_6x2_solved.nonhalt78))))))) :::
    (forever (neg SOC_4_4.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm169)) eq_refl) :::
    (forever (neg IndBGAS_Part02.nonhalt5)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1904.eqv) (neg SBCv1_6x2_solved.nonhalt78))) :::
    (forever (neg SBCv3.TM20.nonhalt)) :::
    (forever (neg SBCv3.TM16.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4902.eqv (neg SBCv3.TM16.nonhalt))) :::
    (forever (neg SBCv3.TM3.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4795.eqv (neg SBCv3.TM3.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1924.eqv) (pass_no EqvJoin04.TM4649.eqv (neg SBCv1_6x2_solved.nonhalt78)))) :::
    (one (pos SOMDCv10.TM1.halt) eq_refl) :::
    (one (pos SOMDCv10.TM3.halt) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt71)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3429.eqv) (pass_no Eqv_v2.TM575.eqv (neg SBCv1_6x2_solved.nonhalt68)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt25)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt333)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt271)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt308)) :::
    (forever (pass_no EqvJoin04.TM4796.eqv (neg SBCv1_6x2_solved.nonhalt271))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt402)) :::
    (forever (pass_no EqvJoin03.TM3426.eqv (neg SBCv1_6x2_solved.nonhalt71))) :::
    (forever (pass_no EqvJoin03.TM3427.eqv (pass_no EqvJoin04.TM4796.eqv (neg SBCv1_6x2_solved.nonhalt271)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt385)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt258)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt277)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt105)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt221)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt7)) :::
    (forever (pass_no EqvJoin04.TM4797.eqv (neg SBCv1_6x2_solved.nonhalt25))) :::
    (forever (pass_no EqvJoin03.TM3428.eqv (neg SBCv1_6x2_solved.nonhalt71))) :::
    (forever (neg IndSBCv1.nonhalt69)) :::
    (forever (pass_no Eqv_v2.TM575.eqv (neg SBCv1_6x2_solved.nonhalt68))) :::
    (forever (neg SBCv3.TM10.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1248.eqv (neg SBCv1_6x2_solved.nonhalt205))) :::
    (forever (pass_no EqvJoin04.TM4394.eqv (neg NG_v1_Part03.nonhalt13434))) :::
    (forever (pass_no EqvJoin01.TM360.eqv (neg NG_v1_Part03.nonhalt13434))) :::
    (forever (neg Indv3_Part02.nonhalt506)) :::
    (forever (neg Indv3_Part02.nonhalt542)) :::
    (forever (neg Indv3_Part03.nonhalt694)) :::
    (forever (neg Indv3_Part04.nonhalt1281)) ::: nilC).
Qed.

Lemma part013
    (k14714 : Known (TM_from_str (List.nth 4 block013 "")))
    (k14770 : Known (TM_from_str (List.nth 60 block013 "")))
    (k14775 : Known (TM_from_str (List.nth 65 block013 "")))
    (k14781 : Known (TM_from_str (List.nth 71 block013 "")))
    (k14794 : Known (TM_from_str (List.nth 84 block013 "")))
    (k14835 : Known (TM_from_str (List.nth 125 block013 "")))
    (k14843 : Known (TM_from_str (List.nth 133 block013 "")))
    (k1845 : Known (TM_from_str (List.nth 61 block096 "")))
    (k3058 : Known (TM_from_str (List.nth 214 block085 "")))
    (k14992 : Known (TM_from_str (List.nth 282 block013 "")))
    (k14996 : Known (TM_from_str (List.nth 286 block013 "")))
    (k14998 : Known (TM_from_str (List.nth 288 block013 ""))) : Covers (List.map TM_from_str block013).
Proof.
  exact (
    (forever (pass_no EqvJoin03.TM3430.eqv (neg RWL_mod_v4.nonhalt63616))) :::
    (forever (pass_no EqvJoin04.TM4395.eqv (neg RWL_mod_v4.nonhalt75455))) :::
    (forever (neg FARv1_Part01.nonhalt37)) :::
    (forever (neg CTLv1.nonhalt24507)) :::
    k14714 :::
    (forever (pass_no EqvJoin01.TM680.eqv (neg RWL_mod_v5_First.nonhalt76179))) :::
    (forever (neg SOC_3_3_v4.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5139.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4986.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4971.eqv) (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))))) :::
    (forever (neg SOC_2_4_v3.TM148.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4396.eqv (neg SOC_2_4_v3.TM148.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4967.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))) :::
    (forever (neg SOC_2_4_v3.TM156.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4397.eqv (pass_no EqvJoin04.TM4967.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))) :::
    (forever (neg NG_v1_Part01.nonhalt9093)) :::
    (forever (neg NG_v1_Part02.nonhalt13203)) :::
    (forever (neg FARv3.nonhalt186)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm59)) eq_refl) :::
    (forever (neg BCv2.TM2.nonhalt)) :::
    (forever (neg RWL_mod_v3.nonhalt53568)) :::
    (forever (pass_no EqvJoin02.TM1849.eqv (neg NG_v1_Part01.nonhalt9093))) :::
    (forever (pass_no EqvJoin03.TM3431.eqv (neg RWL_mod_v3.nonhalt53568))) :::
    (forever (pass_no EqvJoin04.TM4398.eqv (neg NG_v1_Part01.nonhalt11333))) :::
    (forever (neg SOC_4_3_v1.TM9.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2036.eqv (pass_no Eqv.TM103.eqv (pass_no Eqv.TM104.eqv (pass_no Eqv_v2.TM1101.eqv (neg SOC_4_3_v1.TM9.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM2389.eqv (pass_no Eqv_v3.TM638.eqv (neg SOC_4_3_v1.TM5.nonhalt)))) :::
    (one (pass Eqv_v2.TM251.eqv (pass Eqv_v3.TM291.eqv (pass Eqv_v3.TM292.eqv (pass Eqv_v3.TM293.eqv (pos SOC43_Halt13.TM10.halt))))) eq_refl) :::
    (one (pass Eqv_v2.TM1190.eqv (pos SOC43_Halt13.TM10.halt)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1053.eqv (neg TCv1_Part01.tm214))) :::
    (forever (pass_no EqvJoin03.TM3432.eqv (neg RWL_mod_v5_Part03.nonhalt76925))) :::
    (forever (neg SBCv8.TM9.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv6.tm138)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3433.eqv (neg CTLv1.nonhalt24507))) :::
    (one (at_slot (slot RWLAccHaltv1.tm785)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76754)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm562)) eq_refl) :::
    (one (pass EqvJoin03.TM3434.eqv (at_slot (slot RWLAccHaltv3_Part02.tm562))) eq_refl) :::
    (one (pass EqvJoin01.TM990.eqv (pass EqvJoin03.TM3393.eqv (at_slot (slot RWLAccHaltv3_Part01.tm17)))) eq_refl) :::
    (one (pass EqvJoin01.TM917.eqv (at_slot (slot RWLAccHaltv3_Part01.tm17))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13462)) :::
    (forever (pass_no EqvJoin04.TM4399.eqv (neg NG_v1_Part03.nonhalt13462))) :::
    (forever (pass_no EqvJoin01.TM876.eqv (pass_no EqvJoin03.TM3124.eqv (neg RWL_mod_v5_First.nonhalt76680)))) :::
    (forever (pass_no EqvJoin01.TM877.eqv (pass_no EqvJoin03.TM3123.eqv (neg RWL_mod_v5_First.nonhalt76680)))) :::
    (forever (pass_no EqvJoin01.TM681.eqv (pass_no EqvJoin03.TM3032.eqv (neg RWL_mod_v5_First.nonhalt76680)))) :::
    (forever (pass_no EqvJoin01.TM682.eqv (neg RWL_mod_v5_First.nonhalt76680))) :::
    (forever (neg RRBAv1_Part02.tm144)) :::
    (forever (neg FARv1_Part01.nonhalt35)) :::
    (forever (pass_no EqvJoin04.TM4931.eqv (neg FARv1_Part01.nonhalt35))) :::
    (forever (neg NG_v1_Part01.nonhalt7450)) :::
    (forever (neg Indv4_Part03.nonhalt47)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2386)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM195.eqv (pass_no Eqv.TM1.eqv (neg LongLoopv2.TM4.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm226)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1184.eqv (neg TCv1_Part01.tm58))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76935)) :::
    (forever (pass_no EqvJoin01.TM1202.eqv (pass_no EqvJoin02.TM2443.eqv (neg TCv1_Part01.tm58)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt292)) :::
    (forever (pass_no EqvJoin04.TM4400.eqv (neg SBCv1_6x2_solved.nonhalt292))) :::
    (forever (pass_no EqvJoin03.TM3435.eqv (neg FractalType3.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3436.eqv (neg FractalType3.TM6.nonhalt))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt166)) :::
    k14770 :::
    (one (pass Eqv_v3.TM224.eqv (root k14775)) eq_refl) :::
    (one (pass Eqv_v2.TM179.eqv (at_slot (slot UBRRBAHaltv1.tm7))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4530.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm315))) eq_refl) :::
    (one (pass EqvJoin03.TM3437.eqv (pass (@iff_sym _ _ EqvJoin04.TM4530.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm315)))) eq_refl) :::
    k14775 :::
    (one (pass Eqv_v3.TM225.eqv (pass Eqv.TM55.eqv (root k14775))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm328)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3438.eqv (neg NG_v1_Part01.nonhalt12258))) :::
    (one (pass EqvJoin03.TM3439.eqv (at_slot (slot RWLAccHaltv3_Part01.tm328))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3440.eqv (neg NG_v1_Part01.nonhalt12258))) :::
    k14781 :::
    (forever (pass_no EqvJoin04.TM4401.eqv (neg Indv3_Part03.nonhalt775))) :::
    (forever (pass_no EqvJoin04.TM4402.eqv (neg Indv3_Part03.nonhalt775))) :::
    (forever (neg RWL_mod_v4.nonhalt73271)) :::
    (forever (pass_no EqvJoin04.TM4404.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4403.eqv) (neg RWL_mod_v4.nonhalt73271)))) :::
    (forever (pass_no Eqv_v2.TM1704.eqv (neg LMv2.TM1.nonhalt))) :::
    (forever (neg TCv2_Part09.tm56)) :::
    (forever (pass_no EqvJoin03.TM3441.eqv (neg TCv2_Part09.tm56))) :::
    (forever (pass_no Eqv_v2.TM304.eqv (neg TCv2_Part10.tm58))) :::
    (forever (pass_no EqvJoin03.TM3442.eqv (pass_no Eqv_v2.TM304.eqv (neg TCv2_Part10.tm58)))) :::
    (forever (neg RWL_mod_v4.nonhalt71453)) :::
    (forever (neg RWL_mod_v4.nonhalt73003)) :::
    (forever (neg CPS_LRU_v1.nonhalt12676)) :::
    k14794 :::
    (forever (neg CubicMachines_v2.TM7.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1351.eqv (neg Indv3_Part01.nonhalt181))) :::
    (forever (pass_no EqvJoin01.TM1337.eqv (pass_no EqvJoin02.TM2401.eqv (pass_no EqvJoin01.TM1343.eqv (neg Indv3_Part02.nonhalt380))))) :::
    (forever (pass_no EqvJoin01.TM1339.eqv (pass_no EqvJoin02.TM2406.eqv (pass_no EqvJoin01.TM1343.eqv (neg Indv3_Part02.nonhalt380))))) :::
    (forever (neg BC.TM7.nonhalt)) :::
    (forever (neg FARv1_Part04_nonhalt154.nonhalt157)) :::
    (forever (neg FARv1_Part04_nonhalt154.nonhalt159)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm395)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM321.eqv (neg FARv1_Part04_nonhalt154.nonhalt159))) :::
    (one (pass Eqv_v2.TM77.eqv (at_slot (slot UBRRBAHaltv1.tm9))) eq_refl) :::
    (one (pass Eqv_v3.TM223.eqv (pass Eqv_v3.TM224.eqv (root k14775))) eq_refl) :::
    (one (pass Eqv.TM55.eqv (root k14775)) eq_refl) :::
    (one (pass Eqv_v3.TM222.eqv (pass Eqv_v3.TM223.eqv (pass Eqv_v3.TM224.eqv (root k14775)))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12964)) :::
    (forever (neg FractalType5v3.nonhalt10)) :::
    (forever (pass_no EqvJoin03.TM3443.eqv (neg FractalType5v3.nonhalt10))) :::
    (forever (pass_no EqvJoin03.TM3444.eqv (neg FractalType5v3.nonhalt10))) :::
    (forever (pass_no EqvJoin03.TM3445.eqv (neg FractalType5v3.nonhalt10))) :::
    (forever (neg NG_v1_Part01.nonhalt9948)) :::
    (forever (neg FARv1_Part01.nonhalt61)) :::
    (one (pass EqvJoin04.TM4798.eqv (pass Eqv_v2.TM744.eqv (at_slot (slot UBRRBAHaltv1.tm25)))) eq_refl) :::
    (one (pass EqvJoin03.TM3446.eqv (pass EqvJoin04.TM4798.eqv (pass Eqv_v2.TM744.eqv (at_slot (slot UBRRBAHaltv1.tm25))))) eq_refl) :::
    (forever (neg CTLv1.nonhalt14226)) :::
    (forever (pass_no EqvJoin03.TM3447.eqv (neg CTLv1.nonhalt14226))) :::
    (forever (pass_no EqvJoin03.TM3448.eqv (neg BECv1_6x2_solved.nonhalt92))) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm716)) eq_refl) :::
    (one (pass EqvJoin04.TM4405.eqv (at_slot (slot RWLAccHaltv3_Part04.tm716))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM683.eqv (neg NG_v1_Part02.nonhalt12809))) :::
    (forever (pass_no EqvJoin01.TM1176.eqv (neg RWL_mod_v5_First.nonhalt76670))) :::
    (one (at_slot (slot RWLAccHaltv5.tm404)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1238.eqv (pass_no EqvJoin04.TM4672.eqv (neg NG_v1_Part01.nonhalt10928)))) :::
    (forever (pass_no EqvJoin01.TM918.eqv (pass_no EqvJoin03.TM2843.eqv (neg NG_v1_Part02.nonhalt12911)))) :::
    (forever (pass_no EqvJoin01.TM919.eqv (neg NG_v1_Part02.nonhalt12911))) :::
    (forever (neg RWL_mod_v2.nonhalt31785)) :::
    (forever (neg NG_v1_Part03.nonhalt13659)) :::
    (forever (neg PR_SOBCv10.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1769.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM65.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1201.eqv) (pass_no Eqv_v3.TM630.eqv (pass_no Eqv_v2.TM2499.eqv (neg CounterClass1.CounterClass1.TM7.nonhalt)))))) :::
    (forever (pass_no EqvJoin01.TM1203.eqv (pass_no EqvJoin04.TM5087.eqv (neg NG_v1_Part01.nonhalt10928)))) :::
    (forever (pass_no EqvJoin01.TM1208.eqv (pass_no EqvJoin02.TM2244.eqv (pass_no EqvJoin04.TM5087.eqv (neg NG_v1_Part01.nonhalt10928))))) :::
    k14835 :::
    (forever (pass_no EqvJoin01.TM1212.eqv (neg NG_v1_Part01.nonhalt10928))) :::
    (forever (pass_no EqvJoin04.TM4406.eqv (neg NG_v1_Part01.nonhalt9478))) :::
    (forever (pass_no EqvJoin04.TM4408.eqv (neg NG_v1_Part01.nonhalt9478))) :::
    (forever (pass_no EqvJoin01.TM1215.eqv (pass_no EqvJoin02.TM2235.eqv (neg NG_v1_Part01.nonhalt10928)))) :::
    (forever (neg CTLv1.nonhalt36870)) :::
    (forever (neg NG_v1_Part02.nonhalt12989)) :::
    (one (pass Eqv_v3.TM263.eqv (root k14843)) eq_refl) :::
    k14843 :::
    (forever (neg RRBAv4.tm1854)) :::
    (forever (pass_no EqvJoin03.TM3449.eqv (neg CTLv1.nonhalt14365))) :::
    (forever (pass_no EqvJoin01.TM1245.eqv (neg CTLv1.nonhalt36481))) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt40)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm533)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10415)) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4535.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm359))) eq_refl) :::
    (forever (neg Loop4v4.TM21.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12748)) :::
    (forever (neg CPS_LRU_v4.nonhalt68388)) :::
    (forever (neg CTLv1.nonhalt9735)) :::
    (one (at_slot (slot RWLAccHaltv1.tm813)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm580)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1069)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1626)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13626)) :::
    (forever (neg RWL_mod_v3.nonhalt55807)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm80)) eq_refl) :::
    (forever (neg CTLv1.nonhalt22582)) :::
    (forever (neg RRBAv4.tm38)) :::
    (forever (neg NG_v1_Part01.nonhalt10121)) :::
    (forever (neg NG_v1_Part03.nonhalt13482)) :::
    (forever (neg CPS_LRU_v3.nonhalt55402)) :::
    (forever (pass_no EqvJoin03.TM3450.eqv (neg CPS_LRU_v3.nonhalt55402))) :::
    (forever (neg CPS_LRU_v3.nonhalt55794)) :::
    (forever (pass_no EqvJoin03.TM3451.eqv (neg CPS_LRU_v3.nonhalt55794))) :::
    (forever (pass_no EqvJoin04.TM4799.eqv (neg CPS_LRU_v3.nonhalt55402))) :::
    (forever (pass_no EqvJoin04.TM4800.eqv (neg CPS_LRU_v3.nonhalt55794))) :::
    (forever (neg RWL_mod_v4.nonhalt63443)) :::
    (forever (pass_no EqvJoin03.TM3452.eqv (neg NG_v1_Part02.nonhalt12989))) :::
    (forever (neg FARv1_Part01.nonhalt3)) :::
    (forever (pass_no EqvJoin03.TM3453.eqv (neg NG_v1_Part02.nonhalt12989))) :::
    (forever (neg NG_v1_Part01.nonhalt11878)) :::
    (forever (pass_no EqvJoin04.TM4409.eqv (neg NG_v1_Part01.nonhalt9478))) :::
    (forever (neg CTLv2_Part09.nonhalt551)) :::
    (forever (neg CPS_LRU_v4.nonhalt69058)) :::
    (forever (pass_no EqvJoin01.TM1110.eqv (pass_no EqvJoin02.TM2202.eqv (neg NG_v1_Part02.nonhalt12733)))) :::
    (forever (pass_no EqvJoin01.TM522.eqv (neg CTLv1.nonhalt22602))) :::
    (one (pass Eqv_v2.TM2336.eqv (root k1845)) eq_refl) :::
    (forever (neg Indv3_Part04.nonhalt1101)) :::
    (forever (neg BB164.TM164.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1458.eqv (neg RRBAv1_Part02.tm157))) :::
    (forever (pass_no EqvJoin04.TM4801.eqv (pass_no Eqv_v2.TM1458.eqv (neg RRBAv1_Part02.tm157)))) :::
    (one (pass EqvJoin01.TM1153.eqv (at_slot (slot RWLAccHaltv3_Part01.tm295))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM684.eqv (neg RWL_mod_v5_Part03.nonhalt76953))) :::
    (forever (neg HLv1_native.nonhalt5)) :::
    (forever (neg NG_v1_Part01.nonhalt11669)) :::
    (forever (pass_no Eqv_v2.TM2519.eqv (neg IndBGAS_Part02.nonhalt4))) :::
    (forever (neg FARv1_Part01.nonhalt2)) :::
    (forever (pass_no EqvJoin01.TM685.eqv (neg RWL_mod_v4.nonhalt73501))) :::
    (one (pass EqvJoin01.TM878.eqv (pass (@iff_sym _ _ EqvJoin02.TM2571.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm566)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM686.eqv (neg NG_v1_Part01.nonhalt11795))) :::
    (forever (pass_no EqvJoin01.TM687.eqv (neg NG_v1_Part02.nonhalt13353))) :::
    (forever (pass_no EqvJoin01.TM688.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2700.eqv) (neg CPS_LRU_v4.nonhalt66440)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4731.eqv) (neg NG_v1_Part01.nonhalt12323))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm37)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM690.eqv (neg NG_v1_Part01.nonhalt12271))) :::
    (forever (pass_no EqvJoin01.TM691.eqv (neg NG_v1_Part02.nonhalt12483))) :::
    (forever (pass_no EqvJoin01.TM692.eqv (neg NG_v1_Part02.nonhalt13323))) :::
    (forever (pass_no EqvJoin01.TM693.eqv (neg NG_v1_Part02.nonhalt13274))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3454.eqv) (pass Eqv_v2.TM2583.eqv (pass EqvJoin02.TM1667.eqv (at_slot (slot UBRRBAHaltv2.tm34))))) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68506)) :::
    (forever (pass_no EqvJoin01.TM694.eqv (neg CPS_LRU_v4.nonhalt66440))) :::
    (one (pass EqvJoin01.TM695.eqv (pass (@iff_sym _ _ EqvJoin02.TM2573.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm566)))) eq_refl) :::
    (one (pass EqvJoin01.TM696.eqv (pass (@iff_sym _ _ EqvJoin02.TM2572.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm566)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM697.eqv (neg NG_v1_Part02.nonhalt12489))) :::
    (forever (pass_no EqvJoin01.TM698.eqv (neg NG_v1_Part01.nonhalt12323))) :::
    (one (pass Eqv_v2.TM2583.eqv (pass EqvJoin02.TM1667.eqv (at_slot (slot UBRRBAHaltv2.tm34)))) eq_refl) :::
    (one (pass Eqv_v2.TM2081.eqv (at_slot (slot UBRRBAHaltv2.tm34))) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt565)) :::
    (forever (pass_no EqvJoin01.TM699.eqv (neg CPS_LRU_v4.nonhalt68750))) :::
    (forever (pass_no EqvJoin01.TM700.eqv (pass_no EqvJoin02.TM1666.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2696.eqv) (neg RWL_mod_v5_Part04.nonhalt77206))))) :::
    (forever (pass_no EqvJoin01.TM701.eqv (neg RWL_mod_v5_Part04.nonhalt77206))) :::
    (forever (pass_no EqvJoin03.TM3455.eqv (neg CPS_LRU_v4.nonhalt68241))) :::
    (forever (pass_no EqvJoin01.TM879.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2694.eqv) (neg CPS_LRU_v4.nonhalt68750)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM361.eqv) (pass_no EqvJoin01.TM712.eqv (neg NG_v1_Part01.nonhalt12101)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM362.eqv) (pass_no EqvJoin01.TM726.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2696.eqv) (neg RWL_mod_v5_Part04.nonhalt77206))))) :::
    (forever (pass_no EqvJoin01.TM702.eqv (neg NG_v1_Part02.nonhalt13335))) :::
    (forever (pass_no EqvJoin01.TM703.eqv (pass_no EqvJoin02.TM1668.eqv (pass_no EqvJoin02.TM2699.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5085.eqv) (neg CPS_LRU_v4.nonhalt68750)))))) :::
    (forever (pass_no EqvJoin01.TM704.eqv (neg NG_v1_Part01.nonhalt11979))) :::
    (forever (pass_no EqvJoin01.TM705.eqv (pass_no EqvJoin02.TM1669.eqv (pass_no EqvJoin02.TM2704.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340)))))) :::
    (forever (neg CPS_LRU_v4.nonhalt66652)) :::
    (forever (pass_no EqvJoin01.TM706.eqv (pass_no EqvJoin02.TM2702.eqv (neg NG_v1_Part01.nonhalt11243)))) :::
    (forever (pass_no EqvJoin01.TM707.eqv (pass_no EqvJoin02.TM2701.eqv (neg RWL_mod_v5_Part04.nonhalt77206)))) :::
    (forever (pass_no EqvJoin01.TM708.eqv (neg NG_v1_Part02.nonhalt13288))) :::
    (forever (pass_no EqvJoin01.TM709.eqv (neg NG_v1_Part02.nonhalt13328))) :::
    (forever (pass_no EqvJoin01.TM710.eqv (neg NG_v1_Part03.nonhalt13510))) :::
    (forever (pass_no EqvJoin01.TM711.eqv (neg NG_v1_Part02.nonhalt13309))) :::
    (forever (pass_no EqvJoin01.TM712.eqv (neg NG_v1_Part01.nonhalt12101))) :::
    (forever (pass_no EqvJoin01.TM713.eqv (pass_no EqvJoin02.TM2699.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5085.eqv) (neg CPS_LRU_v4.nonhalt68750))))) :::
    (forever (pass_no EqvJoin01.TM714.eqv (neg NG_v1_Part02.nonhalt13304))) :::
    (forever (pass_no EqvJoin01.TM715.eqv (pass_no EqvJoin02.TM2704.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340))))) :::
    (forever (neg CPS_LRU_v4.nonhalt68671)) :::
    (forever (pass_no EqvJoin01.TM716.eqv (neg NG_v1_Part01.nonhalt11448))) :::
    (forever (neg CTLv1.nonhalt38890)) :::
    (forever (pass_no EqvJoin01.TM717.eqv (pass_no EqvJoin02.TM2705.eqv (neg NG_v1_Part01.nonhalt11738)))) :::
    (forever (pass_no EqvJoin01.TM718.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4733.eqv) (pass_no EqvJoin02.TM2704.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340)))))) :::
    (forever (neg CPS_LRU_v4.nonhalt67250)) :::
    (forever (pass_no EqvJoin01.TM719.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4732.eqv) (neg NG_v1_Part02.nonhalt13288)))) :::
    (forever (pass_no EqvJoin01.TM720.eqv (neg NG_v1_Part02.nonhalt13294))) :::
    (forever (pass_no EqvJoin01.TM721.eqv (pass_no EqvJoin02.TM1670.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340))))) :::
    (forever (neg CPS_LRU_v4.nonhalt68241)) :::
    (forever (pass_no EqvJoin01.TM722.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5085.eqv) (neg CPS_LRU_v4.nonhalt68750)))) :::
    (forever (pass_no EqvJoin01.TM723.eqv (neg NG_v1_Part02.nonhalt13225))) :::
    (forever (neg CPS_LRU_v4.nonhalt68112)) :::
    (forever (pass_no EqvJoin01.TM724.eqv (neg NG_v1_Part02.nonhalt13372))) :::
    (forever (pass_no EqvJoin01.TM725.eqv (neg NG_v1_Part01.nonhalt11738))) :::
    (forever (pass_no EqvJoin01.TM726.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2696.eqv) (neg RWL_mod_v5_Part04.nonhalt77206)))) :::
    (forever (pass_no EqvJoin01.TM727.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM177.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2695.eqv) (neg RWL_mod_v5_Part04.nonhalt77206))))) :::
    (forever (pass_no EqvJoin01.TM728.eqv (neg NG_v1_Part01.nonhalt11605))) :::
    (forever (pass_no EqvJoin01.TM729.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2698.eqv) (neg NG_v1_Part01.nonhalt11243)))) :::
    (forever (pass_no EqvJoin01.TM730.eqv (neg NG_v1_Part02.nonhalt13277))) :::
    (forever (pass_no EqvJoin01.TM731.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340)))) :::
    (forever (pass_no EqvJoin03.TM3456.eqv (neg CPS_LRU_v4.nonhalt68112))) :::
    (forever (pass_no EqvJoin01.TM732.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2703.eqv) (neg NG_v1_Part02.nonhalt13288)))) :::
    (forever (pass_no EqvJoin01.TM880.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2697.eqv) (neg RWL_mod_v5_Part04.nonhalt77206)))) :::
    (forever (pass_no EqvJoin01.TM363.eqv (pass_no EqvJoin01.TM700.eqv (pass_no EqvJoin02.TM1666.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2696.eqv) (neg RWL_mod_v5_Part04.nonhalt77206)))))) :::
    (forever (neg TCv1_Part01.tm332)) :::
    (forever (pass_no EqvJoin03.TM3457.eqv (neg TCv1_Part01.tm332))) :::
    (forever (neg TCv1_Part01.tm136)) :::
    (one (at_slot (slot RWLAccHaltv3_Part07.tm763)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3458.eqv (neg TCv1_Part01.tm332))) :::
    (forever (pass_no EqvJoin01.TM364.eqv (pass_no EqvJoin03.TM3457.eqv (neg TCv1_Part01.tm332)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm746)) eq_refl) :::
    (forever (neg CTLv1.nonhalt34293)) :::
    (forever (neg TCv1_Part01.tm148)) :::
    (one (pass EqvJoin03.TM3459.eqv (at_slot (slot RWLAccHaltv3_Part05.tm746))) eq_refl) :::
    (forever (neg TCv1_Part01.tm150)) :::
    (forever (neg NG_v1_Part02.nonhalt13366)) :::
    (forever (neg NG_v1_Part01.nonhalt9649)) :::
    (forever (pass_no EqvJoin01.TM1138.eqv (neg NG_v1_Part02.nonhalt12733))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm524)) eq_refl) :::
    (one (pass EqvJoin03.TM3460.eqv (at_slot (slot RWLAccHaltv3_Part02.tm524))) eq_refl) :::
    (one (pass EqvJoin03.TM3461.eqv (at_slot (slot RWLAccHaltv3_Part02.tm524))) eq_refl) :::
    (forever (neg SqrtSk17Like.TM17.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt13006)) :::
    (forever (neg NG_v1_Part01.nonhalt11490)) :::
    (forever (pass_no EqvJoin03.TM3462.eqv (neg NG_v1_Part01.nonhalt11490))) :::
    (forever (neg NG_v1_Part01.nonhalt11357)) :::
    (forever (neg IndBECv1.hlin.nonhalt2)) :::
    (one (pos CCA9.TM31.halt) eq_refl) :::
    (one (pass Eqv_v2.TM1415.eqv (root k3058)) eq_refl) :::
    (one (pass EqvJoin01.TM365.eqv (at_slot (slot RWLAccHaltv3_Part02.tm580))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_Misc.TM43.eqv) (pass_no Eqv_Misc.TM44.eqv (neg M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD.TM1.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2228)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1783)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt63454)) :::
    (one (pos CCA9.TM32.halt) eq_refl) :::
    k14992 :::
    (forever (neg IndBECv1.hlin.nonhalt4)) :::
    (forever (pass_no EqvJoin03.TM3463.eqv (neg NG_v1_Part03.nonhalt13482))) :::
    (forever (neg IndBECv1.BL.nonhalt10)) :::
    k14996 :::
    (forever (neg NG_v1_Part02.nonhalt12490)) :::
    k14998 :::
    (forever (pass_no EqvJoin04.TM5170.eqv (neg RWL_mod_v5_First.nonhalt76570))) :::
    (one (pass Eqv_v3.TM607.eqv (pass Eqv_v2.TM438.eqv (pos SOMDCv7.TM1.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM438.eqv (pos SOMDCv7.TM1.halt)) eq_refl) :::
    (one (pass EqvJoin01.TM524.eqv (at_slot (slot RWLAccHaltv1.tm635))) eq_refl) :::
    (one (pass EqvJoin01.TM525.eqv (pass EqvJoin03.TM3716.eqv (at_slot (slot RWLAccHaltv1.tm635)))) eq_refl) ::: nilC).
Qed.

Lemma part012
    (k4762 : Known (TM_from_str (List.nth 221 block078 "")))
    (k4763 : Known (TM_from_str (List.nth 222 block078 ""))) : Covers (List.map TM_from_str block012).
Proof.
  exact (
    (one (at_slot (slot UBRRBAHaltv1.tm11)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt62)) :::
    (forever (neg FARv3.nonhalt231)) :::
    (forever (neg FARv3.nonhalt221)) :::
    (forever (pass_no EqvJoin01.TM1139.eqv (neg TCv1_Part01.tm299))) :::
    (forever (neg RWL_mod_v4.nonhalt70448)) :::
    (forever (neg RRBAv4.tm1469)) :::
    (forever (neg RRBAv4.tm655)) :::
    (forever (neg NG_v1_Part01.nonhalt9209)) :::
    (forever (neg IndBGAS_Part01.nonhalt49)) :::
    (forever (neg CTLv1.nonhalt21016)) :::
    (one (pass EqvJoin01.TM881.eqv (pass (@iff_sym _ _ EqvJoin03.TM2985.eqv) (pass EqvJoin01.TM609.eqv (at_slot (slot RWLAccHaltv3_Part02.tm628))))) eq_refl) :::
    (forever (neg SOCSSv3.TM7.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2576.eqv (neg FIBv2.TM3.nonhalt))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77095)) :::
    (forever (pass_no EqvJoin03.TM3465.eqv (neg RWL_mod_v5_Part04.nonhalt77095))) :::
    (forever (pass_no EqvJoin01.TM804.eqv (neg NG_v1_Part03.nonhalt13600))) :::
    (forever (pass_no EqvJoin01.TM366.eqv (pass_no EqvJoin01.TM804.eqv (neg NG_v1_Part03.nonhalt13600)))) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3466.eqv) (pass Eqv_v2.TM1474.eqv (at_slot (slot UBRRBAHaltv2.tm25)))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4944.eqv (neg CTLv1.nonhalt13477))) :::
    (one (pass Eqv_v2.TM1474.eqv (at_slot (slot UBRRBAHaltv2.tm25))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1019.eqv (neg CTLv1.nonhalt16929))) :::
    (forever (neg NG_v1_Part01.nonhalt10341)) :::
    (forever (neg Indv3_Part02.nonhalt408)) :::
    (forever (neg Indv3_Part04.nonhalt1158)) :::
    (forever (pass_no EqvJoin04.TM4410.eqv (neg Indv3_Part04.nonhalt1158))) :::
    (forever (pass_no EqvJoin04.TM4509.eqv (neg RWL_mod_v5_Part04.nonhalt77272))) :::
    (forever (pass_no EqvJoin01.TM882.eqv (neg RWL_mod_v5_First.nonhalt75862))) :::
    (forever (neg CTLv1.nonhalt22400)) :::
    (forever (pass_no EqvJoin04.TM5038.eqv (neg CTLv1.nonhalt22400))) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm709)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5164.eqv) (pass_no Eqv_v2.TM1328.eqv (neg CGASv1.nonhalt41)))) :::
    (forever (pass_no Eqv_v2.TM236.eqv (neg Loop3v2.TM10.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt8916)) :::
    (forever (pass_no EqvJoin01.TM805.eqv (neg Indv3_Part01.nonhalt22))) :::
    (forever (pass_no EqvJoin01.TM806.eqv (pass_no EqvJoin02.TM2158.eqv (neg Indv3_Part01.nonhalt22)))) :::
    (forever (pass_no EqvJoin01.TM807.eqv (pass_no EqvJoin01.TM537.eqv (neg RWL_mod_v4.nonhalt73726)))) :::
    (forever (neg NG_v1_Part01.nonhalt10593)) :::
    (forever (pass_no EqvJoin01.TM1301.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM906.eqv) (pass_no EqvJoin01.TM653.eqv (neg NG_v1_Part01.nonhalt12235))))) :::
    (forever (pass_no EqvJoin02.TM1933.eqv (neg NG_v1_Part01.nonhalt10462))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3467.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1850.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68)))))) :::
    (forever (pass_no Eqv_v2.TM413.eqv (pass_no EqvJoin04.TM4667.eqv (pass_no Eqv_v2.TM2437.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3467.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1850.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68))))))))) :::
    (forever (pass_no Eqv_v2.TM1439.eqv (neg BECv1_6x2_solved.nonhalt68))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1850.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2159.eqv) (neg BECv1_6x2_solved.nonhalt68)))) :::
    (forever (pass_no Eqv_v2.TM1601.eqv (neg SOBC157.TM59.nonhalt))) :::
    (one (pass Eqv_v2.TM2611.eqv (root k4762)) eq_refl) :::
    (one (pass Eqv_v2.TM1051.eqv (root k4763)) eq_refl) :::
    (forever (neg CTLv1.nonhalt24364)) :::
    (one (pass EqvJoin01.TM808.eqv (at_slot (slot RWLAccHaltv1.tm2545))) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt74)) :::
    (forever (pass_no EqvJoin01.TM1154.eqv (pass_no EqvJoin01.TM542.eqv (pass_no EqvJoin02.TM2156.eqv (neg Indv3_Part03.nonhalt745))))) :::
    (forever (neg RWL_mod_v4.nonhalt73241)) ::: nilC).
Qed.

Lemma part011
    (k15059 : Known (TM_from_str (List.nth 2 block011 "")))
    (k15070 : Known (TM_from_str (List.nth 13 block011 "")))
    (k15124 : Known (TM_from_str (List.nth 67 block011 "")))
    (k15127 : Known (TM_from_str (List.nth 70 block011 "")))
    (k15131 : Known (TM_from_str (List.nth 74 block011 "")))
    (k15132 : Known (TM_from_str (List.nth 75 block011 "")))
    (k15133 : Known (TM_from_str (List.nth 76 block011 "")))
    (k1971 : Known (TM_from_str (List.nth 44 block094 "")))
    (k15184 : Known (TM_from_str (List.nth 127 block011 ""))) : Covers (List.map TM_from_str block011).
Proof.
  exact (
    (one (pass (@iff_sym _ _ EqvJoin03.TM3617.eqv) (pass EqvJoin02.TM1938.eqv (at_slot (slot RWLAccHaltv2_First.tm74)))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4904.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4424.eqv) (pass_no Eqv_v2.TM2487.eqv (neg FractalType1v1_6x2_solved.nonhalt35))))) :::
    k15059 :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt593)) :::
    (forever (neg BECv1_6x2_solved.nonhalt23)) :::
    (forever (pass_no EqvJoin03.TM3468.eqv (neg BECv1_6x2_solved.nonhalt23))) :::
    (forever (pass_no EqvJoin03.TM3469.eqv (neg BECv1_6x2_solved.nonhalt23))) :::
    (forever (pass_no Eqv_CSv1.Class3.TM21_13.eqv (pass_no EqvJoin03.TM2840.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4545.eqv) (neg CSv1.TM23.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1081.eqv (neg Loop4Mono.TM21.nonhalt))) :::
    (forever (neg CTLv1.nonhalt15292)) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt2)) :::
    (forever (neg IndBECv1.Others.nonhalt30)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2169.eqv) (pass_no EqvJoin03.TM3743.eqv (neg FractalType1v1_6x2_solved.nonhalt3)))) :::
    k15070 :::
    (forever (pass_no Eqv_v2.TM1968.eqv (neg FractalType1v1_6x2_solved.nonhalt3))) :::
    (forever (neg CTLv1.nonhalt22038)) :::
    (forever (pass_no Eqv_v2.TM461.eqv (neg Loop4Mono.TM39.nonhalt))) :::
    (forever (neg Loop3v2.TM23.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt12254)) :::
    (forever (neg CTLv1.nonhalt24570)) :::
    (forever (pass_no Eqv_v2.TM257.eqv (pass_no EqvJoin03.TM3469.eqv (neg BECv1_6x2_solved.nonhalt23)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM211.eqv) (pass_no EqvJoin03.TM3468.eqv (neg BECv1_6x2_solved.nonhalt23)))) :::
    (forever (pass_no EqvJoin03.TM3470.eqv (neg BECv1_6x2_solved.nonhalt23))) :::
    (forever (pass_no Eqv_v2.TM1453.eqv (neg BECv1_6x2_solved.nonhalt23))) :::
    (forever (neg BECv1_6x2_solved.nonhalt64)) :::
    (forever (pass_no EqvJoin04.TM4411.eqv (neg BECv1_6x2_solved.nonhalt64))) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt41)) :::
    (forever (neg FractalType1v3.TM15.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM809.eqv (pass_no EqvJoin01.TM484.eqv (neg CTLv1.nonhalt24547)))) :::
    (forever (neg CPS_LRU_v4.nonhalt67523)) :::
    (forever (pass_no Eqv_v2.TM1828.eqv (neg FractalType1v2.nonhalt14))) :::
    (forever (pass_no EqvJoin01.TM810.eqv (pass_no EqvJoin01.TM495.eqv (neg CTLv1.nonhalt24116)))) :::
    (forever (pass_no Eqv_v2.TM2387.eqv (neg CTLv2_Tail.nonhalt665))) :::
    (forever (pass_no EqvJoin01.TM811.eqv (pass_no EqvJoin01.TM496.eqv (neg TCv1_Part01.tm9)))) :::
    (forever (pass_no EqvJoin01.TM812.eqv (pass_no EqvJoin01.TM501.eqv (neg RWL_mod_v4.nonhalt75699)))) :::
    (forever (pass_no EqvJoin01.TM813.eqv (pass_no EqvJoin01.TM502.eqv (pass_no EqvJoin04.TM4567.eqv (neg CTLv1.nonhalt24116))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm281)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4412.eqv (neg Indv3_Part04.nonhalt1158))) :::
    (forever (pass_no EqvJoin03.TM3471.eqv (pass_no EqvJoin04.TM5038.eqv (neg CTLv1.nonhalt22400)))) :::
    (forever (pass_no Eqv_v2.TM851.eqv (pass_no EqvJoin02.TM2660.eqv (pass_no EqvJoin04.TM4728.eqv (neg SOC_2_3_v1.TM74.nonhalt))))) :::
    (one (pass EqvJoin01.TM1140.eqv (at_slot (slot RWLAccHaltv3_Part02.tm347))) eq_refl) :::
    (forever (neg SOBCv3.TM18.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt64100)) :::
    (forever (pass_no EqvJoin01.TM1037.eqv (neg NG_v1_Part02.nonhalt12440))) :::
    (forever (pass_no EqvJoin01.TM1130.eqv (pass_no EqvJoin01.TM586.eqv (neg NG_v1_Part01.nonhalt11379)))) :::
    (forever (pass_no EqvJoin01.TM1141.eqv (pass_no EqvJoin01.TM856.eqv (neg NG_v1_Part01.nonhalt11774)))) :::
    (forever (pass_no EqvJoin01.TM920.eqv (pass_no EqvJoin02.TM2131.eqv (neg CTLv1.nonhalt37636)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4611.eqv) (neg IndSBCv1.nonhalt10))) :::
    (forever (neg IndSBCv1.nonhalt10)) :::
    (forever (neg SBCv3.TM57.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4612.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4611.eqv) (neg IndSBCv1.nonhalt10)))) :::
    (forever (pass_no EqvJoin04.TM4932.eqv (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4903.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4611.eqv) (neg IndSBCv1.nonhalt10)))) :::
    (forever (pass_no EqvJoin04.TM4802.eqv (pass_no EqvJoin04.TM4932.eqv (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2021.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4611.eqv) (neg IndSBCv1.nonhalt10)))) :::
    (forever (pass_no Eqv_v2.TM1049.eqv (neg IndSBCv1.nonhalt10))) :::
    (forever (pass_no Eqv_v2.TM2292.eqv (neg SBCv3.TM57.nonhalt))) :::
    (forever (neg IndSBCv1.nonhalt2)) :::
    (forever (pass_no EqvJoin04.TM4613.eqv (neg IndSBCv1.nonhalt2))) :::
    (forever (neg SBCv3.TM52.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3472.eqv (neg SBCv3.TM52.nonhalt))) :::
    (one (pass Eqv_v3.TM420.eqv (pass Eqv.TM61.eqv (pass (@iff_sym _ _ Eqv_v2.TM2629.eqv) (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt))))))) eq_refl) :::
    (one (pass Eqv_v2.TM2111.eqv (pos PR_ChaoticBell4.TM4.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM1456.eqv (pass Eqv_v3.TM420.eqv (pass Eqv.TM61.eqv (pass (@iff_sym _ _ Eqv_v2.TM2629.eqv) (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt)))))))) eq_refl) :::
    (one (pass Eqv_v2.TM60.eqv (pass Eqv_v3.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt)))) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt57343)) :::
    (forever (neg FARv1_Part01.nonhalt24)) :::
    k15124 :::
    (one (pass Eqv_v3.TM469.eqv (root k15124)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM814.eqv (neg NG_v1_Part02.nonhalt12466))) :::
    k15127 :::
    (forever (neg RWL_mod_v4.nonhalt73020)) :::
    (forever (neg CTLv2_Part09.nonhalt559)) :::
    (one (pass EqvJoin01.TM526.eqv (at_slot (slot RRBAHaltv1_Short.tm82))) eq_refl) :::
    k15131 :::
    k15132 :::
    k15133 :::
    (one (pass Eqv_Misc_v2.TM73.eqv (root (one (pos Fast13.TM13.halt) eq_refl))) eq_refl) :::
    (forever (neg TCv1_Part01.tm195)) :::
    (forever (pass_no EqvJoin04.TM4413.eqv (neg TCv1_Part01.tm195))) :::
    (forever (neg CTLv2_Part09.nonhalt520)) :::
    (forever (neg CTLv2_Part09.nonhalt556)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2686)) eq_refl) :::
    (forever (neg FIB.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5129.eqv (neg FIB.TM6.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm25)) eq_refl) :::
    (one (pass EqvJoin04.TM4414.eqv (at_slot (slot RWLAccHaltv2_First.tm25))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12364)) :::
    (forever (neg FractalMisc.TM19.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt7492)) :::
    (forever (pass_no EqvJoin03.TM3473.eqv (neg NG_v1_Part01.nonhalt7492))) :::
    (forever (pass_no EqvJoin01.TM815.eqv (neg CTLv1.nonhalt37636))) :::
    (forever (neg NG_v1_Part02.nonhalt12431)) :::
    (forever (pass_no EqvJoin04.TM4415.eqv (neg NG_v1_Part02.nonhalt12431))) :::
    (forever (neg NG_v1_Part01.nonhalt12071)) :::
    (forever (pass_no EqvJoin03.TM3474.eqv (neg NG_v1_Part01.nonhalt12071))) :::
    (forever (pass_no Eqv_v2.TM2321.eqv (neg FARv1_Part01.nonhalt68))) :::
    (forever (neg RRBAv4.tm1903)) :::
    (forever (neg NG_v1_Part01.nonhalt12047)) :::
    (one (at_slot (slot RWLAccHaltv1.tm77)) eq_refl) :::
    (forever (neg CTLv1.nonhalt20007)) :::
    (forever (pass_no EqvJoin01.TM367.eqv (pass_no EqvJoin04.TM4415.eqv (neg NG_v1_Part02.nonhalt12431)))) :::
    (forever (pass_no EqvJoin04.TM4416.eqv (neg NG_v1_Part02.nonhalt12431))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5140.eqv) (pass_no EqvJoin04.TM4551.eqv (neg BECv1_6x2_solved.nonhalt121)))) :::
    (forever (neg NG_v1_Part01.nonhalt7407)) :::
    (forever (neg CTLv1.nonhalt23795)) :::
    (forever (neg NG_v1_Part01.nonhalt9746)) :::
    (forever (neg RWL_mod_v4.nonhalt69858)) :::
    (forever (pass_no EqvJoin01.TM921.eqv (neg NG_v1_Part01.nonhalt12229))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm330)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1981.eqv (neg RWL_mod_v5_Part05.nonhalt77290))) :::
    (forever (pass_no EqvJoin01.TM1289.eqv (pass_no EqvJoin03.TM3171.eqv (neg RWL_mod_v5_Part05.nonhalt77290)))) :::
    (forever (pass_no Eqv_v3.TM457.eqv (neg FARv1_Part01.nonhalt17))) :::
    (forever (neg FARv1_Part01.nonhalt17)) :::
    (forever (neg CTLv2_Part03.nonhalt213)) :::
    (forever (neg CTLv2_Part08.nonhalt505)) :::
    (forever (pass_no EqvJoin03.TM3475.eqv (neg CTLv2_Part09.nonhalt520))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm312)) eq_refl) :::
    (one (pass EqvJoin04.TM4417.eqv (at_slot (slot RWLAccHaltv3_Part01.tm312))) eq_refl) :::
    (one (pass Eqv_Misc.TM4.eqv (root k1971)) eq_refl) :::
    (one (pass Eqv_v3.TM322.eqv (pass Eqv_Misc.TM4.eqv (root k1971))) eq_refl) :::
    (forever (neg LongLoopv2.TM15.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM149.eqv (neg Others_v1.TM25.nonhalt))) :::
    (forever (neg Others_v1.TM25.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76606)) :::
    (forever (neg NG_v1_Part02.nonhalt12774)) :::
    (forever (neg Loop4Mono.TM53.nonhalt)) :::
    k15184 :::
    (forever (pass_no EqvJoin04.TM4934.eqv (neg CTLv1.nonhalt10519))) :::
    (forever (pass_no EqvJoin03.TM3476.eqv (pass_no EqvJoin04.TM4934.eqv (neg CTLv1.nonhalt10519)))) :::
    (forever (neg HLv1_native.nonhalt10)) :::
    (forever (neg Loop4Mono.TM26.nonhalt)) :::
    (forever (neg Sk17.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11058)) :::
    (forever (neg Sk17.Skelet17_v8.nonhalt)) :::
    (forever (neg Sk17.TM8.nonhalt)) :::
    (forever (neg Loop4Mono.TM9.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4418.eqv (neg Loop4Mono.TM9.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1118.eqv (neg NG_v1_Part01.nonhalt10555))) :::
    (one (pass EqvJoin01.TM1275.eqv (at_slot (slot RWLAccHaltv3_Part02.tm497))) eq_refl) :::
    (forever (neg FIBv2.TM1.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76997)) :::
    (forever (pass_no EqvJoin04.TM5200.eqv (neg RWL_mod_v5_Part03.nonhalt76871))) :::
    (forever (neg RWL_mod_v4.nonhalt68558)) ::: nilC).
Qed.

Lemma part010
    (k15247 : Known (TM_from_str (List.nth 46 block010 "")))
    (k15265 : Known (TM_from_str (List.nth 64 block010 "")))
    (k15269 : Known (TM_from_str (List.nth 68 block010 "")))
    (k15286 : Known (TM_from_str (List.nth 85 block010 ""))) : Covers (List.map TM_from_str block010).
Proof.
  exact (
    (forever (neg CTLv1.nonhalt17990)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM643.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2790.eqv) (pass_no Eqv_v2.TM2353.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2603.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1621.eqv) (neg SBCv2_6x2_solved.nonhalt4))))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75993)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76007)) :::
    (forever (neg NG_v1_Part02.nonhalt13174)) :::
    (forever (pass_no EqvJoin04.TM4419.eqv (neg RWL_mod_v5_First.nonhalt76007))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75869)) :::
    (forever (pass_no EqvJoin01.TM368.eqv (neg RWL_mod_v5_First.nonhalt75993))) :::
    (forever (pass_no EqvJoin01.TM369.eqv (neg RWL_mod_v5_First.nonhalt76007))) :::
    (forever (pass_no EqvJoin03.TM3477.eqv (neg RWL_mod_v5_First.nonhalt75869))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76031)) :::
    (forever (pass_no EqvJoin03.TM3478.eqv (neg RWL_mod_v5_First.nonhalt75869))) :::
    (one (at_slot (slot RWLAccHaltv5.tm305)) eq_refl) :::
    (one (pass EqvJoin04.TM4420.eqv (at_slot (slot RWLAccHaltv1.tm112))) eq_refl) :::
    (one (pass EqvJoin04.TM4421.eqv (at_slot (slot RWLAccHaltv2_First.tm18))) eq_refl) :::
    (one (pass EqvJoin03.TM3479.eqv (at_slot (slot RWLAccHaltv1.tm2426))) eq_refl) :::
    (one (pass EqvJoin04.TM4422.eqv (at_slot (slot RWLAccHaltv2_First.tm18))) eq_refl) :::
    (one (pass EqvJoin03.TM3480.eqv (at_slot (slot RWLAccHaltv1.tm2426))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM523.eqv (neg Sk17.TM5.nonhalt))) :::
    (one (pass EqvJoin04.TM4423.eqv (at_slot (slot RWLAccHaltv1.tm690))) eq_refl) :::
    (forever (neg SBCv4.TM13.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5130.eqv (neg SOC_2_4_v3.TM117.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2583.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2584.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (neg BECv4.TM6.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm665)) eq_refl) :::
    (one (pos CubicCupHalt_halt26.halt26) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1194.eqv (neg M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.nonhalt))) :::
    (one (pos BECv10.TM5.halt) eq_refl) :::
    (one (pass Eqv_v3.TM558.eqv (pos BECv10.TM5.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM605.eqv (pos BECv10.TM5.halt)) eq_refl) :::
    (forever (neg CTLv1.nonhalt21503)) :::
    (forever (neg NG_v1_Part01.nonhalt9564)) :::
    (forever (neg CTLv1.nonhalt18427)) :::
    (forever (pass_no EqvJoin03.TM3481.eqv (neg CTLv1.nonhalt18427))) :::
    (forever (pass_no EqvJoin01.TM370.eqv (neg CTLv1.nonhalt18427))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76732)) :::
    tree15239 :::
    (forever (pass_no EqvJoin01.TM955.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1047.eqv) (pass_no EqvJoin01.TM509.eqv (neg NG_v1_Part03.nonhalt13646))))) :::
    (forever (pass_no Eqv_v2.TM2497.eqv (neg FIB.TM13.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4629.eqv (pass_no Eqv_v2.TM2497.eqv (neg FIB.TM13.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4424.eqv) (pass_no Eqv_v2.TM2487.eqv (neg FractalType1v1_6x2_solved.nonhalt35)))) :::
    (one (pass EqvJoin04.TM5146.eqv (pass EqvJoin01.TM659.eqv (at_slot (slot RWLAccHaltv3_Part01.tm240)))) eq_refl) :::
    (one (pass EqvJoin04.TM4905.eqv (pass (@iff_sym _ _ EqvJoin03.TM3506.eqv) (pass EqvJoin01.TM1020.eqv (at_slot (slot RWLAccHaltv3_Part01.tm28))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2487.eqv (neg FractalType1v1_6x2_solved.nonhalt35))) :::
    k15247 :::
    (forever (neg RRBAv4.tm862)) :::
    (forever (neg Loop4SSv1.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3482.eqv (neg Loop4SSv1.TM4.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1497)) eq_refl) :::
    (one (pass EqvJoin03.TM3483.eqv (at_slot (slot RWLAccHaltv1.tm1497))) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt58693)) :::
    (forever (neg CTLv1.nonhalt23949)) :::
    (forever (pass_no Eqv_v2.TM2128.eqv (neg RWLAcc_v2_Part01.nonhalt35))) :::
    (forever (pass_no Eqv_v2.TM2563.eqv (neg IndSBCv1.nonhalt77))) :::
    (forever (neg Indv3_Part01.nonhalt142)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468)))) :::
    (forever (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468))) :::
    (forever (pass_no EqvJoin01.TM992.eqv (pass_no EqvJoin02.TM2109.eqv (neg NG_v1_Part01.nonhalt8468)))) :::
    (forever (pass_no EqvJoin04.TM5121.eqv (neg CTLv2_Part09.nonhalt526))) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4843.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin03.TM3888.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm282))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4425.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4843.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498)))) eq_refl) :::
    k15265 :::
    (forever (pass_no Eqv_v2.TM673.eqv (pass_no Eqv_v3.TM445.eqv (neg PR_TranslatedCounter.TM2.nonhalt)))) :::
    (one (pass Eqv_v3.TM444.eqv (root k15265)) eq_refl) :::
    (forever (neg PR_TranslatedCounter.TM1.nonhalt)) :::
    k15269 :::
    (forever (pass_no EqvJoin01.TM817.eqv (neg NG_v1_Part01.nonhalt10079))) :::
    (forever (neg BGASv2.TM23.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm18)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3484.eqv (neg Indv3_Part01.nonhalt122))) :::
    (forever (pass_no EqvJoin03.TM3485.eqv (neg Indv3_Part01.nonhalt122))) :::
    (forever (neg CTLv1.nonhalt21799)) :::
    (forever (neg CTLv1.nonhalt20957)) :::
    (forever (neg CTLv1.nonhalt20349)) :::
    (forever (pass_no EqvJoin01.TM993.eqv (neg CTLv2_Part02.nonhalt75))) :::
    (one (pass EqvJoin02.TM1851.eqv (at_slot (slot RWLAccHaltv3_Part01.tm281))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4426.eqv (neg NG_v1_Part01.nonhalt11812))) :::
    (forever (pass_no EqvJoin03.TM3486.eqv (neg RWL_mod_v5_Part04.nonhalt77125))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm181)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1132.eqv (neg Indv4_Part02.nonhalt23))) :::
    (forever (pass_no EqvJoin01.TM1285.eqv (neg RWL_mod_v5_Part03.nonhalt76870))) :::
    (forever (pass_no Eqv_v2.TM539.eqv (neg RRBAv3.tm479))) :::
    k15286 :::
    (one (pos PR_SOMDC23Halt.TM3.halt) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13001)) :::
    (one (pass Eqv_v2.TM563.eqv (pos PR_ChaoticBell4.TM5.halt)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3487.eqv (neg BECv1_6x2_solved.nonhalt84))) :::
    (one (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))) eq_refl) :::
    (forever (neg SBCv3.TM41.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3492.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))) :::
    (forever (neg M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12453)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm57)) eq_refl) :::
    (one (pos CounterClass3v1.TM4.halt) eq_refl) :::
    (forever (neg Skelet1_v2.nonhalt)) :::
    (one (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4428.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1100.eqv (neg TCv1_Part01.tm94))) :::
    (forever (pass_no Eqv_v2.TM1685.eqv (neg FARv2.nonhalt1))) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4429.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4431.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4432.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4803.eqv (pass_no Eqv_v2.TM1685.eqv (neg FARv2.nonhalt1)))) :::
    (forever (neg NG_v1_Part02.nonhalt12758)) :::
    (forever (pass_no EqvJoin04.TM4938.eqv (neg NG_v1_Part02.nonhalt12758))) :::
    (forever (pass_no EqvJoin03.TM3488.eqv (neg NG_v1_Part02.nonhalt12758))) :::
    (forever (neg CPS_LRU_v4.nonhalt60541)) :::
    (forever (pass_no EqvJoin03.TM3489.eqv (pass_no EqvJoin04.TM4938.eqv (neg NG_v1_Part02.nonhalt12758)))) :::
    (one (pass Eqv_v2.TM897.eqv (at_slot (slot UBRRBAHaltv1.tm11))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1073.eqv) (pass_no EqvJoin03.TM3713.eqv (neg IndBGAS_Part01.nonhalt105)))) :::
    (forever (pass_no EqvJoin01.TM1142.eqv (pass_no EqvJoin04.TM4565.eqv (neg Indv3_Part03.nonhalt745)))) :::
    (forever (pass_no EqvJoin01.TM1155.eqv (pass_no EqvJoin04.TM4654.eqv (neg Indv3_Part03.nonhalt745)))) :::
    (forever (pass_no EqvJoin01.TM1143.eqv (pass_no EqvJoin02.TM1446.eqv (neg Indv3_Part03.nonhalt745)))) :::
    (forever (pass_no EqvJoin03.TM3490.eqv (neg SBCv3.TM41.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3491.eqv (neg SBCv3.TM41.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4435.eqv (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))) :::
    (forever (pass_no EqvJoin04.TM4437.eqv (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no EqvJoin03.TM3493.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3492.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no EqvJoin04.TM4438.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))) :::
    (forever (pass_no Eqv_v2.TM1328.eqv (neg CGASv1.nonhalt41))) :::
    (one (pos M_1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LAHHH.halt) eq_refl) ::: nilC).
Qed.

Lemma part009
    (k6663 : Known (TM_from_str (List.nth 22 block059 "")))
    (k15423 : Known (TM_from_str (List.nth 93 block009 ""))) : Covers (List.map TM_from_str block009).
Proof.
  exact (
    (forever (pass_no EqvJoin03.TM3494.eqv (neg NG_v1_Part02.nonhalt12758))) :::
    (forever (pass_no Eqv_v3.TM170.eqv (pass_no Eqv_v3.TM171.eqv (neg SOMDC_Class1.TM50.nonhalt)))) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4430.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4433.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4434.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4627.eqv (pass_no EqvJoin01.TM1100.eqv (neg TCv1_Part01.tm94)))) :::
    (forever (pass_no Eqv_v2.TM1363.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2089.eqv) (pass_no Eqv_v2.TM328.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM884.eqv) (pass_no EqvJoin04.TM4616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))))))))) :::
    (forever (pass_no EqvJoin01.TM1282.eqv (neg NG_v1_Part01.nonhalt11450))) :::
    (forever (pass_no EqvJoin03.TM3495.eqv (neg SBCv3.TM41.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3496.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3492.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no Eqv.TM16.eqv (neg LongLoopv2.TM14.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3497.eqv (neg SBCv3.TM41.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3498.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3492.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no EqvJoin04.TM5091.eqv (neg SBCv3.TM41.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4614.eqv (pass_no EqvJoin04.TM5091.eqv (neg SBCv3.TM41.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4615.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1854.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4937.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4617.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4936.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt)))))) :::
    (forever (pass_no EqvJoin02.TM1852.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4615.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1854.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4937.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt)))))))) :::
    (forever (pass_no EqvJoin02.TM1853.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1854.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4937.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt)))))) :::
    (forever (pass_no EqvJoin04.TM4616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4936.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4937.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no EqvJoin02.TM1855.eqv (pass_no EqvJoin04.TM4616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))))))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77004)) :::
    (forever (neg Loop3v2.TM13.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt9134)) :::
    (forever (pass_no EqvJoin04.TM5154.eqv (neg CTLv1.nonhalt18421))) :::
    (forever (pass_no EqvJoin04.TM4439.eqv (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (neg LongLoopv2.TM14.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3499.eqv (neg SBCv3.TM41.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3500.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3492.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM248.eqv (pass_no Eqv.TM16.eqv (neg LongLoopv2.TM14.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4440.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))) :::
    (forever (pass_no EqvJoin03.TM3501.eqv (neg SBCv3.TM41.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4441.eqv (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no EqvJoin03.TM3502.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3492.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no EqvJoin04.TM4442.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))) :::
    (forever (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt))) :::
    (forever (neg SBCv2.nonhalt21)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4933.eqv) (pass_no EqvJoin04.TM4932.eqv (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt))))) :::
    (forever (pass_no EqvJoin02.TM1856.eqv (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM1857.eqv (neg SBCv2.nonhalt21))) :::
    (forever (pass_no Eqv_v2.TM1817.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5167.eqv) (pass_no EqvJoin04.TM4932.eqv (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt)))))) :::
    (one (pass Eqv.TM61.eqv (pass (@iff_sym _ _ Eqv_v2.TM2629.eqv) (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt)))))) eq_refl) :::
    (one (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM2473.eqv (pass Eqv.TM61.eqv (pass (@iff_sym _ _ Eqv_v2.TM2629.eqv) (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt))))))) eq_refl) :::
    (one (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt)))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM456.eqv (pass_no Eqv_v3.TM457.eqv (neg FARv1_Part01.nonhalt17)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5167.eqv) (pass_no EqvJoin04.TM4932.eqv (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM146.eqv (pass_no EqvJoin02.TM1856.eqv (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1045.eqv (pass_no EqvJoin02.TM1857.eqv (neg SBCv2.nonhalt21)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM543.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4933.eqv) (pass_no EqvJoin04.TM4932.eqv (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1122.eqv) (pass_no EqvJoin03.TM3503.eqv (neg SBCv3.TM57.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM435.eqv (neg SBCv2.nonhalt21))) :::
    (forever (neg Sk17.TM5.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76774)) :::
    (forever (neg NG_v1_Part01.nonhalt11409)) :::
    (forever (neg CTLv1.nonhalt23760)) :::
    (forever (neg NG_v1_Part01.nonhalt11064)) :::
    (forever (pass_no EqvJoin01.TM956.eqv (neg CTLv1.nonhalt10243))) :::
    (forever (neg IndBECv1.BL.nonhalt14)) :::
    (forever (neg IndBECv1.BL.nonhalt13)) :::
    (forever (neg FARv1_Part01.nonhalt103)) :::
    (forever (neg CGASv1.nonhalt48)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm63)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4443.eqv (neg RWL_mod_v4.nonhalt73241))) :::
    (forever (pass_no EqvJoin04.TM4444.eqv (neg RWL_mod_v4.nonhalt73241))) :::
    (forever (pass_no EqvJoin03.TM3504.eqv (neg NG_v1_Part01.nonhalt9965))) :::
    (forever (pass_no Eqv_v2.TM2016.eqv (neg RRBAv1_Part01.tm86))) :::
    (forever (pass_no EqvJoin03.TM3505.eqv (pass_no Eqv_v2.TM2016.eqv (neg RRBAv1_Part01.tm86)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3507.eqv) (pass_no Eqv_v2.TM127.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM290.eqv) (pass_no EqvJoin04.TM4622.eqv (neg FractalType1v1_6x2_solved.nonhalt75)))))) :::
    (forever (pass_no Eqv_v2.TM24.eqv (pass_no EqvJoin02.TM2062.eqv (neg FractalType6.TM8.nonhalt)))) :::
    (forever (neg Indv4_Part02.nonhalt18)) :::
    (one (pass EqvJoin01.TM1020.eqv (at_slot (slot RWLAccHaltv3_Part01.tm28))) eq_refl) :::
    (one (pass Eqv_RegularPairs.TM100.eqv (root k6663)) eq_refl) :::
    (forever (neg PR_Sk1Class1.TM3.nonhalt)) :::
    (forever (neg CTLv2_Part03.nonhalt299)) :::
    (forever (neg TCv1_Part01.tm63)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76733)) :::
    (forever (pass_no Eqv_v2.TM127.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM290.eqv) (pass_no EqvJoin04.TM4622.eqv (neg FractalType1v1_6x2_solved.nonhalt75))))) :::
    (forever (pass_no EqvJoin03.TM3508.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3507.eqv) (pass_no Eqv_v2.TM127.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM290.eqv) (pass_no EqvJoin04.TM4622.eqv (neg FractalType1v1_6x2_solved.nonhalt75))))))) :::
    (forever (neg Indv3_Part03.nonhalt772)) :::
    (forever (neg Indv3_Part01.nonhalt140)) :::
    (forever (pass_no EqvJoin03.TM3509.eqv (neg Indv3_Part03.nonhalt772))) :::
    (forever (pass_no EqvJoin02.TM1858.eqv (neg Indv3_Part01.nonhalt140))) :::
    (forever (pass_no EqvJoin03.TM3510.eqv (neg Indv3_Part01.nonhalt140))) :::
    (forever (pass_no EqvJoin01.TM1204.eqv (neg CTLv1.nonhalt24452))) :::
    (forever (pass_no EqvJoin04.TM5148.eqv (neg NG_v1_Part03.nonhalt13442))) :::
    (forever (neg RWL_mod_v4.nonhalt75440)) :::
    (forever (neg Indv6.tm345)) :::
    (forever (neg CTLv1.nonhalt24531)) :::
    k15423 :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt597)) :::
    (forever (neg NG_v1_Part02.nonhalt13124)) :::
    (forever (pass_no EqvJoin04.TM4630.eqv (neg FractalType1v1_6x2_solved.nonhalt75))) :::
    (forever (neg M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM778.eqv (pass_no Eqv_v3.TM566.eqv (pass_no Eqv_v2.TM2618.eqv (neg Loop3v2.TM42.nonhalt))))) :::
    (forever (neg PR_BellLike.TM1.nonhalt)) :::
    (forever (neg FractalType4.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1859.eqv (neg FractalType4.TM4.nonhalt))) :::
    (forever (neg FractalType4.TM5.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12700)) :::
    (forever (neg NG_v1_Part01.nonhalt10138)) :::
    (forever (neg CPS_LRU_v4.nonhalt63449)) :::
    (forever (pass_no EqvJoin01.TM371.eqv (pass_no EqvJoin03.TM3489.eqv (pass_no EqvJoin04.TM4938.eqv (neg NG_v1_Part02.nonhalt12758))))) :::
    (forever (neg SOC199.TM135.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM884.eqv (neg NG_v1_Part01.nonhalt9945))) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt17)) :::
    (forever (pass_no EqvJoin03.TM3511.eqv (neg IndBECv1.Eat1Digit.nonhalt17))) :::
    (forever (pass_no EqvJoin04.TM4632.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM290.eqv) (pass_no EqvJoin04.TM4622.eqv (neg FractalType1v1_6x2_solved.nonhalt75))))) :::
    (forever (pass_no EqvJoin01.TM372.eqv (neg CPS_LRU_v4.nonhalt60541))) :::
    (forever (pass_no EqvJoin01.TM373.eqv (pass_no EqvJoin03.TM3488.eqv (neg NG_v1_Part02.nonhalt12758)))) :::
    (forever (pass_no EqvJoin01.TM374.eqv (neg NG_v1_Part02.nonhalt12758))) :::
    (forever (pass_no EqvJoin01.TM375.eqv (pass_no EqvJoin04.TM4938.eqv (neg NG_v1_Part02.nonhalt12758)))) :::
    (forever (pass_no EqvJoin01.TM885.eqv (neg CTLv1.nonhalt12116))) :::
    (forever (pass_no EqvJoin01.TM376.eqv (pass_no EqvJoin03.TM3494.eqv (neg NG_v1_Part02.nonhalt12758)))) :::
    (forever (pass_no Eqv_v2.TM1493.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4937.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM1627.eqv (pass_no EqvJoin02.TM1855.eqv (pass_no EqvJoin04.TM4616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM287.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4936.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM98.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1854.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4937.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM884.eqv) (pass_no EqvJoin04.TM4616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM782.eqv) (pass_no EqvJoin02.TM1852.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4615.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1854.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4937.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM1975.eqv (pass_no EqvJoin02.TM1853.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24))))))))) :::
    (forever (pass_no Eqv_v2.TM2059.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4617.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4936.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM495.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4615.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1854.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4937.eqv) (pass_no EqvJoin04.TM4935.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5151.eqv) (neg SBCv3.TM41.nonhalt)))))))) :::
    (forever (pass_no Eqv_v2.TM2532.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1517.eqv) (pass_no EqvJoin04.TM4656.eqv (pass_no Eqv_v2.TM1896.eqv (pass_no EqvJoin04.TM4436.eqv (pass_no Eqv_v2.TM572.eqv (neg SBCv2.nonhalt24)))))))) :::
    (forever (neg BC.TM11.nonhalt)) :::
    (forever (neg BC.TM12.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM850.eqv) (pass_no EqvJoin04.TM4614.eqv (pass_no EqvJoin04.TM5091.eqv (neg SBCv3.TM41.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM428.eqv) (pass_no EqvJoin04.TM5091.eqv (neg SBCv3.TM41.nonhalt)))) :::
    (forever (neg CTLv1.nonhalt11693)) :::
    (forever (pass_no EqvJoin04.TM4804.eqv (pass_no Eqv_v2.TM24.eqv (pass_no EqvJoin02.TM2062.eqv (neg FractalType6.TM8.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1019.eqv (neg FractalType6.TM8.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1017.eqv) (pass_no EqvJoin02.TM2061.eqv (neg FractalType6.TM8.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3513.eqv) (pass_no Eqv_v2.TM2240.eqv (neg HLv2_Part02.nonhalt65)))) :::
    (forever (pass_no EqvJoin03.TM3512.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3513.eqv) (pass_no Eqv_v2.TM2240.eqv (neg HLv2_Part02.nonhalt65))))) :::
    (forever (pass_no Eqv_v2.TM2240.eqv (neg HLv2_Part02.nonhalt65))) :::
    (forever (pass_no EqvJoin01.TM818.eqv (neg RWL_mod_v5_Part03.nonhalt76984))) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm707)) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt555)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75991)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76004)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76207)) :::
    (one (pass EqvJoin03.TM3514.eqv (at_slot (slot RWLAccHaltv3_Part01.tm114))) eq_refl) :::
    (forever (neg FARv1_Part02.nonhalt133)) :::
    (forever (pass_no Eqv_v3.TM209.eqv (neg FractalType7.TM5.nonhalt))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm104)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1101.eqv (neg RWL_mod_v3.nonhalt59944))) :::
    (one (pass Eqv_v2.TM228.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm5))) eq_refl) :::
    (forever (neg Sk17.TM2.nonhalt)) :::
    (forever (neg HLv2_Part01.nonhalt40)) :::
    (forever (pass_no EqvJoin03.TM3515.eqv (neg HLv2_Part01.nonhalt40))) :::
    (forever (neg TCv1_Part01.tm16)) :::
    (forever (neg HLv2_Part01.nonhalt5)) :::
    (forever (neg BECv1_6x2_solved.nonhalt49)) :::
    (forever (neg SBCv3.TM130.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3571.eqv) (neg CPS_LRU_v4.nonhalt69109))) :::
    (forever (pass_no EqvJoin03.TM3516.eqv (neg SBCv2_6x2_solved.nonhalt113))) :::
    (forever (pass_no EqvJoin02.TM1860.eqv (pass_no EqvJoin03.TM3516.eqv (neg SBCv2_6x2_solved.nonhalt113)))) :::
    (forever (pass_no EqvJoin03.TM3517.eqv (neg SBCv2_6x2_solved.nonhalt113))) :::
    (forever (neg NG_v1_Part02.nonhalt12596)) ::: nilC).
Qed.

Lemma part008 : Covers (List.map TM_from_str block008).
Proof.
  exact (
    (forever (pass_no EqvJoin03.TM3518.eqv (neg RWL_mod_v5_First.nonhalt75991))) :::
    (forever (pass_no EqvJoin03.TM3519.eqv (neg RWL_mod_v5_First.nonhalt76004))) :::
    (forever (pass_no Eqv_v2.TM2470.eqv (pass_no Eqv_v3.TM309.eqv (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm756)) eq_refl) :::
    (forever (neg Indv4_Part03.nonhalt56)) :::
    (forever (pass_no EqvJoin01.TM1156.eqv (pass_no EqvJoin01.TM541.eqv (neg Indv3_Part03.nonhalt741)))) :::
    (one (pos TetraBell.TM5.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv4_Part02.tm255)) eq_refl) :::
    (forever (neg SBCv3.TM111.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM76.eqv) (pass_no (@iff_sym _ _ Eqv.TM75.eqv) (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt))))))) :::
    (forever (neg CTLv1.nonhalt21812)) :::
    (forever (pass_no EqvJoin03.TM3520.eqv (neg CTLv1.nonhalt21812))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1935.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1637.eqv) (pass_no EqvJoin01.TM1324.eqv (neg Indv3_Part03.nonhalt912))))) :::
    (forever (pass_no EqvJoin01.TM1165.eqv (neg Indv3_Part01.nonhalt35))) :::
    (forever (pass_no EqvJoin01.TM1149.eqv (pass_no EqvJoin03.TM3167.eqv (neg Indv3_Part01.nonhalt35)))) :::
    (forever (neg RWL_mod_v3.nonhalt57513)) :::
    (forever (pass_no EqvJoin01.TM377.eqv (neg RWL_mod_v3.nonhalt57513))) :::
    (forever (pass_no EqvJoin04.TM5197.eqv (neg RWL_mod_v3.nonhalt57513))) :::
    (forever (pass_no EqvJoin01.TM378.eqv (pass_no EqvJoin04.TM5197.eqv (neg RWL_mod_v3.nonhalt57513)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1876.eqv) (pass_no EqvJoin01.TM1089.eqv (neg CTLv1.nonhalt9993)))) :::
    (forever (neg IndSBCv1.nonhalt72)) :::
    (forever (neg IndSBCv1.nonhalt74)) :::
    (forever (pass_no EqvJoin04.TM4445.eqv (neg IndSBCv1.nonhalt74))) :::
    (one (pass EqvJoin02.TM1861.eqv (pass EqvJoin04.TM4362.eqv (at_slot (slot RWLAccHaltv1.tm690)))) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt48106)) :::
    (forever (pass_no Eqv_v2.TM1653.eqv (neg Bouncer_v1.TM4.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1246.eqv (neg NG_v1_Part01.nonhalt10274))) :::
    (forever (pass_no EqvJoin01.TM1247.eqv (pass_no EqvJoin04.TM4563.eqv (neg NG_v1_Part01.nonhalt10274)))) :::
    (forever (neg NG_v1_Part03.nonhalt13688)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76314)) :::
    (one (pass Eqv_v2.TM1759.eqv (pos CubicCupHalt_halt1.halt10)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1902.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3653.eqv) (pos CubicCupHalt_halt1.halt12))) eq_refl) :::
    (one (pass EqvJoin01.TM1181.eqv (at_slot (slot RWLAccHaltv1.tm2683))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1060.eqv) (pass_no EqvJoin03.TM3650.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3651.eqv) (neg FractalType5v2.nonhalt4))))) :::
    (forever (pass_no Eqv_v2.TM815.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1947.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3651.eqv) (neg FractalType5v2.nonhalt4))))) :::
    (one (at_slot (slot RWLAccHaltv6.tm149)) eq_refl) ::: nilC).
Qed.

Lemma part007 : Covers (List.map TM_from_str block007).
Proof.
  exact (
    (one (pass EqvJoin04.TM4805.eqv (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966)))) eq_refl) :::
    (one (pass EqvJoin04.TM4939.eqv (pass EqvJoin01.TM1032.eqv (pass EqvJoin04.TM5150.eqv (pass (@iff_sym _ _ EqvJoin01.TM982.eqv) (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966))))))) eq_refl) :::
    (one (pass EqvJoin04.TM4446.eqv (pass EqvJoin04.TM4805.eqv (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1556.eqv (neg FractalType5v2.nonhalt4))) :::
    (one (pass EqvJoin02.TM1862.eqv (pass EqvJoin03.TM3346.eqv (pass EqvJoin04.TM5183.eqv (at_slot (slot RWLAccHaltv1.tm966))))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3522.eqv (neg CTLv1.nonhalt37146))) :::
    (forever (neg NG_v1_Part01.nonhalt9873)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3561.eqv) (neg CTLv1.nonhalt24489))) :::
    (forever (pass_no Eqv_v2.TM2385.eqv (pass_no EqvJoin03.TM3887.eqv (neg FractalType1v5.TM2.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2409.eqv) (pass_no EqvJoin03.TM3649.eqv (neg RRBAv9.tm12)))) :::
    (forever (neg Indv3_Part05.nonhalt1402)) :::
    (forever (pass_no Eqv_v2.TM3.eqv (neg RRBAv4.tm75))) :::
    (forever (pass_no EqvJoin03.TM3523.eqv (neg Indv3_Part05.nonhalt1402))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2418.eqv) (pass_no EqvJoin02.TM2416.eqv (pass_no EqvJoin02.TM1608.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2421.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2422.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (one (at_slot (slot RWLAccHaltv5.tm340)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1088.eqv (pass_no EqvJoin03.TM3237.eqv (neg Indv3_Part04.nonhalt1187)))) :::
    (forever (pass_no EqvJoin04.TM4618.eqv (neg BECv1_6x2_solved.nonhalt23))) :::
    (forever (pass_no Eqv_v3.TM557.eqv (neg Skelet1_v2.nonhalt))) :::
    (forever (neg BECv1_6x2_solved.nonhalt128)) :::
    (forever (pass_no EqvJoin03.TM3524.eqv (pass_no EqvJoin04.TM4618.eqv (neg BECv1_6x2_solved.nonhalt23)))) :::
    (forever (pass_no EqvJoin03.TM3525.eqv (pass_no EqvJoin04.TM4618.eqv (neg BECv1_6x2_solved.nonhalt23)))) :::
    (forever (pass_no EqvJoin04.TM4447.eqv (neg BECv1_6x2_solved.nonhalt128))) :::
    (forever (neg NG_v1_Part01.nonhalt12140)) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt15)) :::
    (forever (pass_no EqvJoin04.TM4952.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (one (pass EqvJoin01.TM886.eqv (at_slot (slot RWLAccHaltv5.tm409))) eq_refl) :::
    (forever (neg IndBECv1.Others.nonhalt35)) :::
    (forever (neg BECv8.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM909.eqv (pass_no EqvJoin04.TM5031.eqv (neg BECv1_6x2_solved.nonhalt66)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2253.eqv) (pass_no EqvJoin03.TM4164.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4153.eqv) (pass_no Eqv_v2.TM2183.eqv (neg BECv1_6x2_solved.nonhalt77)))))) :::
    (forever (pass_no Eqv_v2.TM1506.eqv (pass_no EqvJoin03.TM2967.eqv (neg BECv1_6x2_solved.nonhalt66)))) :::
    (forever (pass_no Eqv_v2.TM19.eqv (neg SBCv8.TM18.nonhalt))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76943)) :::
    (forever (neg FractalType4.TM2.nonhalt)) ::: nilC).
Qed.

Lemma part006
    (k15580 : Known (TM_from_str (List.nth 14 block006 "")))
    (k15599 : Known (TM_from_str (List.nth 33 block006 "")))
    (k4175 : Known (TM_from_str (List.nth 2 block080 ""))) : Covers (List.map TM_from_str block006).
Proof.
  exact (
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1923.eqv) (pass_no EqvJoin04.TM4618.eqv (neg BECv1_6x2_solved.nonhalt23)))) :::
    (forever (pass_no Eqv_v2.TM2342.eqv (pass_no EqvJoin04.TM4447.eqv (neg BECv1_6x2_solved.nonhalt128)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2461.eqv) (pass_no EqvJoin03.TM3525.eqv (pass_no EqvJoin04.TM4618.eqv (neg BECv1_6x2_solved.nonhalt23))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2403.eqv) (pass_no EqvJoin03.TM3524.eqv (pass_no EqvJoin04.TM4618.eqv (neg BECv1_6x2_solved.nonhalt23))))) :::
    (forever (pass_no EqvJoin01.TM922.eqv (neg NG_v1_Part01.nonhalt10899))) :::
    (forever (pass_no Eqv_v2.TM2095.eqv (pass_no EqvJoin03.TM2968.eqv (neg BECv1_6x2_solved.nonhalt66)))) :::
    (one (pass EqvJoin04.TM4448.eqv (at_slot (slot RWLAccHaltv2_Last.tm216))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM994.eqv (neg TCv1_Part01.tm218))) :::
    (forever (pass_no EqvJoin03.TM3526.eqv (pass_no EqvJoin01.TM994.eqv (neg TCv1_Part01.tm218)))) :::
    (forever (pass_no EqvJoin03.TM3527.eqv (pass_no EqvJoin01.TM994.eqv (neg TCv1_Part01.tm218)))) :::
    (forever (pass_no EqvJoin02.TM1863.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2585.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm101)) eq_refl) :::
    (forever (neg CTLv1.nonhalt20290)) :::
    k15580 :::
    (forever (pass_no EqvJoin03.TM3528.eqv (neg CTLv1.nonhalt20290))) :::
    (forever (pass_no EqvJoin04.TM5050.eqv (neg CTLv1.nonhalt20290))) :::
    (forever (pass_no EqvJoin01.TM1315.eqv (neg RWL_mod_v4.nonhalt68822))) :::
    (forever (pass_no EqvJoin01.TM923.eqv (neg NG_v1_Part01.nonhalt8186))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM672.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3626.eqv) (neg FARv4.nonhalt44)))) :::
    (forever (pass_no EqvJoin03.TM3529.eqv (neg RRBAv4.tm1469))) :::
    (forever (pass_no EqvJoin03.TM3530.eqv (neg RRBAv4.tm655))) :::
    (forever (neg SOC_3_6_v1.TM4.nonhalt)) :::
    (forever (neg LongAccv1_Part01_tm1.tm1)) :::
    (forever (pass_no Eqv_v3.TM264.eqv (neg SOC_2_5_v2.TM91.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm53)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt))))) :::
    (one (pos CubicCupHaltFast.halt38) eq_refl) :::
    (one (pass EqvJoin01.TM957.eqv (pass (@iff_sym _ _ EqvJoin03.TM3861.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm498)))) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt55639)) :::
    (one (pass EqvJoin01.TM888.eqv (at_slot (slot RWLAccHaltv3_Part01.tm154))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3531.eqv (neg HLv2_Part01.nonhalt40))) :::
    (forever (pass_no EqvJoin03.TM3532.eqv (neg HLv2_Part01.nonhalt40))) :::
    k15599 :::
    (forever (pass_no EqvJoin02.TM1864.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28)))) :::
    (forever (neg BGASv2.TM24.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4951.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4892.eqv) (pass_no EqvJoin04.TM4891.eqv (neg CTLv1.nonhalt24724))))) :::
    (forever (pass_no EqvJoin01.TM997.eqv (pass_no EqvJoin01.TM1226.eqv (neg Indv3_Part05.nonhalt1463)))) :::
    (forever (pass_no EqvJoin01.TM958.eqv (neg TCv1_Part01.tm248))) :::
    (forever (neg IndBECv1.Others.nonhalt29)) :::
    (one (pass Eqv_v2.TM601.eqv (root k4175)) eq_refl) :::
    (forever (neg Indv3_Part03.nonhalt645)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76023)) :::
    (forever (pass_no EqvJoin01.TM998.eqv (neg NG_v1_Part02.nonhalt13088))) ::: nilC).
Qed.

Lemma part005
    (k15614 : Known (TM_from_str (List.nth 4 block005 "")))
    (k15618 : Known (TM_from_str (List.nth 8 block005 "")))
    (k15580 : Known (TM_from_str (List.nth 14 block006 "")))
    (k15659 : Known (TM_from_str (List.nth 49 block005 "")))
    (k12672 : Known (TM_from_str (List.nth 83 block024 ""))) : Covers (List.map TM_from_str block005).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv5.tm400)) eq_refl) :::
    (one (pass EqvJoin03.TM3533.eqv (at_slot (slot RWLAccHaltv5.tm400))) eq_refl) :::
    (forever (neg CTLv1.nonhalt20463)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt180)) :::
    k15614 :::
    (forever (neg RWL_mod_v5_First.nonhalt75837)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm225)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1111.eqv (neg RWL_mod_v5_First.nonhalt76239))) :::
    k15618 :::
    (forever (neg TCv1_Part01.tm112)) :::
    (forever (neg Indv7.tm52)) :::
    (forever (neg NG_v1_Part03.nonhalt13569)) :::
    (forever (neg NG_v1_Part01.nonhalt10664)) :::
    (forever (neg NG_v1_Part02.nonhalt13384)) :::
    (forever (pass_no EqvJoin01.TM379.eqv (neg Indv7.tm52))) :::
    (forever (pass_no EqvJoin01.TM380.eqv (neg TCv1_Part01.tm112))) :::
    (forever (pass_no EqvJoin03.TM3534.eqv (neg RWL_mod_v5_First.nonhalt75837))) :::
    (forever (neg NG_v1_Part01.nonhalt11916)) :::
    (forever (pass_no EqvJoin01.TM381.eqv (pass_no EqvJoin03.TM3534.eqv (neg RWL_mod_v5_First.nonhalt75837)))) :::
    (forever (pass_no EqvJoin03.TM3535.eqv (neg RWL_mod_v5_First.nonhalt75837))) :::
    (forever (neg Indv5_Part01.nonhalt37)) :::
    (forever (pass_no EqvJoin03.TM3536.eqv (neg SBCv4.TM13.nonhalt))) :::
    (forever (neg SBCv4.TM11.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11678)) :::
    (forever (pass_no EqvJoin04.TM4449.eqv (neg NG_v1_Part01.nonhalt11678))) :::
    (forever (neg RRBAv3.tm285)) :::
    (one (pass Eqv_v2.TM1311.eqv (root k15580)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2551.eqv (neg SBCv4.TM10.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM215.eqv) (pass_no EqvJoin02.TM1428.eqv (neg SBCv4.TM10.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM18.eqv) (pass_no EqvJoin03.TM3629.eqv (neg SBCv4.TM10.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1658.eqv (neg SBCv2_6x2_solved.nonhalt36))) :::
    (forever (pass_no EqvJoin04.TM4619.eqv (pass_no Eqv_v2.TM1658.eqv (neg SBCv2_6x2_solved.nonhalt36)))) :::
    (forever (neg RWL_mod_v4.nonhalt75338)) :::
    (forever (pass_no EqvJoin03.TM3537.eqv (neg RWL_mod_v5_Part03.nonhalt76951))) :::
    (forever (pass_no Eqv_v2.TM1405.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4387.eqv) (pass_no Eqv_v2.TM2118.eqv (neg IndSBCv1.nonhalt27))))) :::
    (forever (neg RWL_mod_v4.nonhalt75469)) :::
    (forever (pass_no Eqv_v3.TM171.eqv (neg SOMDC_Class1.TM50.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM169.eqv (pass_no Eqv_v3.TM170.eqv (pass_no Eqv_v3.TM171.eqv (neg SOMDC_Class1.TM50.nonhalt))))) :::
    (forever (neg SOC_2_5_v2.TM95.nonhalt)) :::
    (forever (neg SOBCv3.TM14.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3539.eqv (neg HLv2_Part01.nonhalt5))) :::
    (forever (pass_no EqvJoin03.TM3540.eqv (neg HLv2_Part01.nonhalt5))) :::
    (forever (pass_no EqvJoin02.TM1865.eqv (pass_no EqvJoin03.TM3540.eqv (neg HLv2_Part01.nonhalt5)))) :::
    (forever (neg NG_v1_Part01.nonhalt11787)) :::
    (one (pass EqvJoin02.TM1866.eqv (at_slot (slot UBRRBAHaltv2.tm87))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm417)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2625)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3541.eqv (neg RWL_mod_v5_First.nonhalt75837))) :::
    (forever (neg CTLv1.nonhalt20096)) :::
    k15659 :::
    (one (pass Eqv_v3.TM163.eqv (root k15659)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4546.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28)))) :::
    (forever (neg CTLv1.nonhalt1809)) :::
    (one (pass EqvJoin01.TM1038.eqv (at_slot (slot RWLAccHaltv5.tm177))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt8927)) :::
    (one (pass EqvJoin04.TM4450.eqv (at_slot (slot RWLAccHaltv5.tm415))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1178.eqv (neg NG_v1_Part03.nonhalt13545))) :::
    (one (pass EqvJoin02.TM1867.eqv (at_slot (slot RWLAccHaltv5.tm415))) eq_refl) :::
    (one (pass EqvJoin04.TM5137.eqv (at_slot (slot RWLAccHaltv5.tm415))) eq_refl) :::
    (one (pass EqvJoin02.TM1868.eqv (at_slot (slot RWLAccHaltv5.tm415))) eq_refl) :::
    (one (pass Eqv_v3.TM356.eqv (pass Eqv_v3.TM597.eqv (pass Eqv_v2.TM1393.eqv (pos PR_SOBL.TM1.halt)))) eq_refl) :::
    (forever (neg SBCv7.TM32.nonhalt)) :::
    (one (pass Eqv_v2.TM359.eqv (pass Eqv_v3.TM540.eqv (root k12672))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM157.eqv (neg CounterClass2v3.nonhalt))) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4806.eqv) (pass Eqv_v2.TM2572.eqv (at_slot (slot RWLAccHaltv3_Part03.tm673)))) eq_refl) :::
    (one (pass Eqv_v2.TM2572.eqv (at_slot (slot RWLAccHaltv3_Part03.tm673))) eq_refl) :::
    tree15676 :::
    (forever (pass_no EqvJoin04.TM4451.eqv (neg Loop4Mono.TM9.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1133.eqv (neg RWL_mod_v5_First.nonhalt76465))) :::
    (forever (neg IndSBCv1.nonhalt75)) :::
    (forever (pass_no EqvJoin01.TM924.eqv (neg NG_v1_Part01.nonhalt11501))) ::: nilC).
Qed.

Lemma part004
    (k15691 : Known (TM_from_str (List.nth 10 block004 ""))) : Covers (List.map TM_from_str block004).
Proof.
  exact (
    (one (pass EqvJoin01.TM819.eqv (at_slot (slot RWLAccHaltv1.tm156))) eq_refl) :::
    (one (pass EqvJoin01.TM820.eqv (pass EqvJoin03.TM2864.eqv (at_slot (slot RWLAccHaltv1.tm156)))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76643)) :::
    (forever (pass_no Eqv_v2.TM133.eqv (neg BGASv2.TM27.nonhalt))) :::
    (one (pass Eqv_v2.TM499.eqv (at_slot (slot RRBAHaltv1_Short.tm4))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM959.eqv (neg CPS_LRU_v4.nonhalt63951))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1843.eqv) (pass_no EqvJoin04.TM4894.eqv (pass_no Eqv_v2.TM873.eqv (neg SBCv2_6x2_solved.nonhalt23))))) :::
    (one (at_slot (slot RWLAccHaltv6.tm42)) eq_refl) :::
    (one (pass EqvJoin04.TM4511.eqv (at_slot (slot RWLAccHaltv6.tm42))) eq_refl) :::
    (one (pass EqvJoin01.TM733.eqv (at_slot (slot RWLAccHaltv5.tm366))) eq_refl) :::
    k15691 :::
    (forever (pass_no Eqv_v2.TM1084.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4658.eqv) (neg SBCv3.TM103.nonhalt)))) :::
    (forever (neg LongAccv1_Part02_tm30.tm30)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76126)) :::
    (forever (neg FARv4.nonhalt80)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt25)) :::
    (forever (pass_no EqvJoin01.TM925.eqv (neg CTLv1.nonhalt11648))) :::
    (forever (neg FIB.TM9.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3542.eqv (neg SOC_3_3_v2.TM48.nonhalt))) :::
    (one (pass EqvJoin01.TM1157.eqv (pass EqvJoin01.TM800.eqv (at_slot (slot RWLAccHaltv1.tm2606)))) eq_refl) :::
    (one (pass EqvJoin01.TM1158.eqv (pass EqvJoin01.TM801.eqv (at_slot (slot RWLAccHaltv1.tm1801)))) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm41.tm49)) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin04.TM4547.eqv) (pos CubicCupHalt_halt1.halt35)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm98)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM590.eqv (pass_no Eqv_v2.TM967.eqv (neg LongLoopv3_TM16_TM16.TM16.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM967.eqv (neg LongLoopv3_TM16_TM16.TM16.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM262.eqv) (pass_no Eqv_v3.TM590.eqv (pass_no Eqv_v2.TM967.eqv (neg LongLoopv3_TM16_TM16.TM16.nonhalt))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm653)) eq_refl) :::
    (forever (neg BMO9.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4452.eqv (neg CSv1.TM17.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4960.eqv) (neg CSv1.TM53.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4453.eqv (neg CSv1.TM12.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4961.eqv) (neg CSv1.TM52.nonhalt))) :::
    (one (pass EqvJoin04.TM5202.eqv (at_slot (slot RWLAccHaltv1.tm272))) eq_refl) :::
    (one (pass EqvJoin03.TM3543.eqv (pass EqvJoin04.TM5202.eqv (at_slot (slot RWLAccHaltv1.tm272)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2611)) eq_refl) :::
    (forever (neg Loop4Mono.TM38.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13590)) :::
    (one (pos CubicCupHaltFast.halt36) eq_refl) :::
    (one (pos CubicCupHaltFast.halt37) eq_refl) ::: nilC).
Qed.

Lemma part003
    (k15725 : Known (TM_from_str (List.nth 4 block003 "")))
    (k15754 : Known (TM_from_str (List.nth 33 block003 "")))
    (k15756 : Known (TM_from_str (List.nth 35 block003 "")))
    (k15760 : Known (TM_from_str (List.nth 39 block003 "")))
    (k15766 : Known (TM_from_str (List.nth 45 block003 "")))
    (k15773 : Known (TM_from_str (List.nth 52 block003 "")))
    (k15807 : Known (TM_from_str (List.nth 86 block003 "")))
    (k15835 : Known (TM_from_str (List.nth 114 block003 "")))
    (k15838 : Known (TM_from_str (List.nth 117 block003 "")))
    (k8344 : Known (TM_from_str (List.nth 34 block048 ""))) : Covers (List.map TM_from_str block003).
Proof.
  exact (
    (one (pass EqvJoin03.TM3544.eqv (pos CubicCupHalt_halt26.halt26)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt72566)) :::
    (forever (neg IndBGAS_Part02.nonhalt32)) :::
    (one (pass EqvJoin01.TM1040.eqv (at_slot (slot RWLAccHaltv1.tm2687))) eq_refl) :::
    k15725 :::
    (forever (neg NG_v1_Part03.nonhalt13661)) :::
    (forever (neg RRBAv4.tm245)) :::
    (forever (pass_no Eqv_v3.TM546.eqv (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt)))))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77139)) :::
    (forever (neg FARv4.nonhalt92)) :::
    (forever (pass_no Eqv_v3.TM516.eqv (neg FARv4.nonhalt92))) :::
    (forever (neg FractalType3.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3545.eqv (neg FractalType3.TM11.nonhalt))) :::
    (forever (neg IndBGAS_Part01.nonhalt55)) :::
    (forever (pass_no EqvJoin03.TM3546.eqv (neg IndBGAS_Part01.nonhalt55))) :::
    (forever (pass_no Eqv.TM106.eqv (neg Loop4v4.TM26.nonhalt))) :::
    (forever (neg Loop4v4.TM26.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76305)) :::
    (forever (neg CPS_LRU_v4.nonhalt68352)) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm245)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76793)) :::
    (forever (neg CTLv2_Part03.nonhalt332)) :::
    (forever (pass_no EqvJoin01.TM382.eqv (pass_no EqvJoin01.TM1194.eqv (neg NG_v1_Part02.nonhalt12465)))) :::
    (forever (neg NG_v1_Part03.nonhalt13629)) :::
    (forever (pass_no EqvJoin04.TM4454.eqv (neg CTLv2_Part03.nonhalt345))) :::
    (forever (pass_no EqvJoin01.TM383.eqv (neg CTLv2_Part03.nonhalt345))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76198)) :::
    (forever (neg CTLv1.nonhalt12225)) :::
    (forever (neg SBCv7.TM13.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM448.eqv (neg Loop4Mono.TM32.nonhalt))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76881)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4520.eqv) (neg RWL_mod_v4.nonhalt74774))) :::
    (forever (neg NG_v1_Part01.nonhalt12356)) :::
    k15754 :::
    (forever (neg FARv1_Part01.nonhalt70)) :::
    k15756 :::
    (one (at_slot (slot RWLAccHaltv5.tm339)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt77)) :::
    (one (pass EqvJoin01.TM384.eqv (at_slot (slot RWLAccHaltv5.tm385))) eq_refl) :::
    k15760 :::
    (forever (pass_no EqvJoin01.TM527.eqv (neg RWL_mod_v5_Part03.nonhalt76949))) :::
    (forever (neg RWL_mod_v4.nonhalt75283)) :::
    (forever (pass_no Eqv_v2.TM1518.eqv (pass_no EqvJoin02.TM1818.eqv (neg RWLAcc_v2_Part01.nonhalt31)))) :::
    (one (pass Eqv_v3.TM511.eqv (pass Eqv_v3.TM512.eqv (pass Eqv_v3.TM513.eqv (root k15766)))) eq_refl) :::
    (one (pass Eqv_v3.TM512.eqv (pass Eqv_v3.TM513.eqv (root k15766))) eq_refl) :::
    k15766 :::
    (forever (pass_no Eqv_v2.TM637.eqv (neg RWLAcc_v2_Part01.nonhalt31))) :::
    (forever (neg CTLCertv1.tm232)) :::
    (forever (pass_no EqvJoin03.TM3547.eqv (neg CTLCertv1.tm232))) :::
    (forever (pass_no EqvJoin01.TM385.eqv (pass_no EqvJoin04.TM4304.eqv (neg CTLv2_Part03.nonhalt345)))) :::
    (forever (neg FARv3.nonhalt249)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm383)) eq_refl) :::
    k15773 :::
    (forever (pass_no EqvJoin01.TM386.eqv (pass_no EqvJoin02.TM1820.eqv (neg CTLv1.nonhalt18510)))) :::
    (forever (pass_no EqvJoin01.TM387.eqv (neg CTLv1.nonhalt18510))) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm249)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76481)) :::
    (forever (neg TCv1_Part01.tm13)) :::
    (forever (neg TCv1_Part01.tm128)) :::
    (forever (neg TCv2_Part02.tm18)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1707)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm779)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt67726)) :::
    (forever (neg NG_v1_Part03.nonhalt13485)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77278)) :::
    (forever (neg NG_v1_Part03.nonhalt13413)) :::
    (forever (neg CTLv1.nonhalt9636)) :::
    (forever (pass_no EqvJoin03.TM3548.eqv (neg NG_v1_Part03.nonhalt13485))) :::
    (forever (neg NG_v1_Part03.nonhalt13457)) :::
    (forever (neg NG_v1_Part01.nonhalt12326)) :::
    (forever (pass_no EqvJoin03.TM3549.eqv (neg NG_v1_Part01.nonhalt12326))) :::
    (forever (pass_no EqvJoin03.TM3550.eqv (neg NG_v1_Part02.nonhalt13276))) :::
    (forever (pass_no EqvJoin01.TM388.eqv (neg NG_v1_Part02.nonhalt13276))) :::
    (forever (pass_no Eqv_v2.TM1645.eqv (neg Loop4v2.TM16.nonhalt))) :::
    (forever (neg Loop4v2.TM50.nonhalt)) :::
    (forever (neg RRBAv4.tm1649)) :::
    (forever (neg FARv4.nonhalt2)) :::
    (one (pass Eqv_v2.TM1772.eqv (pass EqvJoin03.TM3035.eqv (pass Eqv_v2.TM1998.eqv (at_slot (slot UBRRBAHaltv1.tm59))))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1944.eqv (neg Indv1.nonhalt891))) :::
    (forever (neg IndBGAS_Part01.nonhalt58)) :::
    (forever (neg IndBGAS_Part02.nonhalt22)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm666)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1209.eqv (neg NG_v1_Part01.nonhalt12275))) :::
    (one (pass EqvJoin01.TM389.eqv (pass EqvJoin01.TM1017.eqv (at_slot (slot RWLAccHaltv3_Part02.tm576)))) eq_refl) :::
    (forever (neg CTLv1.nonhalt38485)) :::
    (forever (pass_no EqvJoin02.TM1869.eqv (neg NG_v1_Part01.nonhalt11008))) :::
    k15807 :::
    (forever (pass_no EqvJoin01.TM821.eqv (neg TCv1_Part01.tm80))) :::
    (forever (neg CTLv1.nonhalt10848)) :::
    (forever (pass_no EqvJoin01.TM1196.eqv (pass_no EqvJoin02.TM1682.eqv (neg CTLv1.nonhalt10643)))) :::
    (forever (pass_no EqvJoin03.TM3551.eqv (pass_no EqvJoin01.TM1196.eqv (pass_no EqvJoin02.TM1682.eqv (neg CTLv1.nonhalt10643))))) :::
    (forever (pass_no EqvJoin01.TM1021.eqv (neg CTLv1.nonhalt24779))) :::
    (forever (pass_no EqvJoin01.TM1022.eqv (neg RWL_mod_v4.nonhalt75178))) :::
    (forever (pass_no EqvJoin01.TM1023.eqv (pass_no EqvJoin02.TM2793.eqv (neg CTLv1.nonhalt24779)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1890.eqv) (neg BLECv1.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM734.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2010.eqv) (neg RWL_mod_v4.nonhalt75667)))) :::
    (forever (pass_no EqvJoin02.TM1870.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28)))) :::
    (forever (pass_no EqvJoin02.TM1871.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28)))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt253)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt283)) :::
    (forever (neg NG_v1_Part01.nonhalt9612)) :::
    (forever (pass_no EqvJoin02.TM1872.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1890.eqv) (neg BLECv1.TM6.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM857.eqv (neg RWL_mod_v5_Part04.nonhalt77277))) :::
    (forever (pass_no Eqv_v2.TM677.eqv (neg IndSBCv1.nonhalt87))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM445.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4745.eqv) (pass_no Eqv_v2.TM310.eqv (neg IndSBCv1.nonhalt87))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76637)) :::
    (forever (pass_no EqvJoin02.TM1873.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28)))) :::
    (forever (pass_no EqvJoin02.TM1874.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4548.eqv) (neg FARv4.nonhalt28)))) :::
    (forever (pass_no EqvJoin04.TM4807.eqv (neg BECv4.TM6.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1009.eqv (neg SOBCv13.TM12.nonhalt))) :::
    (forever (neg Indv3_Part05.nonhalt1583)) :::
    (forever (pass_no EqvJoin04.TM4455.eqv (neg BECv1_6x2_solved.nonhalt49))) :::
    (forever (pass_no Eqv_v2.TM1978.eqv (neg RWLAcc_v2_Part01.nonhalt42))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77242)) :::
    k15835 :::
    (one (pos SOBCv5.TM12.halt) eq_refl) :::
    (one (pos Tern33.TM33.halt) eq_refl) :::
    k15838 :::
    (forever (pass_no EqvJoin01.TM1400.eqv (neg Indv7.tm144))) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm189)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1399.eqv (pass_no EqvJoin02.TM2427.eqv (neg Indv7.tm144)))) :::
    (forever (neg Indv7.tm133)) :::
    (forever (neg Indv7.tm134)) :::
    (forever (neg TCv1_Part01.tm96)) :::
    (forever (pass_no EqvJoin03.TM3552.eqv (neg Indv7.tm133))) :::
    (forever (pass_no EqvJoin01.TM824.eqv (pass_no EqvJoin03.TM4181.eqv (neg TCv1_Part01.tm80)))) :::
    (forever (pass_no EqvJoin02.TM1875.eqv (pass_no EqvJoin02.TM1940.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1936.eqv) (neg RWL_mod_v5_Part04.nonhalt77273))))) :::
    (forever (neg CTLv1.nonhalt18306)) :::
    (one (pass Eqv_v3.TM270.eqv (pass Eqv_Misc.TM45.eqv (pass Eqv_v3.TM496.eqv (pass Eqv_v3.TM497.eqv (root k8344))))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12522)) ::: nilC).
Qed.

Lemma part002
    (k15857 : Known (TM_from_str (List.nth 6 block002 "")))
    (k15911 : Known (TM_from_str (List.nth 60 block002 "")))
    (k15914 : Known (TM_from_str (List.nth 63 block002 "")))
    (k15967 : Known (TM_from_str (List.nth 116 block002 "")))
    (k8344 : Known (TM_from_str (List.nth 34 block048 "")))
    (k9156 : Known (TM_from_str (List.nth 3 block044 "")))
    (k6476 : Known (TM_from_str (List.nth 9 block060 "")))
    (k13746 : Known (TM_from_str (List.nth 59 block019 "")))
    (k6420 : Known (TM_from_str (List.nth 119 block061 ""))) : Covers (List.map TM_from_str block002).
Proof.
  exact (
    (one (pos SOBCv8.TM7.halt) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68585)) :::
    (forever (neg CTLv1.nonhalt12343)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt116)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt140)) :::
    (forever (neg NG_v1_Part02.nonhalt13069)) :::
    k15857 :::
    (forever (pass_no EqvJoin01.TM999.eqv (neg NG_v1_Part01.nonhalt9788))) :::
    (forever (pass_no EqvJoin01.TM1089.eqv (neg CTLv1.nonhalt9993))) :::
    (forever (neg NG_v1_Part01.nonhalt10344)) :::
    (forever (neg NG_v1_Part01.nonhalt12128)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt57)) :::
    (one (pass EqvJoin01.TM1090.eqv (at_slot (slot RWLAccHaltv6.tm111))) eq_refl) :::
    (forever (neg SOCv2_6x2_solved.nonhalt14)) :::
    (forever (neg NG_v1_Part01.nonhalt10182)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt214)) :::
    (forever (pass_no EqvJoin01.TM1054.eqv (neg NG_v1_Part01.nonhalt10718))) :::
    (forever (neg CGASv1.nonhalt21)) :::
    (forever (pass_no EqvJoin04.TM5008.eqv (neg CGASv1.nonhalt21))) :::
    (forever (neg Indv3_Part03.nonhalt701)) :::
    (forever (pass_no EqvJoin01.TM1380.eqv (neg NG_v1_Part01.nonhalt10470))) :::
    (forever (neg NG_v1_Part01.nonhalt9685)) :::
    (forever (neg CPS_LRU_v4.nonhalt65675)) :::
    (one (pass EqvJoin01.TM1250.eqv (pass EqvJoin01.TM948.eqv (at_slot (slot RWLAccHaltv6.tm21)))) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt97)) :::
    (forever (pass_no EqvJoin01.TM735.eqv (neg RWL_mod_v4.nonhalt75667))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75819)) :::
    (forever (neg TCv1_Part01.tm89)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1891.eqv) (neg NG_v1_Part02.nonhalt12531))) :::
    (forever (pass_no EqvJoin01.TM391.eqv (neg RWL_mod_v5_First.nonhalt76036))) :::
    (forever (neg CPS_LRU_v3.nonhalt49238)) :::
    (one (pass EqvJoin01.TM825.eqv (at_slot (slot RWLAccHaltv1.tm1879))) eq_refl) :::
    (one (pass Eqv_v2.TM504.eqv (pass EqvJoin04.TM4291.eqv (pos CubicCupHalt_halt1.halt35))) eq_refl) :::
    (one (pass EqvJoin01.TM392.eqv (pass EqvJoin03.TM3233.eqv (at_slot (slot RWLAccHaltv1.tm647)))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12418)) :::
    (forever (neg NG_v1_Part01.nonhalt9343)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm570)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm626)) eq_refl) :::
    (forever (neg CTLv1.nonhalt20228)) :::
    (forever (neg CPS_LRU_v4.nonhalt67342)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1952.eqv) (pass_no EqvJoin02.TM1836.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5075.eqv) (neg SOCv2_6x2_solved.nonhalt112))))) :::
    (forever (pass_no Eqv_v2.TM1132.eqv (neg SOC_2_5_v1_First.TM74.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1116.eqv (pass_no EqvJoin02.TM1837.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4324.eqv) (pass_no EqvJoin04.TM4900.eqv (pass_no Eqv_v2.TM990.eqv (neg SOCv2_6x2_solved.nonhalt0))))))) :::
    (forever (neg SOC_2_5_v1_First.TM81.nonhalt)) :::
    (forever (neg Loop4Mono.TM36.nonhalt)) :::
    (forever (neg Loop4Mono.TM37.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76154)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76952)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2042.eqv) (pass_no EqvJoin02.TM1839.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3290.eqv) (pass_no EqvJoin04.TM4973.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))))))) :::
    (forever (pass_no EqvJoin02.TM1877.eqv (neg RWL_mod_v2.nonhalt32595))) :::
    (forever (neg NG_v1_Part01.nonhalt12158)) :::
    (forever (neg CPS_LRU_v4.nonhalt68786)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM697.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1764.eqv) (neg SBCv1_6x2_solved.nonhalt209)))) :::
    (one (pass EqvJoin02.TM1878.eqv (at_slot (slot RWLAccHaltv3_Part03.tm699))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm578)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75663)) :::
    (forever (pass_no EqvJoin03.TM3553.eqv (neg IndBECv1.Bell.nonhalt1))) :::
    (forever (neg CTLv1.nonhalt21924)) :::
    (forever (neg IndBECv1.Others.nonhalt37)) :::
    (forever (pass_no Eqv_v2.TM861.eqv (neg IndBECv1.Eat1Digit.nonhalt6))) :::
    k15911 :::
    (forever (neg NG_v1_Part02.nonhalt12409)) :::
    (forever (pass_no Eqv_v2.TM1384.eqv (neg SOBCv9.TM2.nonhalt))) :::
    k15914 :::
    (forever (neg IndBECv1.Others.nonhalt17)) :::
    (forever (neg NG_v1_Part01.nonhalt8968)) :::
    (forever (pass_no EqvJoin04.TM5039.eqv (neg NG_v1_Part01.nonhalt9343))) :::
    (forever (pass_no EqvJoin03.TM3554.eqv (pass_no EqvJoin04.TM5039.eqv (neg NG_v1_Part01.nonhalt9343)))) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt5)) :::
    (one (pass EqvJoin01.TM1366.eqv (pass EqvJoin03.TM2860.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94)))))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76435)) :::
    (forever (pass_no EqvJoin01.TM393.eqv (neg NG_v1_Part02.nonhalt13265))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt151)) :::
    (forever (neg Indv3_Part01.nonhalt79)) :::
    (forever (pass_no EqvJoin03.TM3555.eqv (neg Indv3_Part01.nonhalt79))) :::
    (forever (pass_no EqvJoin01.TM394.eqv (pass_no EqvJoin03.TM3372.eqv (neg NG_v1_Part02.nonhalt13265)))) :::
    (forever (pass_no Eqv_v2.TM1777.eqv (neg SBCv1_6x2_solved.nonhalt208))) :::
    (forever (neg NG_v1_Part02.nonhalt13287)) :::
    (forever (pass_no EqvJoin03.TM3556.eqv (neg NG_v1_Part02.nonhalt13287))) :::
    (forever (pass_no Eqv_v2.TM84.eqv (neg SBCv1_6x2_solved.nonhalt64))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt245)) :::
    (forever (pass_no EqvJoin03.TM3557.eqv (pass_no Eqv_v2.TM1598.eqv (neg SBCv1_6x2_solved.nonhalt245)))) :::
    (forever (pass_no EqvJoin01.TM395.eqv (neg Indv3_Part02.nonhalt490))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1628.eqv) (pass_no EqvJoin02.TM1694.eqv (neg SBCv1_6x2_solved.nonhalt208)))) :::
    (one (pass EqvJoin02.TM1912.eqv (pass EqvJoin01.TM962.eqv (at_slot (slot RWLAccHaltv1.tm771)))) eq_refl) :::
    (forever (neg FARv2.nonhalt29)) :::
    (forever (pass_no EqvJoin03.TM3558.eqv (neg RWL_mod_v2.nonhalt32595))) :::
    (one (pass Eqv_v3.TM158.eqv (pos Sk1_106.TM106.halt)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm30)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13454)) :::
    (forever (neg NG_v1_Part03.nonhalt13493)) :::
    (forever (pass_no EqvJoin01.TM1248.eqv (neg Indv3_Part01.nonhalt138))) :::
    (forever (neg Indv3_Part05.nonhalt1490)) :::
    (forever (neg Indv3_Part02.nonhalt346)) :::
    (forever (pass_no EqvJoin01.TM1385.eqv (neg Indv3_Part05.nonhalt1410))) :::
    (forever (pass_no EqvJoin01.TM1382.eqv (pass_no EqvJoin02.TM1645.eqv (neg Indv3_Part01.nonhalt240)))) :::
    (forever (neg Indv3_Part05.nonhalt1554)) :::
    (forever (neg Indv3_Part03.nonhalt699)) :::
    (forever (pass_no EqvJoin01.TM1383.eqv (neg Indv3_Part01.nonhalt240))) :::
    (forever (neg IndSBCv1.nonhalt101)) :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM49.eqv) (pass Eqv_Misc.TM50.eqv (root (one (pass (@iff_sym _ _ Eqv_Misc.TM50.eqv) (pos CCA3.TM1.halt)) eq_refl)))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM396.eqv (neg CTLv1.nonhalt37149))) :::
    (forever (neg CPS_LRU_v4.nonhalt68940)) :::
    (forever (neg NG_v1_Part01.nonhalt8786)) :::
    (forever (pass_no EqvJoin01.TM960.eqv (neg NG_v1_Part02.nonhalt12844))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm144)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12940)) :::
    (forever (pass_no EqvJoin01.TM397.eqv (pass_no EqvJoin01.TM985.eqv (neg Indv3_Part01.nonhalt281)))) :::
    (forever (pass_no EqvJoin01.TM398.eqv (pass_no EqvJoin02.TM1841.eqv (neg CPS_LRU_v4.nonhalt62662)))) :::
    (forever (pass_no EqvJoin01.TM399.eqv (neg CPS_LRU_v4.nonhalt62662))) :::
    (forever (neg CTLv1.nonhalt16472)) :::
    (forever (pass_no Eqv_v2.TM579.eqv (neg M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA.TM1.nonhalt))) :::
    (forever (neg CTLv1.nonhalt19499)) :::
    (forever (pass_no EqvJoin01.TM1102.eqv (pass_no EqvJoin03.TM2808.eqv (neg RWL_mod_v5_First.nonhalt76465)))) :::
    (forever (neg RRBAv4.tm312)) :::
    (forever (neg NG_v1_Part01.nonhalt11324)) :::
    k15967 :::
    (forever (neg IndSBCv1.nonhalt40)) :::
    (forever (neg NG_v1_Part01.nonhalt12018)) :::
    (forever (pass_no EqvJoin01.TM961.eqv (neg CTLv1.nonhalt18638))) :::
    (forever (pass_no Eqv_v2.TM2542.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM608.eqv) (pass_no EqvJoin02.TM1823.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3362.eqv) (pass_no Eqv_v2.TM1833.eqv (neg SBCv1_6x2_solved.nonhalt89))))))) :::
    (forever (neg Loop4v2.TM51.nonhalt)) :::
    (forever (neg SOBCv10.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12826)) :::
    (forever (pass_no EqvJoin03.TM3559.eqv (neg NG_v1_Part02.nonhalt12826))) :::
    (forever (pass_no EqvJoin03.TM3560.eqv (neg NG_v1_Part02.nonhalt12826))) :::
    (forever (neg FARv2.nonhalt31)) :::
    (forever (neg CTLv1.nonhalt21357)) :::
    (one (pass Eqv_Misc.TM45.eqv (pass Eqv_v3.TM496.eqv (pass Eqv_v3.TM497.eqv (root k8344)))) eq_refl) :::
    (one (pass EqvJoin01.TM1219.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086)))) eq_refl) :::
    (one (pass EqvJoin02.TM1409.eqv (pass EqvJoin02.TM2799.eqv (pass (@iff_sym _ _ EqvJoin02.TM1402.eqv) (pass EqvJoin01.TM1219.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086))))))) eq_refl) :::
    (one (pass Eqv_v3.TM269.eqv (pass Eqv_v3.TM270.eqv (pass Eqv_Misc.TM45.eqv (pass Eqv_v3.TM496.eqv (pass Eqv_v3.TM497.eqv (root k8344)))))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13163)) :::
    (forever (neg CTLv1.nonhalt24489)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76965)) :::
    (one (pass EqvJoin01.TM1229.eqv (at_slot (slot RWLAccHaltv1.tm1086))) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13571)) :::
    (forever (neg SBCv3.TM140.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt82)) :::
    (forever (pass_no EqvJoin03.TM3562.eqv (neg SBCv3.TM140.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM787.eqv (neg Loop4v1.TM55.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm976)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4940.eqv (pass_no Eqv_v2.TM787.eqv (neg Loop4v1.TM55.nonhalt)))) :::
    (one (pass EqvJoin03.TM3563.eqv (at_slot (slot RWLAccHaltv1.tm976))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2376.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3336.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1728.eqv) (pass_no EqvJoin04.TM4940.eqv (pass_no Eqv_v2.TM787.eqv (neg Loop4v1.TM55.nonhalt))))))) :::
    (forever (neg Loop4v4.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3564.eqv (neg RWL_mod_v5_Part03.nonhalt76965))) :::
    (forever (pass_no Eqv_v2.TM1344.eqv (neg M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH.nonhalt))) :::
    (forever (neg PR70Mapped.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt8179)) :::
    (one (at_slot (slot RWLAccHaltv7_Part02_tm34.tm34)) eq_refl) :::
    (one (pass EqvJoin01.TM962.eqv (at_slot (slot RWLAccHaltv1.tm771))) eq_refl) :::
    (one (pass EqvJoin01.TM1091.eqv (at_slot (slot RWLAccHaltv1.tm855))) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt56380)) :::
    (forever (pass_no EqvJoin04.TM4457.eqv (neg RWL_mod_v5_First.nonhalt76606))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM997.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2626.eqv) (neg IndSBCv1.nonhalt22)))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt180)) :::
    (forever (neg CPS_LRU_v4.nonhalt61068)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3567.eqv) (neg RWL_mod_v5_First.nonhalt76599))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4297.eqv) (neg SOCv2_6x2_solved.nonhalt48))) :::
    (forever (neg SOCMisc.TM5.nonhalt)) :::
    (forever (neg SOC_3_3_v1.tm29)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1291.eqv) (pass_no EqvJoin03.TM2887.eqv (pass_no Eqv_v2.TM1603.eqv (neg SOC_3_3_v1.tm29))))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1498)) eq_refl) :::
    (forever (neg RRBAv3.tm484)) :::
    (forever (neg IndSBCv1.nonhalt12)) :::
    (forever (pass_no Eqv_v3.TM265.eqv (pass_no Eqv_v3.TM266.eqv (neg SOCMisc.TM5.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4458.eqv) (neg SOC_3_3_v1.tm29))) :::
    (forever (neg SOC_3_3_v3.TM96.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1945.eqv (pass_no Eqv_v3.TM266.eqv (neg SOCMisc.TM5.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4459.eqv) (neg SOC_3_3_v1.tm29))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76920)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm1)) eq_refl) :::
    (forever (neg SOC_3_3_v1.tm56)) :::
    (forever (neg SOC_3_3_v1.tm11)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4460.eqv) (neg SOC_3_3_v1.tm11))) :::
    (one (pass Eqv_v4.TM12.eqv (root k9156)) eq_refl) :::
    (forever (neg SOC_3_3_v1.tm32)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm573)) eq_refl) :::
    (forever (neg SOCSSv3.TM1.nonhalt)) :::
    (forever (neg TCv1_Part01.tm252)) :::
    (forever (neg TCv1_Part01.tm174)) :::
    (forever (pass_no EqvJoin01.TM1198.eqv (neg TCv1_Part01.tm264))) :::
    (forever (pass_no EqvJoin03.TM3565.eqv (pass_no EqvJoin01.TM1198.eqv (neg TCv1_Part01.tm264)))) :::
    (forever (neg SOC_3_4_v1.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3566.eqv (neg NG_v1_Part02.nonhalt12773))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76599)) :::
    (forever (neg TCv2_Part07.tm54)) :::
    (forever (pass_no EqvJoin03.TM3568.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3567.eqv) (neg RWL_mod_v5_First.nonhalt76599)))) :::
    (forever (pass_no EqvJoin03.TM3569.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3567.eqv) (neg RWL_mod_v5_First.nonhalt76599)))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm11)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1832.eqv (neg SOC_3_3_v1.tm12))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2474.eqv) (pass_no EqvJoin02.TM2690.eqv (neg SOC_3_3_v1.tm12)))) :::
    (forever (pass_no Eqv_v2.TM1800.eqv (neg SOC_3_3_v1.tm25))) :::
    (forever (neg CTLv1.nonhalt4731)) :::
    (one (pass Eqv_v2.TM988.eqv (root k6476)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3570.eqv (pass_no EqvJoin01.TM1198.eqv (neg TCv1_Part01.tm264)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4461.eqv) (neg SOC_3_3_v1.tm11))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4462.eqv) (neg SOC_3_3_v1.tm11))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4463.eqv) (neg SOC_3_3_v1.tm11))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4464.eqv) (neg SOC_3_3_v1.tm11))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4465.eqv) (neg SOC_3_3_v1.tm11))) :::
    (one (pass Eqv_v2.TM756.eqv (root k9156)) eq_refl) :::
    (one (pass Eqv_v2.TM138.eqv (pass Eqv_v3.TM353.eqv (root k9156))) eq_refl) :::
    (forever (neg SOC_3_3_v2.TM42.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm193)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4466.eqv) (neg SOC_3_3_v1.tm32))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4467.eqv) (neg SOC_3_3_v1.tm32))) :::
    (forever (neg NG_v1_Part01.nonhalt11193)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt224)) :::
    (forever (neg CPS_LRU_v4.nonhalt69109)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2586.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no Eqv_v2.TM676.eqv (neg IndSBCv1.nonhalt22))) :::
    (forever (pass_no EqvJoin03.TM3572.eqv (neg CPS_LRU_v4.nonhalt61068))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2587.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (one (pass EqvJoin03.TM3573.eqv (at_slot (slot RWLAccHaltv3_Part02.tm657))) eq_refl) :::
    (forever (neg SOC_3_3_v2.TM40.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4468.eqv (neg SOC_3_3_v2.TM40.nonhalt))) :::
    (forever (neg SOC_2_5_v2.TM85.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm491)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM555.eqv (neg SOC_3_3_v3.TM3.nonhalt))) :::
    (forever (neg SOC_3_3_v1.tm38)) :::
    (forever (pass_no EqvJoin01.TM736.eqv (neg NG_v1_Part01.nonhalt9824))) :::
    (one (pass EqvJoin04.TM4469.eqv (at_slot (slot RWLAccHaltv1.tm491))) eq_refl) :::
    (forever (neg SOC_3_3_v3.TM111.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4470.eqv (neg SOC_3_3_v2.TM40.nonhalt))) :::
    (one (pass EqvJoin01.TM1121.eqv (pass (@iff_sym _ _ EqvJoin04.TM4881.eqv) (pass EqvJoin01.TM1161.eqv (pass EqvJoin02.TM2661.eqv (at_slot (slot RWLAccHaltv3_Part01.tm190)))))) eq_refl) :::
    (one (pass EqvJoin03.TM3574.eqv (at_slot (slot RWLAccHaltv3_Part02.tm657))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1977.eqv) (pass Eqv_v3.TM634.eqv (root k13746))) eq_refl) :::
    (one (pass Eqv_v2.TM1016.eqv (root k13746)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2572)) eq_refl) :::
    (forever (neg IndSBCv1.nonhalt24)) :::
    (forever (neg IndSBCv1.nonhalt23)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm638)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12464)) :::
    (forever (neg FARv1_Part01.nonhalt114)) :::
    (one (pass Eqv_v2.TM2570.eqv (pass EqvJoin04.TM4378.eqv (pos CubicCupHalt_halt25.halt25))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2673.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))) :::
    (forever (neg CTLv1.nonhalt40027)) :::
    (forever (pass_no EqvJoin04.TM4471.eqv (neg SOC_3_3_v1.tm56))) :::
    (forever (pass_no EqvJoin04.TM4472.eqv (neg SOC_3_3_v1.tm56))) :::
    (one (pass EqvJoin01.TM1059.eqv (at_slot (slot RWLAccHaltv3_Part02.tm441))) eq_refl) :::
    (one (pass EqvJoin01.TM1060.eqv (at_slot (slot RWLAccHaltv3_Part01.tm246))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75309)) :::
    (forever (neg SOC_3_3_v2.TM43.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4473.eqv (neg SOC_3_3_v2.TM43.nonhalt))) :::
    (one (pass Eqv_v2.TM2328.eqv (root k6420)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM963.eqv (neg TCv1_Part01.tm179))) :::
    (forever (neg FARv1_Part01.nonhalt14)) :::
    (forever (pass_no EqvJoin03.TM3575.eqv (neg IndSBCv1.nonhalt24))) ::: nilC).
Qed.

Lemma part001
    (k16133 : Known (TM_from_str (List.nth 32 block001 "")))
    (k6580 : Known (TM_from_str (List.nth 113 block060 "")))
    (k16176 : Known (TM_from_str (List.nth 75 block001 "")))
    (k9176 : Known (TM_from_str (List.nth 23 block044 "")))
    (k16220 : Known (TM_from_str (List.nth 119 block001 "")))
    (k16313 : Known (TM_from_str (List.nth 212 block001 "")))
    (k16366 : Known (TM_from_str (List.nth 265 block001 ""))) : Covers (List.map TM_from_str block001).
Proof.
  exact (
    (forever (pass_no EqvJoin02.TM1879.eqv (neg NG_v1_Part02.nonhalt12659))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm627)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2406.eqv (neg FractalInv.TM4.nonhalt))) :::
    (forever (neg CTLv1.nonhalt24701)) :::
    (forever (pass_no EqvJoin01.TM926.eqv (neg TCv1_Part01.tm337))) :::
    (one (pass EqvJoin01.TM1042.eqv (at_slot (slot RWLAccHaltv3_Part01.tm172))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10933)) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt7)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77236)) :::
    (forever (neg NG_v1_Part01.nonhalt11486)) :::
    (forever (neg IndSBCv1.nonhalt56)) :::
    (forever (pass_no Eqv_v2.TM2568.eqv (neg IndSBCv1.nonhalt59))) :::
    (forever (neg LongLoopv1.TM8.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt68448)) :::
    (forever (neg CTLv2_Part09.nonhalt512)) :::
    (forever (neg NG_v1_Part01.nonhalt11018)) :::
    (forever (pass_no EqvJoin02.TM1880.eqv (neg NG_v1_Part01.nonhalt11624))) :::
    (forever (pass_no EqvJoin03.TM3576.eqv (neg NG_v1_Part01.nonhalt11018))) :::
    (forever (pass_no EqvJoin04.TM4474.eqv (neg NG_v1_Part01.nonhalt11624))) :::
    (forever (pass_no EqvJoin04.TM5056.eqv (neg NG_v1_Part01.nonhalt11624))) :::
    (forever (pass_no EqvJoin01.TM964.eqv (neg NG_v1_Part01.nonhalt8636))) :::
    (forever (neg NG_v1_Part02.nonhalt12780)) :::
    (forever (pass_no EqvJoin01.TM826.eqv (neg CTLv1.nonhalt10531))) :::
    (forever (pass_no EqvJoin03.TM3577.eqv (pass_no EqvJoin01.TM826.eqv (neg CTLv1.nonhalt10531)))) :::
    (forever (neg Sk1Class1_M5_Binary_early0.TM100.nonhalt)) :::
    (forever (neg Sk1Class1_M5_Binary_early0.TM97.nonhalt)) :::
    (forever (neg Sk1Class1_M5_Binary_entry99.TM99.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4475.eqv) (neg CPS_LRU_v4.nonhalt69121))) :::
    (forever (neg CPS_LRU_v4.nonhalt69121)) :::
    (forever (pass_no EqvJoin04.TM4476.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4475.eqv) (neg CPS_LRU_v4.nonhalt69121)))) :::
    (forever (pass_no EqvJoin01.TM400.eqv (pass_no EqvJoin04.TM5178.eqv (neg NG_v1_Part01.nonhalt11790)))) :::
    (forever (neg CTLv2_Part08.nonhalt411)) :::
    k16133 :::
    (forever (pass_no EqvJoin02.TM1405.eqv (neg CTLv2_Part08.nonhalt407))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm66)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm134)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm811)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm54)) eq_refl) :::
    (one (pass EqvJoin03.TM3578.eqv (at_slot (slot RWLAccHaltv2_First.tm134))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1337)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm13)) eq_refl) :::
    (one (pass Eqv_v2.TM1502.eqv (at_slot (slot RWLAccHaltv8_Part01_tm5_tm6.tm6))) eq_refl) :::
    (one (pass EqvJoin02.TM1882.eqv (at_slot (slot RWLAccHaltv1.tm2519))) eq_refl) :::
    (one (pass EqvJoin02.TM1883.eqv (at_slot (slot RWLAccHaltv2_First.tm145))) eq_refl) :::
    (one (pass EqvJoin02.TM1884.eqv (at_slot (slot RWLAccHaltv2_First.tm26))) eq_refl) :::
    (one (pass EqvJoin02.TM1885.eqv (pass EqvJoin03.TM3382.eqv (at_slot (slot RWLAccHaltv1.tm2519)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm143)) eq_refl) :::
    (one (pass EqvJoin03.TM3579.eqv (at_slot (slot RWLAccHaltv2_First.tm143))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm23)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1215)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm143)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1403.eqv (neg CTLv2_Part08.nonhalt423))) :::
    (forever (pass_no EqvJoin03.TM3580.eqv (pass_no EqvJoin02.TM1403.eqv (neg CTLv2_Part08.nonhalt423)))) :::
    (forever (pass_no EqvJoin02.TM1404.eqv (neg CTLv2_Part08.nonhalt436))) :::
    (forever (pass_no EqvJoin02.TM1410.eqv (pass_no EqvJoin03.TM3043.eqv (neg CTLv2_Part08.nonhalt436)))) :::
    (one (pos CubicMess_v2_TM4a.TM4a.halt) eq_refl) :::
    (one (pos CubicMess_v2_Short.TM4.halt) eq_refl) :::
    (one (pass EqvJoin04.TM4941.eqv (at_slot (slot RWLAccHaltv2_First.tm54))) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt435)) :::
    (forever (pass_no EqvJoin03.TM3581.eqv (neg CTLv2_Part08.nonhalt411))) :::
    (forever (neg Loop4v4.TM14.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1412.eqv (neg CTLv2_Part08.nonhalt438))) :::
    (forever (pass_no EqvJoin02.TM1406.eqv (pass_no EqvJoin04.TM4767.eqv (neg CTLv2_Part08.nonhalt407)))) :::
    (forever (pass_no EqvJoin03.TM3582.eqv (neg Loop4v4.TM14.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1414.eqv (pass_no EqvJoin03.TM3045.eqv (neg CTLv2_Part08.nonhalt438)))) :::
    (forever (pass_no EqvJoin03.TM3583.eqv (pass_no EqvJoin02.TM1406.eqv (pass_no EqvJoin04.TM4767.eqv (neg CTLv2_Part08.nonhalt407))))) :::
    (forever (neg Loop4v4.TM19.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3584.eqv (neg Loop4v4.TM19.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3585.eqv (neg Loop4v4.TM19.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1416.eqv (pass_no EqvJoin04.TM4769.eqv (neg CTLv2_Part08.nonhalt423)))) :::
    (forever (pass_no EqvJoin03.TM3586.eqv (neg Loop4v4.TM19.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1411.eqv (pass_no EqvJoin03.TM3049.eqv (pass_no EqvJoin04.TM4769.eqv (neg CTLv2_Part08.nonhalt423))))) :::
    (forever (pass_no EqvJoin03.TM3587.eqv (neg Loop4v4.TM19.nonhalt))) :::
    (one (pos CubicCapHalt_halt24.halt38) eq_refl) :::
    (one (pass Eqv_v2.TM302.eqv (root k6580)) eq_refl) :::
    k16176 :::
    (forever (pass_no EqvJoin01.TM1112.eqv (neg TCv1_Part01.tm33))) :::
    (forever (neg PR115_119Dispatch.TM116.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11224)) :::
    (forever (pass_no EqvJoin04.TM5092.eqv (neg NG_v1_Part01.nonhalt11224))) :::
    (forever (neg NG_v1_Part01.nonhalt10711)) :::
    (forever (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))) :::
    (forever (pass_no Eqv_v2.TM2635.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))) :::
    (forever (pass_no Eqv_v2.TM1647.eqv (pass_no Eqv_v3.TM455.eqv (neg SOCMisc.TM3.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM835.eqv (neg SOCMisc.TM3.nonhalt))) :::
    (forever (neg SOCMisc.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2589.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no Eqv_v2.TM2686.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))) :::
    (forever (pass_no Eqv_v2.TM2680.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))) :::
    (forever (pass_no Eqv_v3.TM571.eqv (pass_no Eqv_v2.TM1647.eqv (pass_no Eqv_v3.TM455.eqv (neg SOCMisc.TM3.nonhalt))))) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm5)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2590.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (neg SOC_2_4_v5.TM27.nonhalt)) :::
    (one (pass Eqv_v2.TM1316.eqv (root k9176)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2591.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (neg SOC_2_4_v3.TM25.nonhalt)) :::
    (forever (neg LongAccv1_Part01_tm1.tm2)) :::
    (forever (neg SOC_2_4_v3.TM20.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM770.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3317.eqv) (neg SOC_2_4_v6.TM165.nonhalt)))) :::
    (forever (neg SOC_2_4_v5.TM164.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3589.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3588.eqv) (neg SOC_2_4_v3.TM25.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3590.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3588.eqv) (neg SOC_2_4_v3.TM25.nonhalt)))) :::
    (forever (neg SOC_2_4_v5.TM16.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM134.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM17.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM133.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4477.eqv (neg SOC_2_4_v5.TM27.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3591.eqv (neg SOC_2_4_v3.TM133.nonhalt))) :::
    (forever (neg SOC_2_3_v4.TM181.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM387.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4879.eqv) (pass_no Eqv_v2.TM2064.eqv (pass_no EqvJoin03.TM3601.eqv (pass_no Eqv_v2.TM2601.eqv (neg SOC_2_3_v2.TM95.nonhalt))))))) :::
    (one (pass Eqv_v2.TM1330.eqv (pos SOC23_Halt165.TM165.halt)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM337.eqv (neg SOC_2_3_v4.TM149.nonhalt))) :::
    (forever (pass_no Eqv.TM65.eqv (neg SOC_2_3_v4.TM181.nonhalt))) :::
    (one (pos SOC_2_3_v5.TM179.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM48.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM594.eqv) (pass_no Eqv_v2.TM1695.eqv (pass_no Eqv.TM65.eqv (neg SOC_2_3_v4.TM181.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM339.eqv (pass_no Eqv.TM67.eqv (neg SOC_2_3_v4.TM115.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM114.eqv (pass_no Eqv_v3.TM340.eqv (neg SOC_2_3_v4.TM150.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM763.eqv (neg SOC_2_3_v4.TM174.nonhalt))) :::
    (forever (neg SOC_2_3_v3.TM168.nonhalt)) :::
    k16220 :::
    (forever (pass_no Eqv_v3.TM338.eqv (neg SOC_2_3_v4.TM172.nonhalt))) :::
    (forever (pass_no Eqv.TM67.eqv (neg SOC_2_3_v4.TM115.nonhalt))) :::
    (forever (neg SOC_2_3_v4.TM172.nonhalt)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2005.eqv) (pass Eqv_v3.TM568.eqv (pos SOC23_Halt165.TM165.halt))) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM153.nonhalt)) :::
    (forever (neg SOC_2_3_v4.TM149.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm78)) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM150.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM336.eqv (pass_no Eqv.TM65.eqv (neg SOC_2_3_v4.TM181.nonhalt)))) :::
    (forever (neg SOC_2_3_v3.TM147.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3592.eqv) (pass_no Eqv_v2.TM387.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4879.eqv) (pass_no Eqv_v2.TM2064.eqv (pass_no EqvJoin03.TM3601.eqv (pass_no Eqv_v2.TM2601.eqv (neg SOC_2_3_v2.TM95.nonhalt)))))))) :::
    (forever (neg SOC_2_3_v4.TM151.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1810.eqv (neg SOC_2_3_v2.TM154.nonhalt))) :::
    (forever (neg SOC_2_3_v4.TM148.nonhalt)) :::
    (forever (neg SOC_2_3_v4.TM156.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3593.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3588.eqv) (neg SOC_2_4_v3.TM25.nonhalt)))) :::
    (forever (pass_no EqvJoin01.TM737.eqv (neg RWL_mod_v4.nonhalt72326))) :::
    (forever (pass_no EqvJoin01.TM738.eqv (pass_no EqvJoin02.TM2689.eqv (neg RWL_mod_v4.nonhalt72326)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2592.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4723.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2593.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2594.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no Eqv_v2.TM2498.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM593.eqv) (pass_no Eqv_v2.TM784.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt)))))) :::
    (one (pass Eqv_v3.TM328.eqv (pos SOC_2_3_v4.TM102.halt)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM331.eqv (neg SOC_2_3_v4.TM109.nonhalt))) :::
    (one (pass Eqv_v3.TM329.eqv (pos SOC_2_3_v5.TM117.halt)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3594.eqv (neg SOC_2_4_v5.TM164.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3595.eqv (neg SOC_2_3_v2.TM139.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM323.eqv (pass_no Eqv_v3.TM324.eqv (pass_no Eqv_v3.TM325.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM177.eqv (neg SOC_2_3_v2.TM139.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM89.eqv (pass_no Eqv_v3.TM325.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt))))) :::
    (forever (pass_no EqvJoin03.TM3596.eqv (neg SOC_2_3_v1.TM211.nonhalt))) :::
    (forever (neg SOC_2_4_v4.TM230.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM141.nonhalt)) :::
    (one (pass EqvJoin03.TM3597.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94))))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3598.eqv (neg LongAccv1_Part01_tm1.tm2))) :::
    (forever (pass_no EqvJoin04.TM4478.eqv (neg SOC_2_4_v5.TM27.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1476.eqv (neg SOC_2_4_v6.TM165.nonhalt))) :::
    (forever (neg SOC_2_4_v8.TM166.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1887.eqv (pass_no EqvJoin03.TM3594.eqv (neg SOC_2_4_v5.TM164.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3599.eqv (pass_no Eqv_v2.TM1152.eqv (neg SOC_2_4_v5.TM16.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1962.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3588.eqv) (neg SOC_2_4_v3.TM25.nonhalt)))) :::
    (forever (neg SOC_2_4_v3.TM137.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4479.eqv (neg SOC_2_4_v3.TM20.nonhalt))) :::
    (forever (neg SOC_2_4_v6.TM31.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM135.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4480.eqv (neg SOC_2_4_v3.TM141.nonhalt))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt126)) :::
    (forever (pass_no Eqv_v3.TM334.eqv (pass_no Eqv.TM64.eqv (pass_no Eqv.TM65.eqv (neg SOC_2_3_v4.TM181.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM2601.eqv (neg SOC_2_3_v2.TM95.nonhalt))) :::
    (one (pass Eqv_v3.TM326.eqv (pos SOC_2_3_v4.TM119.halt)) eq_refl) :::
    (one (pos SOC_2_3_v4.TM102.halt) eq_refl) :::
    (forever (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt))) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm15_tm15.tm15)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM805.eqv (pass_no Eqv_v3.TM308.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM593.eqv) (pass_no Eqv_v2.TM784.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt))))))) :::
    (one (pass Eqv_v3.TM332.eqv (at_slot (slot LongAccHaltv1_Part01_tm1.tm2))) eq_refl) :::
    (forever (neg RRBAv4.tm1899)) :::
    (one (pass Eqv_v2.TM2209.eqv (at_slot (slot RRBAHaltv1_Short.tm6))) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM97.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1232.eqv (neg SOC_2_3_v4.TM94.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM330.eqv (pass_no Eqv_v3.TM331.eqv (neg SOC_2_3_v4.TM109.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM333.eqv (neg SOC_2_3_v4.TM128.nonhalt))) :::
    (one (at_slot (slot LongAccHaltv1_Part01_tm1.tm2)) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM109.nonhalt)) :::
    (one (pos SOC_2_3_v4.TM119.halt) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM128.nonhalt)) :::
    (one (pass Eqv_v3.TM327.eqv (pass Eqv_v3.TM328.eqv (pos SOC_2_3_v4.TM102.halt))) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM114.nonhalt)) :::
    (one (pass EqvJoin03.TM3600.eqv (pass Eqv_v2.TM2209.eqv (at_slot (slot RRBAHaltv1_Short.tm6)))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM324.eqv (pass_no Eqv_v3.TM325.eqv (pass_no Eqv.TM66.eqv (neg SOC_2_3_v4.TM172.nonhalt))))) :::
    (one (pass Eqv_v2.TM777.eqv (root (one (pos SOC8910.TM9.halt) eq_refl))) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM115.nonhalt)) :::
    (forever (pass_no Eqv.TM64.eqv (pass_no Eqv.TM65.eqv (neg SOC_2_3_v4.TM181.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3601.eqv (pass_no Eqv_v2.TM2601.eqv (neg SOC_2_3_v2.TM95.nonhalt)))) :::
    (one (pos SOC_2_3_v5.TM117.halt) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5057.eqv (neg TCv1_Part01.tm33))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt184)) :::
    (forever (pass_no EqvJoin04.TM4481.eqv (pass_no EqvJoin04.TM5130.eqv (neg SOC_2_4_v3.TM117.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4808.eqv (neg SOC_2_5_v1_First.TM36.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4702.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223)))))) :::
    (forever (pass_no EqvJoin03.TM3602.eqv (pass_no EqvJoin04.TM4808.eqv (neg SOC_2_5_v1_First.TM36.nonhalt)))) :::
    (forever (pass_no EqvJoin03.TM3603.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4702.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no Eqv_v2.TM2300.eqv (pass_no Eqv_WordPairs.TM81.eqv (neg Sk1Machines_v2.TM25.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1567.eqv (neg SOCv1_6x2_solved.nonhalt154))) :::
    (one (pass Eqv_WordPairs.TM91.eqv (root k16313)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2555.eqv (neg SOCv1_6x2_solved.nonhalt166))) :::
    (forever (pass_no Eqv_v2.TM244.eqv (neg SOC_2_5_v2.TM34.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3604.eqv (neg SOC_2_4_v5.TM66.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3605.eqv (neg SOC_2_3_v1.TM211.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM5058.eqv (neg SOC_2_3_v1.TM211.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3606.eqv (neg SOC_2_3_v1.TM211.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4483.eqv (neg SOC_2_4_v5.TM27.nonhalt))) :::
    k16313 :::
    (forever (pass_no Eqv_v2.TM2669.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))) :::
    (forever (pass_no EqvJoin03.TM3607.eqv (neg SOC_2_4_v5.TM66.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4809.eqv (neg SOC_2_4_v5.TM178.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2595.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no Eqv_v2.TM2665.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))) :::
    (forever (pass_no EqvJoin04.TM4484.eqv (neg SOC_2_4_v5.TM27.nonhalt))) :::
    (forever (neg SOC_2_4_v3.TM142.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4810.eqv (neg SOC_2_4_v3.TM56.nonhalt))) :::
    (forever (neg SOC_2_4_v5.TM174.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3608.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4702.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no EqvJoin04.TM4907.eqv (neg SOC_2_4_v5.TM59.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4482.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4702.eqv) (pass_no EqvJoin02.TM2419.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2425.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1893.eqv) (neg SOCv1_6x2_solved.nonhalt223))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2596.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (one (pass EqvJoin01.TM1359.eqv (pass EqvJoin02.TM2666.eqv (pass (@iff_sym _ _ EqvJoin01.TM1370.eqv) (pass EqvJoin03.TM3597.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94)))))))) eq_refl) :::
    (one (pass Eqv_WordPairs.TM92.eqv (root k16313)) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt262)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt31)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4642.eqv) (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) :::
    (forever (pass_no Eqv_v2.TM2646.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1957.eqv) (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (pass_no EqvJoin03.TM3609.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4750.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5011.eqv) (neg SOCv2_6x2_solved.nonhalt13))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1958.eqv) (neg SOCv2_6x2_solved.nonhalt13))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4643.eqv) (pass_no EqvJoin04.TM4641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2005.eqv) (neg SOCv2_6x2_solved.nonhalt19))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt32)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2597.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2598.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162))))))))) :::
    (forever (pass_no EqvJoin03.TM3610.eqv (neg TCv1_Part01.tm33))) :::
    (forever (neg LongAccv1_Part02_tm25.tm25)) :::
    (forever (neg LongAccv1_Part01_tm1.tm18)) :::
    (forever (neg SOC_2_3_v4.TM223.nonhalt)) :::
    (forever (neg LongAccv1_Short.tm23)) :::
    (forever (neg NG_v1_Part01.nonhalt9400)) :::
    (forever (neg CTLv1.nonhalt8454)) :::
    (forever (neg SOC_2_3_v3.TM237.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM241.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4811.eqv (neg SOC_2_4_v5.TM164.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt10665)) :::
    (forever (pass_no EqvJoin04.TM5131.eqv (neg NG_v1_Part01.nonhalt10665))) :::
    (forever (pass_no EqvJoin04.TM4485.eqv (neg NG_v1_Part01.nonhalt10665))) :::
    (forever (neg NG_v1_Part01.nonhalt11184)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5074.eqv) (neg SOCv2_6x2_solved.nonhalt93))) :::
    (forever (neg SOCv2_6x2_solved.nonhalt56)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt108)) :::
    (forever (pass_no EqvJoin03.TM3611.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3612.eqv) (neg CPS_LRU_v4.nonhalt68638)))) :::
    (forever (neg CPS_LRU_v4.nonhalt68638)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1874)) eq_refl) :::
    (one (pass EqvJoin01.TM528.eqv (at_slot (slot RWLAccHaltv1.tm1601))) eq_refl) :::
    (one (pass EqvJoin03.TM3613.eqv (pass EqvJoin01.TM528.eqv (at_slot (slot RWLAccHaltv1.tm1601)))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM3614.eqv (neg NG_v1_Part01.nonhalt11916))) :::
    (forever (pass_no EqvJoin04.TM4954.eqv (neg Loop4v1.TM28.nonhalt))) :::
    k16366 :::
    (forever (pass_no EqvJoin01.TM1311.eqv (neg IndBGAS_Part01.nonhalt88))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2637)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1221.eqv (neg NG_v1_Part03.nonhalt13663))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1410)) eq_refl) :::
    (one (pass EqvJoin04.TM4486.eqv (at_slot (slot RWLAccHaltv1.tm1410))) eq_refl) :::
    (one (pass EqvJoin01.TM1000.eqv (at_slot (slot RWLAccHaltv3_Part02.tm454))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM967.eqv (pass_no EqvJoin01.TM835.eqv (neg FARv3.nonhalt190)))) :::
    (forever (neg NG_v1_Part01.nonhalt7048)) :::
    (forever (pass_no EqvJoin03.TM3615.eqv (neg NG_v1_Part01.nonhalt7048))) :::
    (forever (pass_no EqvJoin03.TM3616.eqv (neg NG_v1_Part01.nonhalt7048))) :::
    (forever (pass_no EqvJoin01.TM927.eqv (neg NG_v1_Part01.nonhalt8160))) :::
    (forever (pass_no EqvJoin01.TM401.eqv (pass_no EqvJoin01.TM921.eqv (neg NG_v1_Part01.nonhalt12229)))) :::
    (one (pass EqvJoin01.TM402.eqv (at_slot (slot RWLAccHaltv3_Part01.tm330))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM828.eqv (neg NG_v1_Part01.nonhalt12280))) :::
    (forever (neg PR143_145BEC.TM145.nonhalt)) :::
    (forever (neg BLECv3x.nonhalt)) :::
    (one (pass Eqv_v3.TM460.eqv (pass Eqv_v3.TM461.eqv (pass Eqv_v3.TM462.eqv (pos Halt_1RB1LB_1RC0RD.halt)))) eq_refl) :::
    (one (pass Eqv_v3.TM461.eqv (pass Eqv_v3.TM462.eqv (pos Halt_1RB1LB_1RC0RD.halt))) eq_refl) :::
    (one (pass Eqv_v3.TM462.eqv (pos Halt_1RB1LB_1RC0RD.halt)) eq_refl) :::
    (one (pos Halt_1RB1LB_1RC0RD.halt) eq_refl) :::
    (forever (neg IndBECv1.BL.nonhalt24)) :::
    (forever (pass_no EqvJoin02.TM1888.eqv (pass_no EqvJoin02.TM1933.eqv (neg NG_v1_Part01.nonhalt10462)))) ::: nilC).
Qed.

Lemma part000
    (k863 : Known (TM_from_str (List.nth 51 block107 "")))
    (k16463 : Known (TM_from_str (List.nth 74 block000 "")))
    (k16482 : Known (TM_from_str (List.nth 93 block000 ""))) : Covers (List.map TM_from_str block000).
Proof.
  exact (
    (forever (pass_no EqvJoin01.TM403.eqv (neg NG_v1_Part01.nonhalt12254))) :::
    (forever (neg RRBAv4.tm1376)) :::
    (forever (neg Loop4Mono.TM21.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1368.eqv (neg Indv3_Part03.nonhalt808))) :::
    (forever (pass_no EqvJoin01.TM1373.eqv (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76010)) :::
    (forever (pass_no EqvJoin04.TM4487.eqv (neg RWL_mod_v5_First.nonhalt76010))) :::
    (forever (pass_no Eqv.TM68.eqv (neg FARv1_Part03_nonhalt139.nonhalt146))) :::
    (forever (pass_no EqvJoin04.TM4942.eqv (neg Indv3_Part04.nonhalt1093))) :::
    (one (pass Eqv_v2.Step3ToStep1.TM3.eqv (root k863)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4488.eqv (pass_no EqvJoin04.TM4942.eqv (neg Indv3_Part04.nonhalt1093)))) :::
    (forever (pass_no EqvJoin04.TM4489.eqv (pass_no EqvJoin04.TM4942.eqv (neg Indv3_Part04.nonhalt1093)))) :::
    (forever (pass_no EqvJoin04.TM5160.eqv (neg CTLv2_Part02.nonhalt110))) :::
    (forever (neg CTLv2_Part02.nonhalt91)) :::
    (forever (pass_no Eqv_v4.TM7.eqv (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1005.eqv (pass_no Eqv_v4.TM8.eqv (neg SBCv8.TM17.nonhalt)))) :::
    (forever (pass_no EqvJoin01.TM742.eqv (neg CPS_LRU_v4.nonhalt65593))) :::
    (forever (neg FractalType1v2.nonhalt16)) :::
    (forever (pass_no EqvJoin04.TM4490.eqv (neg RWL_mod_v5_First.nonhalt76010))) :::
    (one (pass EqvJoin01.TM829.eqv (at_slot (slot IndHaltv2.tm100))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM49.eqv (pass_no Eqv.TM20.eqv (neg SBCv8.TM17.nonhalt)))) :::
    (one (pass EqvJoin02.TM1938.eqv (at_slot (slot RWLAccHaltv2_First.tm74))) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt457)) :::
    (forever (neg NG_v1_Part02.nonhalt12906)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm140)) eq_refl) :::
    (forever (neg CounterCmp_v1.TM1.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt121)) :::
    (forever (pass_no Eqv_v2.TM536.eqv (neg M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.TM1.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM404.eqv (neg CTLv1.nonhalt23949))) :::
    (forever (neg IndBECv1.BL.nonhalt26)) :::
    (one (pos M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF.TM1.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2584.eqv (neg BECv10.TM40.nonhalt))) :::
    (forever (neg SBCv6a.TM2.nonhalt)) :::
    (forever (neg SBCv6.TM17.nonhalt)) :::
    (forever (neg PR_TranslatedCounter.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM445.eqv (neg PR_TranslatedCounter.TM2.nonhalt))) :::
    (forever (neg SBCv6a2.TM11.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1684)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt65282)) :::
    (forever (neg PR_LongTranslatedCycler_Siblings.StartB.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm1)) eq_refl) :::
    (forever (neg SOC_2_4_v7.TM1.nonhalt)) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt10)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm167)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM830.eqv (neg NG_v1_Part01.nonhalt11168))) :::
    (forever (pass_no EqvJoin01.TM1159.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2059.eqv) (pass_no EqvJoin04.TM4565.eqv (neg Indv3_Part03.nonhalt745))))) :::
    (forever (pass_no EqvJoin02.TM1889.eqv (pass_no EqvJoin01.TM1143.eqv (pass_no EqvJoin02.TM1446.eqv (neg Indv3_Part03.nonhalt745))))) :::
    (forever (pass_no EqvJoin01.TM405.eqv (pass_no EqvJoin01.TM1142.eqv (pass_no EqvJoin04.TM4565.eqv (neg Indv3_Part03.nonhalt745))))) :::
    (forever (neg CTLv1.nonhalt19253)) :::
    (forever (neg BECv3.ShiftDigit.nonhalt8)) :::
    (forever (pass_no Eqv_v2.TM1550.eqv (neg BECv4.TM1.nonhalt))) :::
    (forever (neg BTCv3.TM7.nonhalt)) :::
    (one (pass EqvJoin03.TM3618.eqv (at_slot (slot RWLAccHaltv2_First.tm163))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3619.eqv) (pass_no EqvJoin01.TM831.eqv (neg CTLv1.nonhalt24508)))) :::
    (forever (neg CTLv1.nonhalt19370)) :::
    (forever (pass_no EqvJoin01.TM831.eqv (neg CTLv1.nonhalt24508))) :::
    (forever (neg Loop3v2.TM6.nonhalt)) :::
    (forever (neg FARv4.nonhalt55)) :::
    (forever (pass_no Eqv_v2.TM2243.eqv (neg M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.TM2.nonhalt))) :::
    (forever (neg FractalType1v3.TM6.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2206)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2217.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM2871.eqv) (neg BECv1_6x2_solved.nonhalt32)))) :::
    (forever (pass_no Eqv_v2.TM1713.eqv (neg IndBECv1.Others.nonhalt14))) :::
    (forever (pass_no Eqv_v2.TM203.eqv (neg BECv1_6x2_solved.nonhalt32))) :::
    (forever (neg RWL_mod_v4.nonhalt74626)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt17)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt65)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt73)) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt66)) :::
    (forever (pass_no EqvJoin04.TM4812.eqv (neg FractalType1v1_6x2_solved.nonhalt73))) :::
    (forever (neg FARv1_Part01.nonhalt124)) :::
    (forever (pass_no Eqv_v2.TM749.eqv (neg FARv1_Part01.nonhalt103))) :::
    (forever (neg FARv1_Part01.nonhalt123)) :::
    (forever (neg CTLv2_Part02.nonhalt66)) :::
    k16463 :::
    (forever (neg NG_v1_Part02.nonhalt12959)) :::
    (forever (pass_no EqvJoin03.TM3620.eqv (neg NG_v1_Part02.nonhalt12959))) :::
    (forever (pass_no Eqv_v2.TM1876.eqv (neg SBCv7.TM30.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt12177)) :::
    (one (pos Others_v4.TM.halt) eq_refl) :::
    (forever (neg RRBAv3.tm445)) :::
    (forever (neg TCv1_Part01.tm348)) :::
    (forever (neg Indv1.nonhalt647)) :::
    (forever (pass_no EqvJoin03.TM3621.eqv (neg Indv1.nonhalt647))) :::
    (one (at_slot (slot RWLAccHaltv5.tm350)) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt104)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75935)) :::
    (forever (neg SOC_2_4_v3.TM158.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM5132.eqv (neg SOC_2_4_v3.TM117.nonhalt))) :::
    (forever (neg SOC_2_4_v3.TM150.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4491.eqv (neg SOC_2_4_v3.TM150.nonhalt))) :::
    (forever (pass_no EqvJoin01.TM1298.eqv (neg CPS_LRU_v4.nonhalt64051))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM319.eqv) (pass EqvJoin03.TM2882.eqv (at_slot (slot RWLAccHaltv2_First.tm46)))) eq_refl) :::
    k16482 :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm597)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1313.eqv (neg BECv1_6x2_solved.nonhalt49))) :::
    (forever (pass_no EqvJoin04.TM4493.eqv (neg BECv1_6x2_solved.nonhalt49))) :::
    (forever (neg BECv1_6x2_solved.nonhalt51)) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm9_tm20.tm20)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt69637)) :::
    (forever (pass_no EqvJoin04.TM4620.eqv (neg RWL_mod_v4.nonhalt69637))) :::
    (forever (pass_no EqvJoin01.TM743.eqv (neg NG_v1_Part01.nonhalt11243))) :::
    (forever (pass_no EqvJoin03.TM3622.eqv (neg NG_v1_Part01.nonhalt11916))) ::: nilC).
Qed.
