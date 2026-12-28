From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import BB6Increment.
From BusyCoq Require BC BECv10 BECv1_6x2_solved BECv3 BECv4 BECv5.
From BusyCoq Require BECv9 BGASv2 BLECv1 BLECv2 BLv1 BLv2.
From BusyCoq Require BMO7 BMO9 BTCv3 BTCv4 Bell60 Bouncer_v1.
From BusyCoq Require CCA3 CCA9 CGASv1 CGASv4 CPS_LRU_v2 CPS_LRU_v3.
From BusyCoq Require CPS_LRU_v4 CSv1 CTLCertv1 CTLv1 CTLv2_Part01 CTLv2_Part02.
From BusyCoq Require CTLv2_Part03 CTLv2_Part04 CTLv2_Part05 CTLv2_Part06_nonhalt396 CTLv2_Part07_nonhalt398 CTLv2_Part07_nonhalt399.
From BusyCoq Require CTLv2_Part08 CTLv2_Part09 CTLv2_Part10_nonhalt581 CTLv2_Part10_nonhalt585 CTLv2_Tail CapFast.
From BusyCoq Require CounterClass1.CounterClass1 CounterClass2v4 CounterFinned CubicCapHalt_halt24 CubicCapLoop Eqv.
From BusyCoq Require EqvJoin01 EqvJoin02 EqvJoin03 EqvJoin04 Eqv_CSv1 Eqv_CarryWaveShort.
From BusyCoq Require Eqv_Long45 Eqv_Misc Eqv_Misc_v2 Eqv_RegularPairs Eqv_WordPairs Eqv_v2.
From BusyCoq Require Eqv_v3 Eqv_v4 FARv1_Part01 FARv1_Part03_nonhalt139 FARv2 FARv3.
From BusyCoq Require FARv4 FIB FIBv3 FIBv6 FIBv7 FT7Pair.
From BusyCoq Require Fast14 Fast25 FractalBEC FractalInv FractalInv_v2 FractalType0.
From BusyCoq Require FractalType1v1_6x2_solved FractalType1v2 FractalType1v3 FractalType1v5 FractalType3 FractalType5v1.
From BusyCoq Require HLv1_native HLv2_Part01 HLv2_Part02 IndBECv1 IndBGAS_Part01 IndBGAS_Part02.
From BusyCoq Require IndHaltv2 IndSBCv1 Indv1 Indv3_Part01 Indv3_Part02 Indv3_Part03.
From BusyCoq Require Indv3_Part04 Indv3_Part05 Indv4_Part01 Indv4_Part02 Indv5_Only_nonhalt46 Indv5_Part01.
From BusyCoq Require Indv6 Indv7 LMv1 LMv4 Lift23 Long49.
From BusyCoq Require LongAccHaltv1_Part01_tm12_tm13 LongAccv1_Part01_tm1 LongAccv1_Part02_tm26_tm27 LongAccv1_Part02_tm28_tm29 LongLoopv2 LongLoopv3_Short.
From BusyCoq Require LongLoopv3_TM1 LongNv1 Loop3v2 Loop4Mono Loop4Mono_v3 Loop4Mono_v4.
From BusyCoq Require Loop4Mono_v5 Loop4v1 Loop4v2 Loop4v3 M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.
From BusyCoq Require M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD.
From BusyCoq Require M_1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LDHHH M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.
From BusyCoq Require M_1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_HHH1RA M_1RBHHH_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA NG_v1_Part01 NG_v1_Part02 NG_v1_Part03 NG_v1_Part04.
From BusyCoq Require Others_v3 PR115_119Dispatch PR130_138_NestedBouncer PR47Shared PR54Anchor PR69Shared.
From BusyCoq Require PR70Mapped PR80Search PR84 PR96_104Shared PR_BEC PR_BellLike.
From BusyCoq Require PR_ChaoticBell4 PR_SOBC PR_SOMDC23Halt PR_SOMDC_Class1 Queue_v1 RGRv1.
From BusyCoq Require RGRv3 RRBAHaltv1_Part03_tm62 RRBAHaltv1_Short RRBAv10 RRBAv1_Part01 RRBAv1_Part02.
From BusyCoq Require RRBAv3 RRBAv4 RRBAv5 RRBAv9 RWLAccHaltv1 RWLAccHaltv2_First.
From BusyCoq Require RWLAccHaltv2_Last RWLAccHaltv3_Only_tm749 RWLAccHaltv3_Part01 RWLAccHaltv3_Part02 RWLAccHaltv3_Part03 RWLAccHaltv3_Part04.
From BusyCoq Require RWLAccHaltv3_Part05 RWLAccHaltv3_Part08 RWLAccHaltv4_Part01 RWLAccHaltv4_Part02 RWLAccHaltv5 RWLAccHaltv6.
From BusyCoq Require RWLAccHaltv7_Part01_tm29 RWLAccHaltv7_Part01_tm3 RWLAccHaltv7_Part01_tm9_tm10 RWLAccHaltv7_Part01_tm9_tm17 RWLAccHaltv7_Part02_tm34 RWLAccHaltv8_Part01_tm3_tm3.
From BusyCoq Require RWLAccHaltv8_Part01_tm5_tm6 RWLAccHaltv8_Part02_tm24 RWLAccHaltv9_Part01_tm20_tm21 RWLAccHaltv9_Short RWLAcc_v1 RWLAcc_v2_Part01.
From BusyCoq Require RWL_mod_v2 RWL_mod_v3 RWL_mod_v4 RWL_mod_v5_First RWL_mod_v5_Part03 RWL_mod_v5_Part04.
From BusyCoq Require RWL_mod_v5_Part05 S18 SBCv1_6x2_solved SBCv2 SBCv2_6x2_solved SBCv3.
From BusyCoq Require SBCv4 SBCv5 SBCv6 SBCv7 SBCv8 SOBCv11.
From BusyCoq Require SOBCv13 SOBCv4 SOBCv5 SOBCv6 SOBCv8 SOBCv9.
From BusyCoq Require SOBLv1 SOBLv3 SOC1827 SOC23_Nonhalt51 SOC8910 SOCMisc.
From BusyCoq Require SOCSS SOCSSv2 SOCSSv3 SOC_2_3_v1 SOC_2_3_v2 SOC_2_3_v3.
From BusyCoq Require SOC_2_3_v4 SOC_2_4_v3 SOC_2_4_v4 SOC_2_4_v5 SOC_2_4_v6 SOC_2_5_v1_First.
From BusyCoq Require SOC_2_5_v2 SOC_3_3_v1 SOC_3_3_v2 SOC_3_3_v3 SOC_3_3_v5 SOC_4_4_v2.
From BusyCoq Require SOC_Long49b SOCv1_6x2_solved SOCv2_6x2_solved SOMDC_Class1 SOMDCv1 SOMDCv3.
From BusyCoq Require SOMDCv4 SOMDCv6 SOTCv1 Sk1Class1_M5_Binary_entry98 Sk1Class1_M5_Binary_late0 Sk1Class2_v2.
From BusyCoq Require Sk1Class2_v4 Sk1Machines_TM17 Sk1Machines_TM91 Sk1Machines_TM94 Sk1Machines_v2 Skelet1_v3.
From BusyCoq Require Skelet1_v4 SpaghettiS16FAR SqrtSk17Like_v2 TCv1_Part01 TCv1_Part02 TCv2_Part01.
From BusyCoq Require TCv2_Part06 TCv2_Part08 TetraBell TranslatedBellv2 TranslatedBellv3 UBRRBAHaltv1.
From BusyCoq Require UBRRBAHaltv2.

Local Infix ":::" := S2Core.add (at level 60, right associativity).

Lemma part063
    (k6129 : Known (TM_from_str (List.nth 3 block063 ""))) : Covers (List.map TM_from_str block063).
Proof.
  exact (
    (forever (neg NG_v1_Part02.nonhalt13279)) :::
    (forever (pass_no Eqv_v2.TM666.eqv (pass_no EqvJoin02.TM2714.eqv (neg SBCv1_6x2_solved.nonhalt14)))) :::
    (forever (neg NG_v1_Part01.nonhalt11444)) :::
    k6129 :::
    (one (at_slot (slot RWLAccHaltv1.tm546)) eq_refl) :::
    (one (pos Sk1Class2_v4.TM12.halt) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt358)) :::
    (forever (pass_no EqvJoin02.TM2602.eqv (neg CPS_LRU_v4.nonhalt66438))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4153.eqv) (pass_no Eqv_v2.TM2183.eqv (neg BECv1_6x2_solved.nonhalt77)))) :::
    (forever (neg BECv1_6x2_solved.nonhalt66)) :::
    (forever (neg Indv3_Part02.nonhalt388)) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt594)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt12)) :::
    (forever (neg SOC_2_3_v3.TM236.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt127)) :::
    (forever (neg SOC_2_4_v3.TM5.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm460)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM256.eqv (pass_no Eqv_v3.TM257.eqv (neg SpaghettiS16FAR.SpaghettiS16.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv7_Part02_tm34.tm39)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm685)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2603.eqv (neg FractalType3.TM6.nonhalt))) :::
    (forever (neg CTLv1.nonhalt21683)) :::
    (forever (neg Loop4v1.TM10.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm513)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM166.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM429.eqv) (pass_no EqvJoin03.TM4135.eqv (pass_no Eqv_v2.TM618.eqv (neg Loop4v1.TM32.nonhalt)))))) :::
    (forever (neg CTLv2_Part08.nonhalt428)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm100)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2604.eqv (neg CTLv2_Part08.nonhalt428))) :::
    (forever (neg CTLv2_Part08.nonhalt444)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76940)) :::
    (forever (neg BECv1_6x2_solved.nonhalt30)) :::
    (forever (neg NG_v1_Part01.nonhalt7420)) :::
    (forever (neg PR115_119Dispatch.TM115.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76890)) :::
    (forever (neg TranslatedBellv3.TM4.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1638.eqv (neg FractalType3.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2605.eqv (neg FractalType3.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM3989.eqv (neg RRBAv1_Part01.tm134))) :::
    (forever (neg SOBLv3.TM5.nonhalt)) :::
    (forever (neg RWL_mod_v3.nonhalt57128)) :::
    (forever (neg CTLv2_Part02.nonhalt129)) :::
    (forever (neg Indv6.tm324)) :::
    (forever (neg IndBECv1.Bell.nonhalt1)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm72)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM753.eqv) (pass_no EqvJoin04.TM5023.eqv (neg BECv1_6x2_solved.nonhalt84)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1831.eqv) (pass_no EqvJoin03.TM3487.eqv (neg BECv1_6x2_solved.nonhalt84)))) :::
    (forever (pass_no Eqv_v2.TM1322.eqv (neg BECv1_6x2_solved.nonhalt84))) :::
    (forever (neg BECv1_6x2_solved.nonhalt41)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1069.eqv) (pass_no EqvJoin02.TM2071.eqv (pass_no Eqv_v2.TM848.eqv (neg BECv1_6x2_solved.nonhalt41))))) :::
    (one (at_slot (slot RWLAccHaltv1.tm946)) eq_refl) ::: nilC).
Qed.

Lemma part062
    (k6182 : Known (TM_from_str (List.nth 6 block062 "")))
    (k11646 : Known (TM_from_str (List.nth 64 block031 "")))
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k1409 : Known (TM_from_str (List.nth 4 block100 "")))
    (k6270 : Known (TM_from_str (List.nth 94 block062 "")))
    (k6274 : Known (TM_from_str (List.nth 98 block062 "")))
    (k6298 : Known (TM_from_str (List.nth 122 block062 ""))) : Covers (List.map TM_from_str block062).
Proof.
  exact (
    (forever (neg RWL_mod_v5_Part03.nonhalt76984)) :::
    (forever (neg CTLv1.nonhalt11089)) :::
    (forever (neg CTLv1.nonhalt12236)) :::
    (forever (neg NG_v1_Part01.nonhalt12282)) :::
    (forever (pass_no EqvJoin03.TM3990.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3626.eqv) (neg FARv4.nonhalt44)))) :::
    (forever (neg CTLv1.nonhalt37371)) :::
    k6182 :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm233)) eq_refl) :::
    (forever (neg CTLv1.nonhalt18410)) :::
    (forever (pass_no EqvJoin02.TM2606.eqv (neg CTLv1.nonhalt18410))) :::
    (forever (pass_no EqvJoin02.TM2607.eqv (neg CTLv1.nonhalt18410))) :::
    (forever (pass_no EqvJoin02.TM2608.eqv (neg CTLv1.nonhalt18410))) :::
    (forever (neg NG_v1_Part02.nonhalt12888)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt189)) :::
    (forever (pass_no Eqv_v2.TM2604.eqv (neg HLv1_native.nonhalt10))) :::
    (one (pass Eqv_v3.TM415.eqv (root k11646)) eq_refl) :::
    (one (pass EqvJoin02.TM1639.eqv (pass EqvJoin04.TM4637.eqv (pos SOBCv4.TM5.halt))) eq_refl) :::
    (forever (neg IndBECv1.BL.nonhalt6)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2944)) eq_refl) :::
    (forever (neg CPS_LRU_v2.nonhalt36509)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm394)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2672)) eq_refl) :::
    (forever (neg TCv1_Part01.tm233)) :::
    (forever (neg Indv3_Part01.nonhalt259)) :::
    (forever (pass_no EqvJoin02.TM2609.eqv (neg Indv3_Part01.nonhalt259))) :::
    (forever (pass_no EqvJoin02.TM2610.eqv (neg Indv3_Part01.nonhalt259))) :::
    (forever (pass_no EqvJoin02.TM2611.eqv (neg Indv3_Part01.nonhalt259))) :::
    (forever (neg NG_v1_Part01.nonhalt60)) :::
    (forever (neg NG_v1_Part01.nonhalt11790)) :::
    (one (pass EqvJoin04.TM4860.eqv (at_slot (slot RWLAccHaltv2_First.tm46))) eq_refl) :::
    (one (pass Eqv_v2.TM1.eqv (pass EqvJoin02.TM1974.eqv (at_slot (slot RWLAccHaltv2_First.tm46)))) eq_refl) :::
    (one (pass Eqv_v2.TM1927.eqv (at_slot (slot RWLAccHaltv2_First.tm46))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM439.eqv) (pass Eqv_v3.TM606.eqv (pass Eqv_v2.TM892.eqv (pass Eqv_v3.TM450.eqv (root k9151))))) eq_refl) :::
    (forever (neg SBCv3.TM138.nonhalt)) :::
    (forever (neg SBCv3.TM136.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76404)) :::
    (forever (neg IndBECv1.BL.nonhalt4)) :::
    (one (pass Eqv_v2.TM1040.eqv (at_slot (slot RWLAccHaltv6.tm153))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76839)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm88)) eq_refl) :::
    (forever (neg BLv1.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2612.eqv (neg RWL_mod_v5_First.nonhalt76318))) :::
    (one (pass EqvJoin02.TM2613.eqv (at_slot (slot RWLAccHaltv3_Part01.tm38))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2162)) eq_refl) :::
    (forever (neg LongAccv1_Part01_tm1.tm17)) :::
    (forever (neg LongAccv1_Part01_tm1.tm5)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm171)) eq_refl) :::
    (one (pass EqvJoin02.TM2614.eqv (at_slot (slot RWLAccHaltv3_Part01.tm171))) eq_refl) :::
    (forever (neg CTLv1.nonhalt4463)) :::
    (one (pass EqvJoin02.TM2615.eqv (at_slot (slot RRBAHaltv1_Short.tm88))) eq_refl) :::
    (one (pass Eqv_v2.TM817.eqv (pass (@iff_sym _ _ Eqv_v3.TM525.eqv) (pass Eqv_v3.TM620.eqv (pass Eqv_v2.TM1552.eqv (pos PR47Shared.TM1.halt))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm683)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm124)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt115)) :::
    (one (pos PR47Shared.TM1.halt) eq_refl) :::
    (one (pass Eqv_v2.TM356.eqv (pass Eqv_v3.TM620.eqv (pass Eqv_v2.TM1552.eqv (pos PR47Shared.TM1.halt)))) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt112)) :::
    (forever (pass_no Eqv_v2.TM841.eqv (neg IndBGAS_Part01.nonhalt110))) :::
    (forever (neg BECv10.TM2.nonhalt)) :::
    (forever (neg BECv10.TM1.nonhalt)) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt9)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm705)) eq_refl) :::
    (one (pass Eqv_v2.TM2421.eqv (pos SOBCv5.TM70.halt)) eq_refl) :::
    (forever (neg PR115_119Dispatch.TM117.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM425.eqv (neg FARv1_Part01.nonhalt32))) :::
    (forever (neg NG_v1_Part01.nonhalt12196)) :::
    (forever (neg BECv3.ShiftDigit.nonhalt6)) :::
    (forever (pass_no EqvJoin02.TM2616.eqv (neg BECv3.ShiftDigit.nonhalt6))) :::
    (forever (neg BECv3.ShiftDigit.nonhalt4)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76743)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm29)) eq_refl) :::
    (one (pass EqvJoin02.TM2617.eqv (at_slot (slot RRBAHaltv1_Short.tm29))) eq_refl) :::
    (forever (neg SOC_2_4_v3.TM184.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76267)) :::
    (forever (neg SOC_2_4_v5.TM63.nonhalt)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm60)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13575)) :::
    (forever (neg TCv1_Part01.tm262)) :::
    (forever (neg CPS_LRU_v4.nonhalt64558)) :::
    (forever (neg CTLv1.nonhalt23327)) :::
    (forever (pass_no EqvJoin01.TM1150.eqv (neg NG_v1_Part02.nonhalt13385))) :::
    (forever (pass_no EqvJoin02.TM2618.eqv (neg CPS_LRU_v4.nonhalt64558))) :::
    (forever (neg NG_v1_Part01.nonhalt9467)) :::
    (forever (pass_no EqvJoin02.TM2619.eqv (neg NG_v1_Part01.nonhalt9467))) :::
    (forever (neg CTLv1.nonhalt24529)) :::
    (forever (pass_no Eqv_v3.TM198.eqv (neg FARv1_Part01.nonhalt106))) :::
    (forever (neg FARv1_Part01.nonhalt106)) :::
    (forever (neg CTLv2_Part01.nonhalt21)) :::
    (one (at_slot (slot IndHaltv2.tm97)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76987)) :::
    (forever (neg NG_v1_Part01.nonhalt11122)) :::
    (forever (neg CTLv1.nonhalt21132)) :::
    (one (pass Eqv_v2.TM1754.eqv (pass Eqv_RegularPairs.TM102.eqv (root k1409))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm477)) eq_refl) :::
    k6270 :::
    (forever (neg FARv1_Part01.nonhalt23)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76222)) :::
    (one (pass Eqv_v3.TM441.eqv (pass Eqv_v3.TM442.eqv (root k6274))) eq_refl) :::
    k6274 :::
    (one (pass Eqv_v3.TM440.eqv (pass Eqv_v3.TM441.eqv (pass Eqv_v3.TM442.eqv (root k6274)))) eq_refl) :::
    (forever (neg Bouncer_v1.TM3.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt13)) :::
    (forever (neg RRBAv9.tm15)) :::
    (forever (neg Bouncer_v1.TM1.nonhalt)) :::
    (forever (neg Loop4v3.TM43.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2232)) eq_refl) :::
    (one (pos SOBCv6.TM5.halt) eq_refl) :::
    (one (pos SOBCv6.TM4.halt) eq_refl) :::
    (one (pass EqvJoin03.TM3991.eqv (pos SOBCv6.TM4.halt)) eq_refl) :::
    (one (pass EqvJoin02.TM1640.eqv (pass EqvJoin03.TM3991.eqv (pos SOBCv6.TM4.halt))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm727)) eq_refl) :::
    (forever (neg Indv3_Part05.nonhalt1489)) :::
    (forever (pass_no EqvJoin01.TM554.eqv (neg IndBGAS_Part01.nonhalt83))) :::
    (forever (pass_no EqvJoin03.TM3992.eqv (neg RRBAv9.tm15))) :::
    (one (pos SOBCv6.TM13.halt) eq_refl) :::
    (one (pass EqvJoin03.TM3993.eqv (pos SOBCv6.TM13.halt)) eq_refl) :::
    (one (pass EqvJoin04.TM4724.eqv (pos SOBCv6.TM13.halt)) eq_refl) :::
    (one (pass EqvJoin03.TM3994.eqv (pass EqvJoin04.TM4724.eqv (pos SOBCv6.TM13.halt))) eq_refl) :::
    (one (pass EqvJoin02.TM1641.eqv (pass EqvJoin03.TM3994.eqv (pass EqvJoin04.TM4724.eqv (pos SOBCv6.TM13.halt)))) eq_refl) :::
    (forever (neg RRBAv1_Part02.tm152)) :::
    (forever (neg RWL_mod_v4.nonhalt75443)) :::
    (forever (neg TCv1_Part01.tm286)) :::
    k6298 :::
    (forever (neg CGASv1.nonhalt18)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm551)) eq_refl) ::: nilC).
Qed.

Lemma part061
    (k6346 : Known (TM_from_str (List.nth 45 block061 "")))
    (k6366 : Known (TM_from_str (List.nth 65 block061 "")))
    (k6381 : Known (TM_from_str (List.nth 80 block061 "")))
    (k6383 : Known (TM_from_str (List.nth 82 block061 "")))
    (k6405 : Known (TM_from_str (List.nth 104 block061 "")))
    (k6415 : Known (TM_from_str (List.nth 114 block061 "")))
    (k6420 : Known (TM_from_str (List.nth 119 block061 "")))
    (k6442 : Known (TM_from_str (List.nth 141 block061 "")))
    (k6461 : Known (TM_from_str (List.nth 160 block061 ""))) : Covers (List.map TM_from_str block061).
Proof.
  exact (
    (forever (neg NG_v1_Part01.nonhalt9633)) :::
    (forever (pass_no Eqv_v2.TM2261.eqv (neg FractalType1v5.TM10.nonhalt))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm42)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM447.eqv (neg FARv1_Part01.nonhalt126))) :::
    (forever (neg FARv1_Part01.nonhalt126)) :::
    (forever (neg CTLv1.nonhalt22603)) :::
    (forever (pass_no EqvJoin04.TM4725.eqv (neg CTLv1.nonhalt22603))) :::
    (forever (neg RWL_mod_v4.nonhalt74248)) :::
    (one (at_slot (slot RWLAccHaltv3_Only_tm749.tm749)) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt68)) :::
    (forever (neg NG_v1_Part01.nonhalt10375)) :::
    (forever (neg CTLv1.nonhalt3667)) :::
    (forever (neg NG_v1_Part01.nonhalt11646)) :::
    (forever (pass_no EqvJoin02.TM2620.eqv (neg NG_v1_Part01.nonhalt11646))) :::
    (forever (pass_no EqvJoin04.TM5118.eqv (neg RWL_mod_v4.nonhalt75443))) :::
    (forever (neg NG_v1_Part02.nonhalt13015)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt15)) :::
    (forever (neg SOC_2_4_v4.TM197.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4861.eqv (neg SOC_2_4_v4.TM197.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2621.eqv (neg SOCv2_6x2_solved.nonhalt15))) :::
    (forever (pass_no EqvJoin02.TM2622.eqv (neg SOCv2_6x2_solved.nonhalt15))) :::
    (forever (neg CounterFinned.TM11.nonhalt)) :::
    (forever (neg BECv1_6x2_solved.nonhalt56)) :::
    (forever (neg BECv1_6x2_solved.nonhalt17)) :::
    (forever (neg BECv1_6x2_solved.nonhalt39)) :::
    (forever (pass_no EqvJoin03.TM3995.eqv (neg BECv1_6x2_solved.nonhalt17))) :::
    (forever (neg RWL_mod_v3.nonhalt56819)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4003.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM803.eqv) (pass_no EqvJoin03.TM3449.eqv (neg CTLv1.nonhalt14365))))) :::
    (forever (neg RWL_mod_v4.nonhalt75021)) :::
    (forever (pass_no EqvJoin02.TM2623.eqv (neg RWL_mod_v4.nonhalt75021))) :::
    (forever (pass_no EqvJoin02.TM2624.eqv (neg RWL_mod_v4.nonhalt75021))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm103)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt71553)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75922)) :::
    (forever (neg TCv1_Part02.tm359)) :::
    (forever (pass_no EqvJoin03.TM3996.eqv (neg TCv1_Part02.tm359))) :::
    (forever (pass_no EqvJoin03.TM3997.eqv (neg TCv1_Part02.tm359))) :::
    (forever (neg M_1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LDHHH.nonhalt)) :::
    (one (pass Eqv_v2.TM1274.eqv (pos SOBCv5.TM61.halt)) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt496)) :::
    (forever (neg Indv3_Part02.nonhalt368)) :::
    (forever (neg CTLv1.nonhalt24355)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2246)) eq_refl) :::
    (one (pass EqvJoin02.TM2625.eqv (at_slot (slot RWLAccHaltv1.tm2246))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1544)) eq_refl) :::
    k6346 :::
    (one (pass Eqv_RegularPairs.TM105.eqv (root k6346)) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt34)) :::
    (forever (neg CPS_LRU_v4.nonhalt66312)) :::
    (forever (pass_no EqvJoin03.TM3998.eqv (neg BECv1_6x2_solved.nonhalt56))) :::
    (forever (neg BECv10.TM32.nonhalt)) :::
    (forever (neg PR_BEC.TM1.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM3999.eqv (neg BECv1_6x2_solved.nonhalt34))) :::
    (forever (neg NG_v1_Part02.nonhalt12565)) :::
    (forever (neg FARv4.nonhalt38)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2319.eqv) (pass_no EqvJoin04.TM5012.eqv (neg CounterClass2v4.nonhalt)))) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM1231.eqv) (pass (@iff_sym _ _ EqvJoin01.TM1224.eqv) (pass EqvJoin02.TM1409.eqv (pass EqvJoin02.TM2799.eqv (pass (@iff_sym _ _ EqvJoin02.TM1402.eqv) (pass EqvJoin01.TM1219.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086))))))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM631.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM2319.eqv) (pass_no EqvJoin04.TM5012.eqv (neg CounterClass2v4.nonhalt))))) :::
    (forever (pass_no EqvJoin03.TM4000.eqv (neg BECv1_6x2_solved.nonhalt17))) :::
    (forever (pass_no Eqv_v3.TM133.eqv (neg BECv10.TM24.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4001.eqv (neg BECv1_6x2_solved.nonhalt39))) :::
    (forever (pass_no EqvJoin03.TM4002.eqv (neg BECv1_6x2_solved.nonhalt17))) :::
    (forever (neg BECv10.TM24.nonhalt)) :::
    (forever (neg Indv4_Part02.nonhalt32)) :::
    (forever (pass_no EqvJoin01.TM1103.eqv (neg RWL_mod_v4.nonhalt74972))) :::
    k6366 :::
    (one (pass Eqv_v2.TM1771.eqv (at_slot (slot UBRRBAHaltv1.tm48))) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt115)) :::
    (forever (neg Indv3_Part02.nonhalt548)) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm667)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt71898)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt101)) :::
    (forever (neg CPS_LRU_v3.nonhalt42502)) :::
    (forever (neg SBCv3.TM142.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2492.eqv (neg FARv4.nonhalt97))) :::
    (one (at_slot (slot RWLAccHaltv6.tm137)) eq_refl) :::
    (one (pass Eqv_v2.TM431.eqv (at_slot (slot UBRRBAHaltv1.tm3))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM454.eqv) (pass EqvJoin02.TM1968.eqv (at_slot (slot UBRRBAHaltv1.tm3)))) eq_refl) :::
    (one (pass Eqv_v2.TM1807.eqv (at_slot (slot UBRRBAHaltv1.tm70))) eq_refl) :::
    (forever (neg LongAccv1_Part01_tm1.tm15)) :::
    k6381 :::
    (one (pos SOBLv1.TM2.halt) eq_refl) :::
    k6383 :::
    (forever (pass_no Eqv_v2.TM945.eqv (neg IndSBCv1.nonhalt23))) :::
    (forever (pass_no Eqv_v2.TM2131.eqv (neg IndSBCv1.nonhalt56))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2626.eqv) (neg IndSBCv1.nonhalt22))) :::
    (forever (pass_no Eqv_v2.TM2139.eqv (neg IndSBCv1.nonhalt12))) :::
    (forever (neg IndSBCv1.nonhalt22)) :::
    (forever (pass_no Eqv_v2.TM888.eqv (neg IndSBCv1.nonhalt24))) :::
    (forever (pass_no Eqv_v2.TM801.eqv (pass_no EqvJoin03.TM3575.eqv (neg IndSBCv1.nonhalt24)))) :::
    (one (pass EqvJoin02.TM1642.eqv (at_slot (slot RWLAccHaltv1.tm2246))) eq_refl) :::
    (one (pass EqvJoin02.TM1643.eqv (pass EqvJoin02.TM2625.eqv (at_slot (slot RWLAccHaltv1.tm2246)))) eq_refl) :::
    (one (pass EqvJoin02.TM1644.eqv (at_slot (slot RWLAccHaltv1.tm1544))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM803.eqv) (pass_no EqvJoin03.TM3449.eqv (neg CTLv1.nonhalt14365)))) :::
    (forever (pass_no EqvJoin01.TM454.eqv (neg CTLv1.nonhalt14365))) :::
    (forever (pass_no EqvJoin01.TM134.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4003.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM803.eqv) (pass_no EqvJoin03.TM3449.eqv (neg CTLv1.nonhalt14365)))))) :::
    (forever (neg PR130_138_NestedBouncer.TM1.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm13)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm274)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1205.eqv) (pass_no EqvJoin03.TM2808.eqv (neg RWL_mod_v5_First.nonhalt76465)))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76620)) :::
    (forever (neg CTLv2_Part08.nonhalt467)) :::
    (one (pass EqvJoin01.TM1228.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086)))) eq_refl) :::
    (one (pass EqvJoin01.TM135.eqv (pass (@iff_sym _ _ EqvJoin01.TM1231.eqv) (pass (@iff_sym _ _ EqvJoin01.TM1224.eqv) (pass EqvJoin02.TM1409.eqv (pass EqvJoin02.TM2799.eqv (pass (@iff_sym _ _ EqvJoin02.TM1402.eqv) (pass EqvJoin01.TM1219.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086)))))))))) eq_refl) :::
    k6405 :::
    (forever (neg CPS_LRU_v4.nonhalt66201)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1227.eqv) (pass_no EqvJoin01.TM987.eqv (neg NG_v1_Part01.nonhalt8339)))) :::
    (forever (neg BECv3.ShiftDigit.nonhalt0)) :::
    (forever (pass_no EqvJoin04.TM5135.eqv (neg CTLv2_Tail.nonhalt628))) :::
    (forever (neg Sk1Class1_M5_Binary_entry98.TM98.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2643.eqv) (neg CPS_LRU_v4.nonhalt68748))) :::
    (forever (pass_no EqvJoin01.TM136.eqv (neg CPS_LRU_v4.nonhalt66201))) :::
    (forever (neg CTLv1.nonhalt13477)) :::
    (one (pass Eqv_v3.TM46.eqv (root k6381)) eq_refl) :::
    k6415 :::
    (forever (neg SOC_3_3_v1.tm49)) :::
    (forever (pass_no Eqv_v2.TM2490.eqv (neg RRBAv3.tm454))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM559.eqv) (pass_no EqvJoin02.TM2274.eqv (neg SBCv1_6x2_solved.nonhalt59)))) :::
    (forever (neg TCv1_Part01.tm179)) :::
    k6420 :::
    (forever (neg NG_v1_Part01.nonhalt8636)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2627.eqv) (pass_no Eqv_v2.TM2352.eqv (neg CTLv2_Tail.nonhalt628)))) :::
    (forever (pass_no Eqv_v2.TM2231.eqv (pass_no EqvJoin04.TM5135.eqv (neg CTLv2_Tail.nonhalt628)))) :::
    (forever (pass_no Eqv_v2.TM2352.eqv (neg CTLv2_Tail.nonhalt628))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77146)) :::
    (forever (neg IndBECv1.Bell.nonhalt5)) :::
    (forever (neg SOC_2_3_v2.TM233.nonhalt)) :::
    (forever (neg CTLv1.nonhalt10202)) :::
    (forever (pass_no Eqv_v3.TM393.eqv (neg SOC23_Nonhalt51.TM51.nonhalt))) :::
    (forever (neg SOC_3_3_v2.TM82.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2628.eqv (neg SOC_2_3_v2.TM233.nonhalt))) :::
    (forever (neg SOC23_Nonhalt51.TM51.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4862.eqv (neg SOC_2_3_v1.TM58.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm681)) eq_refl) :::
    (forever (neg SOC_2_3_v2.TM55.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2469.eqv (pass_no Eqv_v3.TM393.eqv (neg SOC23_Nonhalt51.TM51.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM620.eqv (pass_no EqvJoin03.TM2991.eqv (pass_no Eqv_v2.TM2338.eqv (pass_no EqvJoin04.TM4862.eqv (neg SOC_2_3_v1.TM58.nonhalt)))))) :::
    (forever (neg IndBGAS_Part01.nonhalt80)) :::
    (forever (neg CTLv1.nonhalt5745)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2110)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13648)) :::
    k6442 :::
    (forever (neg RWL_mod_v4.nonhalt66368)) :::
    (forever (neg Indv3_Part01.nonhalt240)) :::
    (forever (neg Indv3_Part02.nonhalt566)) :::
    (forever (neg Indv3_Part01.nonhalt138)) :::
    (forever (neg Indv3_Part05.nonhalt1410)) :::
    (forever (neg Indv3_Part02.nonhalt467)) :::
    (forever (pass_no EqvJoin02.TM1645.eqv (neg Indv3_Part01.nonhalt240))) :::
    (forever (neg Indv3_Part05.nonhalt1423)) :::
    (forever (neg NG_v1_Part02.nonhalt12791)) :::
    (forever (neg NG_v1_Part01.nonhalt12034)) :::
    (forever (pass_no EqvJoin01.TM137.eqv (neg Indv3_Part02.nonhalt467))) :::
    (forever (neg TCv1_Part01.tm99)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5163.eqv) (pass_no Eqv_v2.TM1175.eqv (neg FARv4.nonhalt93)))) :::
    (forever (pass_no Eqv_v2.TM1175.eqv (neg FARv4.nonhalt93))) :::
    (one (at_slot (slot Fast25.TM25.halt)) eq_refl) :::
    (one (pass EqvJoin02.TM2629.eqv (root (one (at_slot (slot Fast25.TM25.halt)) eq_refl))) eq_refl) :::
    (one (pass Eqv_v3.TM102.eqv (root k6442)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt73552)) :::
    k6461 :::
    (forever (neg CTLv1.nonhalt3589)) :::
    (forever (neg CTLv1.nonhalt24516)) :::
    (forever (pass_no EqvJoin01.TM138.eqv (neg NG_v1_Part02.nonhalt13382))) :::
    (forever (pass_no EqvJoin01.TM139.eqv (neg NG_v1_Part01.nonhalt9814))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm4)) eq_refl) ::: nilC).
Qed.

Lemma part060
    (k6381 : Known (TM_from_str (List.nth 80 block061 "")))
    (k6473 : Known (TM_from_str (List.nth 6 block060 "")))
    (k6476 : Known (TM_from_str (List.nth 9 block060 "")))
    (k11646 : Known (TM_from_str (List.nth 64 block031 "")))
    (k6514 : Known (TM_from_str (List.nth 47 block060 "")))
    (k6867 : Known (TM_from_str (List.nth 103 block058 "")))
    (k6556 : Known (TM_from_str (List.nth 89 block060 "")))
    (k6580 : Known (TM_from_str (List.nth 113 block060 "")))
    (k6590 : Known (TM_from_str (List.nth 123 block060 "")))
    (k6596 : Known (TM_from_str (List.nth 129 block060 "")))
    (k11227 : Known (TM_from_str (List.nth 177 block034 "")))
    (k6634 : Known (TM_from_str (List.nth 167 block060 ""))) : Covers (List.map TM_from_str block060).
Proof.
  exact (
    (forever (pass_no Eqv_v2.TM736.eqv (neg SOC_2_3_v3.TM236.nonhalt))) :::
    (one (pass Eqv_WordPairs.TM86.eqv (root k6381)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM500.eqv (pass_no EqvJoin03.TM4097.eqv (neg SOC_2_3_v2.TM138.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1490.eqv (neg SOC_2_3_v2.TM138.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt75400)) :::
    (one (at_slot (slot RWLAccHaltv1.tm611)) eq_refl) :::
    k6473 :::
    (one (pass Eqv_v3.TM245.eqv (pass Eqv_v3.TM246.eqv (root k6473))) eq_refl) :::
    (forever (neg CTLv1.nonhalt40059)) :::
    k6476 :::
    (forever (neg TCv1_Part01.tm301)) :::
    (one (pass Eqv_v3.TM246.eqv (root k6473)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4004.eqv (neg TCv1_Part01.tm301))) :::
    (forever (neg TCv1_Part01.tm351)) :::
    (forever (neg CTLv1.nonhalt24522)) :::
    (forever (neg CTLv1.nonhalt24543)) :::
    (forever (pass_no EqvJoin02.TM2630.eqv (neg IndBECv1.Bell.nonhalt5))) :::
    (forever (pass_no EqvJoin01.TM140.eqv (neg NG_v1_Part01.nonhalt12034))) :::
    (forever (pass_no EqvJoin01.TM141.eqv (neg NG_v1_Part02.nonhalt12791))) :::
    (forever (pass_no EqvJoin01.TM142.eqv (neg Indv3_Part01.nonhalt240))) :::
    (forever (pass_no EqvJoin01.TM455.eqv (neg Indv3_Part03.nonhalt768))) :::
    (forever (pass_no EqvJoin04.TM5165.eqv (pass_no EqvJoin01.TM455.eqv (neg Indv3_Part03.nonhalt768)))) :::
    (forever (pass_no EqvJoin01.TM143.eqv (neg Indv3_Part02.nonhalt566))) :::
    (forever (pass_no EqvJoin01.TM144.eqv (neg Indv3_Part01.nonhalt138))) :::
    (forever (pass_no EqvJoin01.TM145.eqv (neg Indv3_Part05.nonhalt1410))) :::
    (forever (pass_no EqvJoin01.TM146.eqv (neg Indv3_Part02.nonhalt467))) :::
    (forever (pass_no EqvJoin01.TM147.eqv (pass_no EqvJoin02.TM1645.eqv (neg Indv3_Part01.nonhalt240)))) :::
    (forever (pass_no EqvJoin01.TM148.eqv (neg Indv3_Part05.nonhalt1423))) :::
    (one (at_slot (slot RWLAccHaltv5.tm407)) eq_refl) :::
    (forever (neg CTLv1.nonhalt14163)) :::
    (forever (neg TCv2_Part08.tm55)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76497)) :::
    (forever (neg FractalType0.TM48.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1379.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2149.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))))) :::
    (one (pass Eqv_v2.TM1260.eqv (at_slot (slot RWLAccHaltv2_First.tm162))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2270.eqv (neg BECv1_6x2_solved.nonhalt15))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4235.eqv) (pass_no EqvJoin01.TM507.eqv (neg RWL_mod_v5_Part03.nonhalt76809)))) :::
    (forever (pass_no EqvJoin02.TM1646.eqv (neg BLECv1.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4863.eqv (neg BLECv1.TM6.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2631.eqv (pass_no Eqv_v2.TM2270.eqv (neg BECv1_6x2_solved.nonhalt15)))) :::
    (forever (neg NG_v1_Part02.nonhalt12415)) :::
    (forever (neg FractalType0.TM30.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt75330)) :::
    (one (pass Eqv_v2.TM2514.eqv (root k11646)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1647.eqv (neg FractalType0.TM30.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1648.eqv) (pass_no Eqv_v2.TM1992.eqv (neg SOC_2_3_v1.TM218.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1992.eqv (neg SOC_2_3_v1.TM218.nonhalt))) :::
    k6514 :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm320)) eq_refl) :::
    (forever (neg SOCSSv3.TM3.nonhalt)) :::
    (forever (neg Sk1Class1_M5_Binary_late0.TM96.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4889.eqv) (neg SOC_2_3_v1.TM197.nonhalt))) :::
    (forever (neg SOC_3_3_v1.tm46)) :::
    (forever (pass_no EqvJoin04.TM4864.eqv (neg BLECv1.TM6.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26)))) :::
    (forever (pass_no Eqv_v2.TM541.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM314.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1622.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1940.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4233.eqv) (pass_no Eqv_v2.TM1758.eqv (neg IndSBCv1.nonhalt26)))))))) :::
    (forever (neg CTLv1.nonhalt18477)) :::
    (forever (pass_no EqvJoin02.TM2632.eqv (neg CTLv1.nonhalt18477))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75870)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5105.eqv) (neg CTLv2_Part02.nonhalt107))) :::
    (one (pass Eqv_v2.TM1178.eqv (pass Eqv_v3.TM394.eqv (root k6867))) eq_refl) :::
    (forever (neg CTLv1.nonhalt24302)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1649.eqv) (neg CTLCertv1.tm274))) :::
    (forever (neg CTLCertv1.tm274)) :::
    (forever (pass_no EqvJoin01.TM1327.eqv (neg NG_v1_Part02.nonhalt13016))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm46)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1201.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5186.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4906.eqv) (pass_no EqvJoin01.TM991.eqv (neg NG_v1_Part01.nonhalt8468)))))) :::
    (forever (neg IndBECv1.BL.nonhalt3)) :::
    (forever (neg Loop4Mono.TM15.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4005.eqv (neg Loop4Mono.TM15.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm69)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10999)) :::
    (forever (neg BTCv3.TM11.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM134.eqv (neg BTCv3.TM11.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM103.eqv (neg FARv1_Part01.nonhalt112))) :::
    (forever (neg CTLv1.nonhalt24163)) :::
    (forever (neg NG_v1_Part01.nonhalt11859)) :::
    (one (pass EqvJoin01.TM456.eqv (at_slot (slot RWLAccHaltv5.tm288))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4006.eqv) (pass_no Eqv_v2.TM868.eqv (neg RRBAv3.tm440)))) :::
    (forever (pass_no Eqv_v2.TM868.eqv (neg RRBAv3.tm440))) :::
    (forever (pass_no Eqv_v2.TM1782.eqv (neg BTCv3.TM11.nonhalt))) :::
    (forever (neg CPS_LRU_v3.nonhalt45256)) :::
    (forever (neg NG_v1_Part01.nonhalt11340)) :::
    (forever (neg PR_BEC.TM5.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1665.eqv (pass_no EqvJoin03.TM3754.eqv (neg FractalType0.TM46.nonhalt)))) :::
    (forever (neg CPS_LRU_v4.nonhalt65435)) :::
    (forever (neg CPS_LRU_v4.nonhalt65856)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2633.eqv) (pass_no EqvJoin01.TM557.eqv (neg NG_v1_Part01.nonhalt10582)))) :::
    (forever (pass_no EqvJoin01.TM557.eqv (neg NG_v1_Part01.nonhalt10582))) :::
    k6556 :::
    (one (at_slot (slot RWLAccHaltv2_First.tm173)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv8_Part01_tm5_tm6.tm6)) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt437)) :::
    (forever (pass_no EqvJoin02.TM2634.eqv (neg CTLv2_Part08.nonhalt437))) :::
    (forever (neg RRBAv3.tm483)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm180)) eq_refl) :::
    (one (pass Eqv_v2.TM2597.eqv (at_slot (slot RWLAccHaltv2_First.tm94))) eq_refl) :::
    (one (pass Eqv_v2.TM854.eqv (at_slot (slot RWLAccHaltv2_First.tm174))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2950)) eq_refl) :::
    (one (pos CapFast.TM40.halt) eq_refl) :::
    (one (pass EqvJoin02.TM2635.eqv (root (one (pos CapFast.TM40.halt) eq_refl))) eq_refl) :::
    (one (pass Eqv_v2.TM1527.eqv (at_slot (slot RWLAccHaltv6.tm143))) eq_refl) :::
    (one (pass EqvJoin02.TM2636.eqv (at_slot (slot RWLAccHaltv1.tm2950))) eq_refl) :::
    (forever (neg CTLv2_Part08.nonhalt406)) :::
    (forever (pass_no EqvJoin02.TM2637.eqv (neg CTLv2_Part08.nonhalt406))) :::
    (one (pass EqvJoin03.TM4007.eqv (at_slot (slot RWLAccHaltv1.tm546))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12929)) :::
    (forever (pass_no EqvJoin02.TM2638.eqv (neg NG_v1_Part02.nonhalt12929))) :::
    (forever (pass_no EqvJoin04.TM4726.eqv (neg CTLv2_Part08.nonhalt406))) :::
    (forever (pass_no EqvJoin03.TM4008.eqv (pass_no EqvJoin04.TM4726.eqv (neg CTLv2_Part08.nonhalt406)))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76727)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77235)) :::
    (one (pos CubicCapHalt_halt24.halt37) eq_refl) :::
    k6580 :::
    (one (at_slot (slot RWLAccHaltv1.tm2460)) eq_refl) :::
    (one (pos SOBCv8.TM9.halt) eq_refl) :::
    (forever (neg CTLv1.nonhalt14982)) :::
    (forever (pass_no EqvJoin02.TM2639.eqv (neg CTLv1.nonhalt14982))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4009.eqv) (neg CPS_LRU_v4.nonhalt68565))) :::
    (forever (neg CPS_LRU_v4.nonhalt68565)) :::
    (forever (pass_no EqvJoin01.TM1160.eqv (neg TCv1_Part01.tm55))) :::
    (forever (neg CTLv1.nonhalt9993)) :::
    (forever (pass_no EqvJoin01.TM149.eqv (neg NG_v1_Part01.nonhalt11859))) :::
    k6590 :::
    (forever (pass_no EqvJoin03.TM4010.eqv (neg CTLv1.nonhalt24163))) :::
    (forever (pass_no EqvJoin01.TM150.eqv (neg CTLv1.nonhalt24163))) :::
    (one (pos LMv4.TM1.halt) eq_refl) :::
    (forever (neg IndBECv1.BL.nonhalt9)) :::
    (forever (neg HLv2_Part01.nonhalt50)) :::
    k6596 :::
    (forever (pass_no Eqv_v2.TM279.eqv (neg SBCv2_6x2_solved.nonhalt34))) :::
    (forever (pass_no EqvJoin02.TM2640.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2633.eqv) (pass_no EqvJoin01.TM557.eqv (neg NG_v1_Part01.nonhalt10582))))) :::
    (forever (pass_no EqvJoin02.TM2641.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2633.eqv) (pass_no EqvJoin01.TM557.eqv (neg NG_v1_Part01.nonhalt10582))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm741)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt8989)) :::
    (forever (pass_no EqvJoin04.TM5068.eqv (neg SOC_2_3_v2.TM56.nonhalt))) :::
    (forever (pass_no Eqv_v4.TM6.eqv (neg SOMDCv3.TM3.nonhalt))) :::
    (forever (neg CubicCapLoop.CubicCapLoop.TM18.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2896)) eq_refl) :::
    (forever (neg TCv1_Part01.tm279)) :::
    (forever (neg RRBAv1_Part01.tm115)) :::
    (forever (neg SOC_4_4_v2.TM2.nonhalt)) :::
    (one (pass Eqv_v3.TM79.eqv (pos M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.halt)) eq_refl) :::
    (one (pos M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1370.eqv (neg SBCv1_6x2_solved.nonhalt202))) :::
    (forever (pass_no Eqv_v2.TM1979.eqv (neg SBCv1_6x2_solved.nonhalt224))) :::
    (forever (neg Indv3_Part01.nonhalt53)) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm185)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm85)) eq_refl) :::
    (one (pass Eqv_v2.TM732.eqv (at_slot (slot RWLAccHaltv2_Last.tm185))) eq_refl) :::
    (one (pass Eqv_v2.TM1980.eqv (root k11227)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM457.eqv (neg CTLv1.nonhalt36225))) :::
    (forever (pass_no EqvJoin03.TM4011.eqv (neg CTLv1.nonhalt18636))) :::
    (forever (pass_no Eqv_v2.TM156.eqv (neg LongLoopv2.TM2.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt11600)) :::
    (forever (neg NG_v1_Part01.nonhalt11035)) :::
    (forever (neg Indv5_Only_nonhalt46.nonhalt46)) :::
    (forever (pass_no EqvJoin01.TM151.eqv (neg CTLv1.nonhalt33921))) :::
    (forever (pass_no Eqv_v2.TM1447.eqv (neg M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1159.eqv (pass_no Eqv_v3.TM183.eqv (pass_no Eqv_v3.TM184.eqv (neg LongLoopv2.TM3.nonhalt))))) :::
    (forever (pass_no EqvJoin01.TM152.eqv (neg NG_v1_Part01.nonhalt9018))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1895.eqv) (pass EqvJoin04.TM4638.eqv (pos SOBCv4.TM5.halt))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1129.eqv (neg SBCv8.TM13.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM3018.eqv) (pass_no EqvJoin01.TM499.eqv (neg CTLv1.nonhalt23288)))) :::
    (forever (neg CTLv1.nonhalt3388)) :::
    (forever (neg Loop4Mono_v5.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm29)) eq_refl) :::
    k6634 :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm247)) eq_refl) :::
    (forever (neg CTLv1.nonhalt39673)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm92)) eq_refl) :::
    (one (pass EqvJoin02.TM2642.eqv (at_slot (slot RRBAHaltv1_Short.tm92))) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm86)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11159)) ::: nilC).
Qed.

Lemma part059
    (k7512 : Known (TM_from_str (List.nth 124 block052 "")))
    (k6663 : Known (TM_from_str (List.nth 22 block059 "")))
    (k213 : Known (TM_from_str (List.nth 84 block122 ""))) : Covers (List.map TM_from_str block059).
Proof.
  exact (
    (one (pass EqvJoin01.TM459.eqv (at_slot (slot RWLAccHaltv3_Part01.tm256))) eq_refl) :::
    (one (pass EqvJoin01.TM460.eqv (pass EqvJoin02.TM1464.eqv (at_slot (slot RWLAccHaltv3_Part01.tm256)))) eq_refl) :::
    (forever (neg TCv1_Part01.tm337)) :::
    (forever (neg CTLv1.nonhalt18939)) :::
    (forever (neg CPS_LRU_v4.nonhalt65935)) :::
    (forever (neg IndSBCv1.nonhalt59)) :::
    (forever (pass_no EqvJoin03.TM4012.eqv (neg TCv1_Part01.tm301))) :::
    (forever (neg CTLv1.nonhalt22079)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4747.eqv) (pass_no EqvJoin01.TM488.eqv (neg NG_v1_Part04.nonhalt13716)))) :::
    (one (pos SOBCv5.TM37.halt) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12396)) :::
    (one (pass Eqv.TM79.eqv (root k7512)) eq_refl) :::
    (one (pass Eqv_v2.TM1161.eqv (pass Eqv.TM11.eqv (pass (@iff_sym _ _ Eqv_v2.TM2401.eqv) (pass Eqv_v3.TM577.eqv (root k7512))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1127.eqv (neg BTCv4.TM1.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt12054)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt68)) :::
    (forever (neg BECv1_6x2_solved.nonhalt125)) :::
    (forever (neg CPS_LRU_v4.nonhalt68748)) :::
    (one (pass EqvJoin02.TM2644.eqv (pos SOBCv5.TM37.halt)) eq_refl) :::
    (one (pos Sk1Machines_TM91.TM91.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1283.eqv (neg CPS_LRU_v3.nonhalt48079))) :::
    (forever (neg FARv4.nonhalt34)) :::
    k6663 :::
    (forever (neg NG_v1_Part01.nonhalt11442)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm414)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2152.eqv (neg FractalInv_v2.TM5.nonhalt))) :::
    (forever (neg CGASv1.nonhalt29)) :::
    (forever (pass_no Eqv_v2.TM710.eqv (neg SBCv2.nonhalt8))) :::
    (forever (neg FARv4.nonhalt7)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1148.eqv) (pass_no Eqv_v3.TM608.eqv (pass_no Eqv.TM60.eqv (neg Sk1Machines_v2.TM23.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112)))) :::
    (forever (pass_no EqvJoin02.TM2645.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112))))) :::
    (forever (neg NG_v1_Part01.nonhalt12359)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76324)) :::
    (forever (pass_no EqvJoin04.TM4727.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112))))) :::
    (forever (neg NG_v1_Part01.nonhalt10798)) :::
    (forever (neg RRBAv1_Part01.tm83)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1852.eqv) (pass_no EqvJoin03.TM3745.eqv (pass_no Eqv_v2.TM534.eqv (neg RRBAv1_Part01.tm83))))) :::
    (forever (neg CPS_LRU_v2.nonhalt38627)) :::
    (forever (neg CPS_LRU_v3.nonhalt46835)) :::
    (forever (neg CTLv1.nonhalt21928)) :::
    (forever (neg NG_v1_Part01.nonhalt11398)) :::
    (forever (neg CTLv1.nonhalt36177)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2295.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2115.eqv) (pass Eqv_v2.TM2077.eqv (at_slot (slot RWLAccHaltv7_Part01_tm29.tm35))))) eq_refl) :::
    (one (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2646.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2246.eqv (neg PR96_104Shared.TM96.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2651.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1971.eqv) (neg RWLAcc_v1.nonhalt5)))) :::
    (forever (pass_no Eqv_v2.TM739.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM1170.eqv (pass_no Eqv.TM22.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))))) :::
    (forever (pass_no EqvJoin02.TM1650.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1971.eqv) (neg RWLAcc_v1.nonhalt5)))) :::
    (forever (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))))) :::
    (one (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2648.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm29.tm35)) eq_refl) :::
    (forever (pass_no Eqv_v3.TM5.eqv (pass_no Eqv_v3.TM6.eqv (pass_no Eqv_v3.TM7.eqv (pass_no Eqv_v3.TM8.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1496.eqv) (pass_no EqvJoin02.TM1970.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1971.eqv) (neg RWLAcc_v1.nonhalt5))))) :::
    (forever (pass_no Eqv_v2.TM1055.eqv (pass_no Eqv.TM18.eqv (pass_no Eqv.TM19.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))))))))) :::
    (forever (pass_no Eqv_v2.TM267.eqv (pass_no Eqv_v3.TM10.eqv (pass_no Eqv.TM18.eqv (pass_no Eqv.TM19.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1427.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1971.eqv) (neg RWLAcc_v1.nonhalt5)))) :::
    (one (pass Eqv_v2.TM277.eqv (pass (@iff_sym _ _ EqvJoin03.TM4013.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2295.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2115.eqv) (pass Eqv_v2.TM2077.eqv (at_slot (slot RWLAccHaltv7_Part01_tm29.tm35))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1545.eqv) (root (one (pass Eqv_v2.TM1545.eqv (pos Fast14.TM14.halt)) eq_refl))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM8.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))))))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2649.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))) eq_refl) :::
    (one (pass Eqv_v2.TM29.eqv (pass EqvJoin02.TM1421.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))) eq_refl) :::
    (one (pass Eqv_v2.TM829.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2650.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))) eq_refl) :::
    (one (pass Eqv_v2.TM705.eqv (pass EqvJoin02.TM1422.eqv (pass (@iff_sym _ _ EqvJoin02.TM1652.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2648.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12)))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1212.eqv (pass (@iff_sym _ _ EqvJoin02.TM1652.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2648.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM7.eqv (pass_no Eqv_v3.TM8.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))))))) :::
    (forever (pass_no Eqv_v3.TM9.eqv (pass_no Eqv.TM19.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))))))) :::
    (forever (pass_no Eqv.TM19.eqv (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt))))))) :::
    (one (pass EqvJoin02.TM1653.eqv (pass (@iff_sym _ _ EqvJoin03.TM4013.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2295.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2115.eqv) (pass Eqv_v2.TM2077.eqv (at_slot (slot RWLAccHaltv7_Part01_tm29.tm35))))))) eq_refl) :::
    (forever (pass_no Eqv_v3.TM562.eqv (pass_no Eqv_v2.TM42.eqv (pass_no Eqv.TM23.eqv (pass_no Eqv.TM24.eqv (neg PR96_104Shared.TM96.nonhalt)))))) :::
    (one (pass EqvJoin02.TM1654.eqv (pass (@iff_sym _ _ Eqv_v2.TM1338.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2649.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))))) eq_refl) :::
    (one (pass EqvJoin02.TM1655.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))) eq_refl) :::
    (one (pass EqvJoin02.TM1656.eqv (pass Eqv_v2.TM1513.eqv (pass (@iff_sym _ _ EqvJoin02.TM2650.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))))) eq_refl) :::
    (one (pass EqvJoin02.TM1657.eqv (pass (@iff_sym _ _ EqvJoin02.TM1652.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2648.eqv) (pass EqvJoin02.TM2647.eqv (pass EqvJoin02.TM1651.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm12))))))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1412)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2155)) eq_refl) :::
    (forever (neg FractalType0.TM12.nonhalt)) :::
    (forever (neg FractalType0.TM13.nonhalt)) :::
    (forever (neg CTLv1.nonhalt3663)) :::
    (forever (neg CTLv1.nonhalt4522)) :::
    (one (pass EqvJoin02.TM2652.eqv (at_slot (slot RWLAccHaltv3_Part05.tm744))) eq_refl) :::
    (forever (neg CTLv1.nonhalt799)) :::
    (forever (neg CTLv1.nonhalt723)) :::
    (forever (neg RWL_mod_v2.nonhalt31081)) :::
    (forever (pass_no Eqv_v2.TM2301.eqv (pass_no EqvJoin02.TM2171.eqv (pass_no Eqv_v2.TM573.eqv (neg FractalType0.TM28.nonhalt))))) :::
    (forever (pass_no EqvJoin03.TM4014.eqv (neg CTLv1.nonhalt799))) :::
    (forever (neg CTLv1.nonhalt4396)) :::
    (forever (neg CTLv1.nonhalt24792)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77078)) :::
    (forever (neg CTLv1.nonhalt24793)) :::
    (forever (neg CTLv1.nonhalt4070)) :::
    (forever (neg LongAccv1_Part02_tm26_tm27.tm27)) :::
    (forever (neg RRBAv10.tm90)) :::
    (forever (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112))) :::
    (forever (pass_no EqvJoin01.TM153.eqv (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112)))) :::
    (forever (neg CTLv1.nonhalt23659)) :::
    (forever (neg RWL_mod_v2.nonhalt35282)) :::
    (forever (neg NG_v1_Part01.nonhalt11121)) :::
    (forever (pass_no EqvJoin02.TM1658.eqv (neg NG_v1_Part01.nonhalt11442))) :::
    (forever (pass_no EqvJoin02.TM2654.eqv (neg NG_v1_Part01.nonhalt11121))) :::
    (forever (pass_no EqvJoin02.TM2655.eqv (neg NG_v1_Part01.nonhalt11442))) :::
    (forever (pass_no EqvJoin04.TM5022.eqv (neg NG_v1_Part01.nonhalt11442))) :::
    (one (pos CubicCapHalt_halt24.halt24) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2656.eqv (neg CTLv1.nonhalt36177))) :::
    (one (pass EqvJoin01.TM154.eqv (at_slot (slot RWLAccHaltv3_Part02.tm359))) eq_refl) :::
    (one (pass EqvJoin02.TM1659.eqv (at_slot (slot RWLAccHaltv3_Part02.tm359))) eq_refl) :::
    (forever (neg SOCMisc.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1286.eqv (neg NG_v1_Part01.nonhalt11016))) :::
    (forever (pass_no Eqv_v2.TM2140.eqv (neg S18.TM1.nonhalt))) :::
    (forever (neg CTLv2_Part03.nonhalt298)) :::
    (forever (neg CTLv1.nonhalt6770)) :::
    (forever (neg NG_v1_Part02.nonhalt12442)) :::
    (forever (neg CTLv1.nonhalt24063)) :::
    (forever (neg TCv1_Part01.tm125)) :::
    (one (pass Eqv_v2.TM1671.eqv (root k213)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt10695)) :::
    (forever (pass_no EqvJoin04.TM5124.eqv (neg NG_v1_Part01.nonhalt10695))) :::
    (forever (pass_no EqvJoin02.TM2657.eqv (neg NG_v1_Part01.nonhalt10695))) :::
    (forever (neg NG_v1_Part01.nonhalt9538)) ::: nilC).
Qed.

Lemma part058
    (k6800 : Known (TM_from_str (List.nth 36 block058 "")))
    (k6849 : Known (TM_from_str (List.nth 85 block058 "")))
    (k6867 : Known (TM_from_str (List.nth 103 block058 "")))
    (k12409 : Known (TM_from_str (List.nth 149 block025 "")))
    (k11782 : Known (TM_from_str (List.nth 26 block029 "")))
    (k6911 : Known (TM_from_str (List.nth 2 block057 "")))
    (k6890 : Known (TM_from_str (List.nth 126 block058 "")))
    (k6898 : Known (TM_from_str (List.nth 134 block058 ""))) : Covers (List.map TM_from_str block058).
Proof.
  exact (
    (forever (neg BECv1_6x2_solved.nonhalt14)) :::
    (forever (neg BECv1_6x2_solved.nonhalt19)) :::
    (forever (pass_no EqvJoin03.TM4015.eqv (neg BECv1_6x2_solved.nonhalt19))) :::
    (forever (neg IndSBCv1.nonhalt46)) :::
    (forever (pass_no EqvJoin01.TM461.eqv (neg NG_v1_Part01.nonhalt12173))) :::
    (forever (pass_no EqvJoin01.TM155.eqv (neg CTLv1.nonhalt35172))) :::
    (forever (pass_no EqvJoin01.TM156.eqv (neg CTLv2_Part03.nonhalt329))) :::
    (forever (neg CTLv1.nonhalt37272)) :::
    (forever (neg CTLv1.nonhalt34636)) :::
    (forever (neg RWL_mod_v4.nonhalt65532)) :::
    (forever (pass_no EqvJoin02.TM1660.eqv (pass_no EqvJoin03.TM4008.eqv (pass_no EqvJoin04.TM4726.eqv (neg CTLv2_Part08.nonhalt406))))) :::
    (forever (neg Indv3_Part02.nonhalt555)) :::
    (forever (neg SOCMisc.TM7.nonhalt)) :::
    (forever (neg Indv4_Part01.nonhalt11)) :::
    (forever (neg NG_v1_Part01.nonhalt10816)) :::
    (forever (neg CTLv1.nonhalt949)) :::
    (one (pass EqvJoin02.TM2658.eqv (at_slot (slot RWLAccHaltv3_Part01.tm270))) eq_refl) :::
    (forever (neg SOC_2_3_v4.TM191.nonhalt)) :::
    (forever (neg SOC_2_4_v3.TM188.nonhalt)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm69)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM157.eqv (neg RWL_mod_v5_First.nonhalt76324))) :::
    (forever (pass_no EqvJoin01.TM158.eqv (pass_no EqvJoin04.TM4727.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112)))))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76713)) :::
    (forever (pass_no Eqv_v3.TM419.eqv (neg FIBv3.TM1.nonhalt))) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt590)) :::
    (forever (pass_no EqvJoin04.TM5125.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4009.eqv) (neg CPS_LRU_v4.nonhalt68565)))) :::
    (forever (neg CTLv1.nonhalt21462)) :::
    (forever (pass_no EqvJoin03.TM4016.eqv (pass_no EqvJoin04.TM5125.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4009.eqv) (neg CPS_LRU_v4.nonhalt68565))))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm136)) eq_refl) :::
    (forever (neg FT7Pair.TM21.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM159.eqv (neg NG_v1_Part01.nonhalt12359))) :::
    (forever (pass_no EqvJoin01.TM160.eqv (pass_no EqvJoin02.TM2645.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112)))))) :::
    (forever (pass_no EqvJoin01.TM161.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM887.eqv) (pass_no EqvJoin01.TM922.eqv (neg NG_v1_Part01.nonhalt10899)))) :::
    (forever (neg NG_v1_Part01.nonhalt11782)) :::
    (forever (neg CTLv2_Part04.nonhalt389)) :::
    k6800 :::
    (forever (neg FractalInv_v2.TM6.nonhalt)) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt603)) :::
    (forever (neg Indv3_Part02.nonhalt372)) :::
    (forever (neg NG_v1_Part02.nonhalt12853)) :::
    (forever (pass_no Eqv_v2.TM295.eqv (neg CounterFinned.TM11.nonhalt))) :::
    (forever (neg FARv1_Part01.nonhalt74)) :::
    (forever (neg CTLv1.nonhalt24708)) :::
    (forever (pass_no EqvJoin03.TM4017.eqv (neg CTLv1.nonhalt24708))) :::
    (forever (neg Indv3_Part03.nonhalt845)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76977)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75877)) :::
    (forever (pass_no Eqv_v2.TM2442.eqv (neg BECv3.ShiftDigit.nonhalt3))) :::
    (forever (neg CTLv1.nonhalt16747)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77220)) :::
    (forever (pass_no Eqv_v2.TM2650.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM560.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM428.eqv) (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM2659.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM560.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM428.eqv) (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))))) :::
    (forever (pass_no EqvJoin04.TM4516.eqv (neg Indv6.tm324))) :::
    (forever (pass_no Eqv_v3.TM423.eqv (pass_no Eqv_v3.TM424.eqv (pass_no Eqv_v3.TM425.eqv (pass_no Eqv_v3.TM426.eqv (pass_no Eqv_v3.TM427.eqv (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))))))) :::
    (forever (pass_no EqvJoin02.TM2659.eqv (pass_no Eqv_v2.TM2442.eqv (neg BECv3.ShiftDigit.nonhalt3)))) :::
    (forever (neg RWL_mod_v4.nonhalt75296)) :::
    (forever (pass_no EqvJoin04.TM4728.eqv (neg SOC_2_3_v1.TM74.nonhalt))) :::
    (forever (pass_no EqvJoin04.TM4729.eqv (neg SOC_2_3_v1.TM74.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm190)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2660.eqv (pass_no EqvJoin04.TM4728.eqv (neg SOC_2_3_v1.TM74.nonhalt)))) :::
    (one (pass EqvJoin02.TM2661.eqv (at_slot (slot RWLAccHaltv3_Part01.tm190))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2662.eqv (neg NG_v1_Part01.nonhalt12041))) :::
    (forever (neg Skelet1_v4.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM341.eqv (neg SOC_3_3_v2.TM26.nonhalt))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt270)) :::
    (forever (neg CPS_LRU_v4.nonhalt64262)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76645)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1008.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4844.eqv) (neg SOMDCv4.TM1.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2694.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM560.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM428.eqv) (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM425.eqv (pass_no Eqv_v3.TM426.eqv (pass_no Eqv_v3.TM427.eqv (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM428.eqv) (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2690.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM560.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM428.eqv) (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM427.eqv (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))) :::
    (forever (neg Skelet1_v3.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2660.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM560.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM428.eqv) (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt)))))) :::
    (forever (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM560.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM428.eqv) (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt))))) :::
    (forever (neg FARv1_Part01.nonhalt88)) :::
    (forever (neg SOC_3_3_v3.TM107.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2623.eqv (pass_no Eqv_v3.TM599.eqv (pass_no Eqv_v2.TM1755.eqv (neg SOC_3_3_v3.TM107.nonhalt))))) :::
    (forever (neg NG_v1_Part02.nonhalt12794)) :::
    (forever (pass_no EqvJoin03.TM4018.eqv (neg NG_v1_Part02.nonhalt12794))) :::
    (forever (pass_no Eqv.TM42.eqv (pass_no Eqv.TM43.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt))))) :::
    (forever (pass_no Eqv_v3.TM434.eqv (pass_no Eqv_v3.TM435.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt))))) :::
    k6849 :::
    (one (pass Eqv_v2.TM1406.eqv (pass Eqv_v3.TM438.eqv (root k6849))) eq_refl) :::
    (one (pass Eqv_v2.TM2606.eqv (root k6849)) eq_refl) :::
    (one (pass Eqv_v3.TM438.eqv (root k6849)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4019.eqv (neg SBCv1_6x2_solved.nonhalt270))) :::
    (forever (pass_no EqvJoin03.TM4020.eqv (neg SBCv1_6x2_solved.nonhalt270))) :::
    (forever (neg TCv1_Part01.tm175)) :::
    (forever (neg TCv1_Part01.tm32)) :::
    (forever (neg TCv1_Part01.tm61)) :::
    (one (pos Others_v3.TM8.halt) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4021.eqv (neg TCv1_Part01.tm175))) :::
    (forever (pass_no Eqv_v2.TM1542.eqv (neg SBCv2.nonhalt15))) :::
    (forever (neg SBCv2.nonhalt26)) :::
    (forever (pass_no EqvJoin03.TM4022.eqv (neg TCv1_Part01.tm175))) :::
    (forever (neg NG_v1_Part01.nonhalt8985)) :::
    (forever (neg NG_v1_Part01.nonhalt10633)) :::
    (forever (pass_no EqvJoin04.TM4550.eqv (neg CTLv1.nonhalt13477))) :::
    (forever (neg CTLv1.nonhalt13753)) :::
    k6867 :::
    (forever (neg NG_v1_Part01.nonhalt9507)) :::
    (forever (pass_no EqvJoin04.TM4865.eqv (neg NG_v1_Part01.nonhalt9507))) :::
    (forever (pass_no Eqv_v2.TM792.eqv (neg M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.nonhalt))) :::
    (one (pass Eqv_WordPairs.TM96.eqv (pass (@iff_sym _ _ Eqv_WordPairs.TM94.eqv) (root k12409))) eq_refl) :::
    (forever (neg SOC_2_3_v1.TM199.nonhalt)) :::
    (forever (neg SOC_2_3_v1.TM207.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2007.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2939.eqv) (pass_no Eqv_v2.TM1586.eqv (neg SOC_2_3_v1.TM207.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1021.eqv (pass_no EqvJoin03.TM2981.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2939.eqv) (pass_no Eqv_v2.TM1586.eqv (neg SOC_2_3_v1.TM207.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM2394.eqv (pass_no EqvJoin03.TM2980.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2939.eqv) (pass_no Eqv_v2.TM1586.eqv (neg SOC_2_3_v1.TM207.nonhalt)))))) :::
    (forever (neg CTLv1.nonhalt24428)) :::
    (forever (pass_no EqvJoin01.TM162.eqv (neg CTLv1.nonhalt24495))) :::
    (forever (pass_no EqvJoin02.TM2663.eqv (neg CTLv1.nonhalt24495))) :::
    (forever (pass_no EqvJoin03.TM4023.eqv (neg CTLv1.nonhalt24428))) :::
    (one (pass Eqv_v2.TM2173.eqv (root k11782)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11505)) :::
    (forever (neg CTLv1.nonhalt9458)) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm713)) eq_refl) :::
    (one (pass EqvJoin02.TM2664.eqv (at_slot (slot RWLAccHaltv3_Part04.tm713))) eq_refl) :::
    (forever (neg CTLv1.nonhalt10849)) :::
    (forever (neg CTLv1.nonhalt23805)) :::
    (forever (neg FARv1_Part01.nonhalt102)) :::
    (one (pass Eqv_v3.TM213.eqv (root k6911)) eq_refl) :::
    k6890 :::
    (forever (neg NG_v1_Part01.nonhalt11715)) :::
    (forever (neg NG_v1_Part01.nonhalt9075)) :::
    (forever (neg CTLv1.nonhalt17006)) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm730)) eq_refl) :::
    (one (pass EqvJoin02.TM2665.eqv (at_slot (slot RWLAccHaltv3_Part04.tm730))) eq_refl) :::
    (forever (neg RRBAv1_Part01.tm78)) :::
    (forever (neg NG_v1_Part01.nonhalt11039)) :::
    k6898 :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM1370.eqv) (pass EqvJoin03.TM3597.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94)))))) eq_refl) :::
    (one (pass EqvJoin02.TM2666.eqv (pass (@iff_sym _ _ EqvJoin01.TM1370.eqv) (pass EqvJoin03.TM3597.eqv (pass (@iff_sym _ _ EqvJoin02.TM2540.eqv) (pass EqvJoin01.TM548.eqv (at_slot (slot RWLAccHaltv6.tm94))))))) eq_refl) :::
    (forever (neg SBCv2_6x2_solved.nonhalt109)) :::
    (forever (pass_no EqvJoin02.TM1661.eqv (neg SBCv2_6x2_solved.nonhalt109))) :::
    (forever (pass_no EqvJoin02.TM2667.eqv (neg SBCv2_6x2_solved.nonhalt109))) :::
    (forever (neg NG_v1_Part01.nonhalt11574)) :::
    (forever (neg FractalInv.TM1.nonhalt)) :::
    (one (pass Eqv_v2.TM1269.eqv (pos CubicCapHalt_halt24.halt41)) eq_refl) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt15)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt14)) ::: nilC).
Qed.

Lemma part057
    (k6911 : Known (TM_from_str (List.nth 2 block057 "")))
    (k6270 : Known (TM_from_str (List.nth 94 block062 "")))
    (k6937 : Known (TM_from_str (List.nth 28 block057 "")))
    (k6981 : Known (TM_from_str (List.nth 72 block057 "")))
    (k7019 : Known (TM_from_str (List.nth 110 block057 "")))
    (k9323 : Known (TM_from_str (List.nth 46 block043 "")))
    (k7026 : Known (TM_from_str (List.nth 117 block057 "")))
    (k7033 : Known (TM_from_str (List.nth 124 block057 "")))
    (k7044 : Known (TM_from_str (List.nth 135 block057 ""))) : Covers (List.map TM_from_str block057).
Proof.
  exact (
    (forever (neg CPS_LRU_v3.nonhalt40872)) :::
    (forever (pass_no EqvJoin01.TM163.eqv (neg CPS_LRU_v3.nonhalt40872))) :::
    k6911 :::
    (forever (neg IndBECv1.hlin.nonhalt9)) :::
    (one (at_slot (slot RWLAccHaltv6.tm128)) eq_refl) :::
    (forever (neg SOC_2_3_v2.TM3.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM96.eqv (neg Indv5_Only_nonhalt46.nonhalt46))) :::
    (forever (neg Loop3v2.TM21.nonhalt)) :::
    (one (pos SOBCv8.TM16.halt) eq_refl) :::
    (forever (neg Indv6.tm406)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm257)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm61)) eq_refl) :::
    (forever (neg CTLv1.nonhalt37516)) :::
    (forever (neg FractalType1v3.TM17.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76758)) :::
    (one (pass EqvJoin01.TM1328.eqv (pass EqvJoin01.TM547.eqv (at_slot (slot RWLAccHaltv5.tm349)))) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt110)) :::
    (one (pass EqvJoin01.TM164.eqv (pass EqvJoin02.TM2614.eqv (at_slot (slot RWLAccHaltv3_Part01.tm171)))) eq_refl) :::
    (one (pass Eqv_v2.TM771.eqv (root k6270)) eq_refl) :::
    (one (pos SOBCv5.TM70.halt) eq_refl) :::
    (forever (neg SOCSSv2.TM13.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt27)) :::
    (forever (pass_no EqvJoin03.TM4024.eqv (neg SOCv1_6x2_solved.nonhalt27))) :::
    (forever (neg SOC_2_4_v4.TM205.nonhalt)) :::
    (forever (neg SOC_2_4_v4.TM214.nonhalt)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt85)) :::
    (forever (neg SOC_2_4_v4.TM207.nonhalt)) :::
    (forever (neg SOC_2_4_v5.TM240.nonhalt)) :::
    k6937 :::
    (forever (neg M_1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_HHH1RA.TM1.nonhalt)) :::
    (forever (neg SOCv2_6x2_solved.nonhalt17)) :::
    (forever (pass_no Eqv_v2.TM1635.eqv (neg SOC_2_4_v4.TM231.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85))) :::
    (forever (pass_no Eqv_v2.TM56.eqv (neg SOC_2_4_v5.TM242.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2669.eqv (neg SOCv2_6x2_solved.nonhalt85))) :::
    (forever (pass_no EqvJoin04.TM4866.eqv (neg SOCv1_6x2_solved.nonhalt27))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4994.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1340.eqv) (pass_no EqvJoin04.TM4748.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt227)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt97)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt230)) :::
    (forever (neg SOC_2_4_v5.TM168.nonhalt)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt157)) :::
    (forever (pass_no EqvJoin04.TM4593.eqv (neg SOCv1_6x2_solved.nonhalt27))) :::
    (forever (pass_no EqvJoin03.TM4025.eqv (neg SOCv1_6x2_solved.nonhalt230))) :::
    (forever (pass_no Eqv_v2.TM1270.eqv (pass_no EqvJoin02.TM2622.eqv (neg SOCv2_6x2_solved.nonhalt15)))) :::
    (forever (neg SOC_3_3_v3.TM110.nonhalt)) :::
    (forever (neg IndBECv1.BL.nonhalt1)) :::
    (forever (pass_no EqvJoin01.TM755.eqv (neg RWL_mod_v4.nonhalt71574))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm89)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2445.eqv (neg SBCv2_6x2_solved.nonhalt99))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2198.eqv) (pass_no EqvJoin02.TM1424.eqv (pass_no EqvJoin02.TM1975.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1423.eqv) (neg SBCv2_6x2_solved.nonhalt99)))))) :::
    (forever (pass_no Eqv_v2.TM121.eqv (neg SBCv2_6x2_solved.nonhalt18))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM268.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1423.eqv) (neg SBCv2_6x2_solved.nonhalt99)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1064.eqv) (pass_no EqvJoin02.TM1975.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1423.eqv) (neg SBCv2_6x2_solved.nonhalt99))))) :::
    (forever (pass_no Eqv_v2.TM834.eqv (neg SBCv2_6x2_solved.nonhalt0))) :::
    (forever (pass_no Eqv_v2.TM1652.eqv (neg SBCv2_6x2_solved.nonhalt51))) :::
    (forever (pass_no Eqv_v2.TM891.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM761.eqv) (pass_no EqvJoin02.TM2203.eqv (pass_no Eqv_v2.TM496.eqv (neg SBCv2_6x2_solved.nonhalt51)))))) :::
    (forever (neg CTLv1.nonhalt15857)) :::
    (forever (pass_no EqvJoin01.TM1134.eqv (neg CTLv1.nonhalt18016))) :::
    (forever (neg CTLv1.nonhalt9391)) :::
    (forever (pass_no EqvJoin02.TM2670.eqv (neg CTLv1.nonhalt13477))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm124)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2671.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1423.eqv) (neg SBCv2_6x2_solved.nonhalt99)))) :::
    (forever (pass_no EqvJoin02.TM2672.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1423.eqv) (neg SBCv2_6x2_solved.nonhalt99)))) :::
    (forever (neg CTLv1.nonhalt23673)) :::
    (forever (neg RRBAv4.tm898)) :::
    (forever (neg CTLv2_Part07_nonhalt398.nonhalt398)) :::
    (forever (neg CTLv2_Part06_nonhalt396.nonhalt396)) :::
    (one (at_slot (slot RWLAccHaltv1.tm593)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12510)) :::
    (forever (neg NG_v1_Part03.nonhalt13652)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm502)) eq_refl) :::
    k6981 :::
    (one (at_slot (slot UBRRBAHaltv2.tm90)) eq_refl) :::
    (forever (neg M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.PR123.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm464)) eq_refl) :::
    (one (pass EqvJoin03.TM4026.eqv (at_slot (slot RWLAccHaltv3_Part02.tm464))) eq_refl) :::
    (forever (neg CPS_LRU_v3.nonhalt56266)) :::
    (forever (pass_no EqvJoin04.TM5023.eqv (neg BECv1_6x2_solved.nonhalt84))) :::
    (forever (pass_no EqvJoin01.TM165.eqv (neg CTLv1.nonhalt16523))) :::
    (forever (neg TCv2_Part01.tm8)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2278.eqv) (pass EqvJoin02.TM1727.eqv (pass Eqv_v2.TM993.eqv (at_slot (slot RWLAccHaltv2_First.tm29))))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin01.TM1011.eqv) (pass EqvJoin03.TM2886.eqv (pass EqvJoin01.TM940.eqv (at_slot (slot RRBAHaltv1_Short.tm86))))) eq_refl) :::
    (forever (neg TCv1_Part01.tm330)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2135.eqv) (pass_no Eqv_v3.TM563.eqv (neg FARv1_Part01.nonhalt69)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm430)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm71)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13461)) :::
    (one (at_slot (slot RWLAccHaltv6.tm105)) eq_refl) :::
    (forever (neg CTLv1.nonhalt40041)) :::
    (one (pass EqvJoin01.TM1355.eqv (at_slot (slot RWLAccHaltv5.tm336))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76558)) :::
    (forever (pass_no EqvJoin02.TM2673.eqv (neg RWL_mod_v5_First.nonhalt76558))) :::
    (forever (pass_no EqvJoin02.TM1662.eqv (neg RWL_mod_v5_First.nonhalt76558))) :::
    (forever (pass_no EqvJoin02.TM2674.eqv (neg CTLv1.nonhalt36177))) :::
    (forever (neg Loop4Mono_v4.TM2.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt45)) :::
    (forever (neg NG_v1_Part02.nonhalt12831)) :::
    (forever (pass_no EqvJoin02.TM2675.eqv (neg BLECv1.TM6.nonhalt))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77279)) :::
    (one (at_slot (slot RWLAccHaltv1.tm494)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12472)) :::
    (forever (neg SOCSS.TM20.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1890.eqv (neg FARv2.nonhalt14))) :::
    (forever (neg CTLv1.nonhalt16471)) :::
    (forever (neg CTLv2_Part10_nonhalt581.nonhalt581)) :::
    (forever (neg NG_v1_Part02.nonhalt12867)) :::
    (forever (pass_no EqvJoin01.TM166.eqv (neg NG_v1_Part03.nonhalt13509))) :::
    (forever (pass_no Eqv_v3.TM424.eqv (pass_no Eqv_v3.TM425.eqv (pass_no Eqv_v3.TM426.eqv (pass_no Eqv_v3.TM427.eqv (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt))))))) :::
    (forever (neg NG_v1_Part02.nonhalt12499)) :::
    k7019 :::
    (forever (pass_no EqvJoin01.TM167.eqv (pass_no EqvJoin02.TM2620.eqv (neg NG_v1_Part01.nonhalt11646)))) :::
    (one (pass Eqv_Misc.TM5.eqv (root k9323)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2676.eqv (neg CTLv1.nonhalt13477))) :::
    (forever (pass_no EqvJoin03.TM4027.eqv (neg CTLv2_Part07_nonhalt398.nonhalt398))) :::
    (forever (pass_no EqvJoin03.TM4028.eqv (neg NG_v1_Part03.nonhalt13461))) :::
    (forever (neg LongAccv1_Part01_tm1.tm12)) :::
    k7026 :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm737)) eq_refl) :::
    (forever (neg CTLv1.nonhalt7700)) :::
    (forever (pass_no EqvJoin02.TM2677.eqv (neg CTLv1.nonhalt7700))) :::
    (forever (neg NG_v1_Part02.nonhalt12984)) :::
    (forever (neg NG_v1_Part01.nonhalt22)) :::
    (forever (neg IndSBCv1.nonhalt90)) :::
    k7033 :::
    (forever (pass_no EqvJoin02.TM2678.eqv (neg IndSBCv1.nonhalt90))) :::
    (forever (neg SOCSS.TM22.nonhalt)) :::
    (one (pos SOC8910.TM8.halt) eq_refl) :::
    (forever (neg TCv1_Part01.tm142)) :::
    (forever (pass_no EqvJoin03.TM4029.eqv (neg TCv1_Part01.tm142))) :::
    (forever (pass_no EqvJoin03.TM4030.eqv (neg TCv1_Part01.tm142))) :::
    (forever (pass_no EqvJoin01.TM168.eqv (neg TCv1_Part01.tm142))) :::
    (forever (pass_no EqvJoin01.TM169.eqv (pass_no EqvJoin03.TM4029.eqv (neg TCv1_Part01.tm142)))) :::
    (forever (pass_no EqvJoin01.TM170.eqv (pass_no EqvJoin03.TM4030.eqv (neg TCv1_Part01.tm142)))) :::
    (forever (neg RRBAv4.tm1893)) :::
    k7044 :::
    (one (at_slot (slot RWLAccHaltv7_Part01_tm9_tm17.tm17)) eq_refl) :::
    (forever (neg CTLv1.nonhalt39288)) :::
    (forever (neg CTLv1.nonhalt21268)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm64)) eq_refl) :::
    (one (pass EqvJoin02.TM2679.eqv (at_slot (slot RWLAccHaltv2_First.tm64))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm56)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13047)) :::
    (forever (neg Loop4v2.TM16.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM323.eqv (neg Loop4v2.TM50.nonhalt))) :::
    (one (pass Eqv_v3.TM505.eqv (pass Eqv_v3.TM506.eqv (pos Sk1Machines_TM94.TM94.halt))) eq_refl) :::
    (one (pass Eqv.TM57.eqv (pos Sk1Machines_TM94.TM94.halt)) eq_refl) :::
    (one (pos Sk1Machines_TM94.TM94.halt) eq_refl) :::
    (one (pass Eqv_v3.TM506.eqv (pos Sk1Machines_TM94.TM94.halt)) eq_refl) :::
    (forever (neg TCv1_Part01.tm158)) :::
    (forever (pass_no EqvJoin02.TM1896.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1929.eqv) (neg RWL_mod_v5_First.nonhalt76467)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm372)) eq_refl) :::
    (forever (neg CTLv1.nonhalt38672)) :::
    (forever (pass_no EqvJoin04.TM4730.eqv (neg CTLv1.nonhalt38672))) :::
    (forever (pass_no EqvJoin02.TM2680.eqv (pass_no EqvJoin04.TM4730.eqv (neg CTLv1.nonhalt38672)))) :::
    (forever (neg Sk1Class1_M5_Binary_late0.TM101.nonhalt)) :::
    (forever (pass_no EqvJoin03.TM4031.eqv (neg NG_v1_Part02.nonhalt12794))) :::
    (forever (pass_no EqvJoin03.TM4032.eqv (neg NG_v1_Part02.nonhalt12794))) :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt144)) :::
    (forever (pass_no Eqv_v3.TM426.eqv (pass_no Eqv_v3.TM427.eqv (pass_no EqvJoin04.TM4592.eqv (neg Skelet1_v3.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1230.eqv (neg SBCv2.nonhalt12))) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm186)) eq_refl) :::
    (forever (neg M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.nonhalt)) :::
    (forever (neg RWLAcc_v1.nonhalt8)) ::: nilC).
Qed.

Lemma part056
    (k7075 : Known (TM_from_str (List.nth 2 block056 "")))
    (k7077 : Known (TM_from_str (List.nth 4 block056 "")))
    (k7107 : Known (TM_from_str (List.nth 34 block056 "")))
    (k15127 : Known (TM_from_str (List.nth 70 block011 ""))) : Covers (List.map TM_from_str block056).
Proof.
  exact (
    (one (at_slot (slot RRBAHaltv1_Short.tm105)) eq_refl) :::
    (one (pass Eqv_v2.TM1411.eqv (at_slot (slot RWLAccHaltv3_Part08.tm698))) eq_refl) :::
    k7075 :::
    (forever (pass_no EqvJoin01.TM843.eqv (pass_no EqvJoin02.TM2029.eqv (neg NG_v1_Part01.nonhalt9199)))) :::
    k7077 :::
    (forever (pass_no EqvJoin01.TM844.eqv (pass_no EqvJoin02.TM2049.eqv (neg NG_v1_Part01.nonhalt9199)))) :::
    (forever (pass_no EqvJoin01.TM845.eqv (pass_no EqvJoin02.TM2048.eqv (pass_no EqvJoin04.TM4635.eqv (neg NG_v1_Part01.nonhalt9199))))) :::
    (forever (pass_no EqvJoin01.TM846.eqv (pass_no EqvJoin02.TM2047.eqv (neg NG_v1_Part01.nonhalt9199)))) :::
    (forever (neg CTLv1.nonhalt23652)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm637)) eq_refl) :::
    (one (pass EqvJoin03.TM4033.eqv (at_slot (slot RWLAccHaltv3_Part02.tm637))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm949)) eq_refl) :::
    (one (pass EqvJoin03.TM4034.eqv (at_slot (slot RWLAccHaltv3_Part02.tm637))) eq_refl) :::
    (one (pass EqvJoin03.TM4035.eqv (at_slot (slot RWLAccHaltv3_Part02.tm637))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12840)) :::
    (one (pass EqvJoin02.TM2681.eqv (at_slot (slot RWLAccHaltv1.tm949))) eq_refl) :::
    (forever (neg CTLv2_Part09.nonhalt542)) :::
    (forever (pass_no EqvJoin02.TM2682.eqv (neg CTLv2_Part09.nonhalt542))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5106.eqv) (neg CTLv2_Part02.nonhalt107))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2683.eqv) (pass_no EqvJoin01.TM1044.eqv (pass_no EqvJoin04.TM4828.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5106.eqv) (neg CTLv2_Part02.nonhalt107)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5104.eqv) (neg CTLv2_Part02.nonhalt135))) :::
    (forever (neg CTLv2_Part02.nonhalt125)) :::
    (forever (neg SOBCv9.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1646.eqv (neg FIBv7.TM3.nonhalt))) :::
    (forever (neg CTLv2_Part02.nonhalt77)) :::
    (forever (neg NG_v1_Part01.nonhalt12078)) :::
    (forever (pass_no EqvJoin03.TM4036.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5106.eqv) (neg CTLv2_Part02.nonhalt107)))) :::
    (forever (pass_no EqvJoin01.TM1044.eqv (pass_no EqvJoin04.TM4828.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5106.eqv) (neg CTLv2_Part02.nonhalt107))))) :::
    (forever (pass_no EqvJoin02.TM2684.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5104.eqv) (neg CTLv2_Part02.nonhalt135)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5100.eqv) (neg CTLv2_Part02.nonhalt98))) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm81)) eq_refl) :::
    (one (pass EqvJoin02.TM2685.eqv (at_slot (slot RRBAHaltv1_Short.tm81))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM171.eqv (neg TCv1_Part01.tm123))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76760)) :::
    k7107 :::
    (forever (pass_no EqvJoin02.TM2686.eqv (neg RWL_mod_v5_Part03.nonhalt76760))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm608)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt72614)) :::
    (forever (pass_no EqvJoin01.TM893.eqv (pass_no EqvJoin02.TM2464.eqv (neg CTLv1.nonhalt24757)))) :::
    (forever (pass_no EqvJoin01.TM894.eqv (pass_no EqvJoin02.TM2463.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4708.eqv) (neg CTLv1.nonhalt24757))))) :::
    (forever (pass_no EqvJoin01.TM971.eqv (neg CTLv1.nonhalt24757))) :::
    (forever (pass_no EqvJoin01.TM972.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4708.eqv) (neg CTLv1.nonhalt24757)))) :::
    (forever (neg CTLv1.nonhalt22105)) :::
    (forever (neg NG_v1_Part03.nonhalt13632)) :::
    (forever (pass_no Eqv_v2.TM1301.eqv (neg Loop4v2.TM51.nonhalt))) :::
    (forever (neg CTLv2_Part03.nonhalt305)) :::
    (forever (pass_no EqvJoin03.TM4037.eqv (neg CTLv2_Part03.nonhalt305))) :::
    (forever (neg NG_v1_Part01.nonhalt12067)) :::
    (forever (neg BECv10.TM15.nonhalt)) :::
    (forever (neg Indv1.nonhalt2000)) :::
    (forever (neg NG_v1_Part03.nonhalt13484)) :::
    (forever (neg NG_v1_Part01.nonhalt10512)) :::
    (forever (pass_no EqvJoin02.TM2687.eqv (neg RWL_mod_v5_First.nonhalt76603))) :::
    (forever (pass_no Eqv_v2.TM1123.eqv (neg TranslatedBellv3.TM3.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm731)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM707.eqv (neg TranslatedBellv3.TM6.nonhalt))) :::
    (forever (neg CGASv1.nonhalt37)) :::
    (forever (pass_no EqvJoin02.TM1911.eqv (neg NG_v1_Part01.nonhalt8632))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76179)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt92)) :::
    (forever (pass_no EqvJoin02.TM2688.eqv (neg SBCv1_6x2_solved.nonhalt92))) :::
    (forever (pass_no EqvJoin01.TM558.eqv (neg NG_v1_Part02.nonhalt12762))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2629.eqv) (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt))))) eq_refl) :::
    (one (pass Eqv_v2.TM523.eqv (pass Eqv_v3.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt)))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9824)) :::
    (one (pass EqvJoin01.TM559.eqv (at_slot (slot RWLAccHaltv3_Part01.tm334))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM432.eqv (neg RWLAcc_v2_Part01.nonhalt42))) :::
    (forever (pass_no Eqv_v2.TM357.eqv (neg PR70Mapped.nonhalt))) :::
    (forever (neg CTLv1.nonhalt19200)) :::
    (forever (neg CTLv1.nonhalt16667)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt77068)) :::
    (forever (neg NG_v1_Part01.nonhalt9066)) :::
    (one (pass Eqv_v2.TM2086.eqv (pass Eqv_Misc.TM60.eqv (pos M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.T343.halt))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM560.eqv (neg CTLv1.nonhalt23791))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm17)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt72326)) :::
    (forever (pass_no EqvJoin02.TM2689.eqv (neg RWL_mod_v4.nonhalt72326))) :::
    (forever (pass_no Eqv_v2.TM1519.eqv (neg SOC_2_3_v4.TM97.nonhalt))) :::
    (one (pos SOC8910.TM9.halt) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1884.eqv (pass_no EqvJoin03.TM3355.eqv (pass_no Eqv_v2.TM2507.eqv (neg SOC_2_3_v2.TM227.nonhalt))))) :::
    (forever (neg SOC_2_3_v2.TM227.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2690.eqv (neg SOC_3_3_v1.tm12))) :::
    (forever (pass_no Eqv_v2.TM503.eqv (pass_no Eqv.TM15.eqv (neg CounterClass1.CounterClass1.TM5.nonhalt)))) :::
    (forever (neg CPS_LRU_v4.nonhalt65022)) :::
    (one (pass Eqv_v3.TM76.eqv (pos Bell60.Bell60.halt)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM40.eqv) (pass Eqv_Misc.TM42.eqv (root k15127))) eq_refl) :::
    (one (pass EqvJoin01.TM463.eqv (pass EqvJoin03.TM3717.eqv (at_slot (slot RWLAccHaltv3_Part01.tm283)))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2878.eqv) (neg CPS_LRU_v4.nonhalt68594))) :::
    (forever (pass_no EqvJoin01.TM172.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM2878.eqv) (neg CPS_LRU_v4.nonhalt68594)))) :::
    (one (pass EqvJoin01.TM173.eqv (pass (@iff_sym _ _ EqvJoin02.TM1979.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm401)))) eq_refl) :::
    (forever (neg RRBAv10.tm147)) :::
    (forever (neg RRBAv4.tm1092)) :::
    (forever (neg CGASv1.nonhalt22)) :::
    (forever (neg RWL_mod_v4.nonhalt75336)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4111.eqv) (neg RWL_mod_v4.nonhalt74625))) :::
    (forever (neg NG_v1_Part01.nonhalt9978)) ::: nilC).
Qed.

Lemma part055 : Covers (List.map TM_from_str block055).
Proof.
  exact (
    (one (pass Eqv_v2.TM117.eqv (pos SOBCv5.TM60.halt)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm240)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1920.eqv (neg Indv3_Part03.nonhalt745))) :::
    (forever (neg M_1RBHHH_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part02.nonhalt12466)) :::
    (forever (pass_no EqvJoin02.TM2691.eqv (neg SBCv1_6x2_solved.nonhalt200))) :::
    (forever (pass_no EqvJoin02.TM1663.eqv (pass_no EqvJoin03.TM3654.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4562.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1436.eqv) (neg SBCv1_6x2_solved.nonhalt125)))))) :::
    (forever (pass_no Eqv_v2.TM2413.eqv (neg M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2384.eqv (neg IndBECv1.BL.nonhalt4))) :::
    (forever (neg HLv2_Part01.nonhalt51)) :::
    (forever (pass_no Eqv_v3.TM570.eqv (neg FIBv6.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2692.eqv (neg CTLv1.nonhalt21861))) :::
    (forever (pass_no EqvJoin04.TM5158.eqv (pass_no Eqv_v2.TM789.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5162.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64))))))))) :::
    (one (pos Lift23.TM72.halt) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm95)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv5.tm325)) eq_refl) :::
    (one (pass EqvJoin02.TM2693.eqv (at_slot (slot RWLAccHaltv5.tm325))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75380)) :::
    (forever (neg RWL_mod_v4.nonhalt75394)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4525.eqv) (neg SBCv2_6x2_solved.nonhalt97))) :::
    (forever (neg CTLv1.nonhalt16881)) :::
    (forever (neg IndBGAS_Part01.nonhalt40)) :::
    (forever (pass_no Eqv_v2.TM1381.eqv (neg IndBGAS_Part01.nonhalt40))) :::
    (forever (pass_no Eqv_v2.TM1222.eqv (neg CTLv2_Part06_nonhalt396.nonhalt396))) :::
    (forever (pass_no Eqv_v2.TM2548.eqv (neg CTLv2_Part07_nonhalt398.nonhalt398))) :::
    (forever (neg CTLv2_Part03.nonhalt153)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75799)) :::
    (forever (neg CTLv1.nonhalt23649)) :::
    (forever (neg TCv1_Part01.tm196)) :::
    (forever (neg CTLv2_Part03.nonhalt188)) :::
    (one (pass EqvJoin01.TM973.eqv (pass (@iff_sym _ _ EqvJoin03.TM3506.eqv) (pass EqvJoin01.TM1020.eqv (at_slot (slot RWLAccHaltv3_Part01.tm28))))) eq_refl) :::
    (forever (neg SOBCv13.TM13.nonhalt)) :::
    (one (pass EqvJoin01.TM174.eqv (at_slot (slot RWLAccHaltv5.tm325))) eq_refl) :::
    (one (pass EqvJoin01.TM175.eqv (pass EqvJoin02.TM2693.eqv (at_slot (slot RWLAccHaltv5.tm325)))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12839)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4249.eqv) (pass_no EqvJoin01.TM785.eqv (neg NG_v1_Part01.nonhalt12210)))) :::
    (forever (neg RRBAv4.tm191)) :::
    (forever (neg BLECv2.TM1.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt12243)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM619.eqv) (pass_no EqvJoin01.TM498.eqv (neg CTLv1.nonhalt36002)))) :::
    (forever (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm34)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM789.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5162.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4574.eqv) (pass_no EqvJoin02.TM2282.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2275.eqv) (pass_no Eqv_v2.TM597.eqv (neg SBCv2_6x2_solved.nonhalt64)))))))) :::
    (forever (pass_no EqvJoin02.TM1918.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1910.eqv) (neg NG_v1_Part02.nonhalt12410)))) :::
    (forever (neg NG_v1_Part02.nonhalt13340)) :::
    (forever (pass_no Eqv_v2.TM1720.eqv (neg IndBECv1.Eat1Digit.nonhalt2))) :::
    (forever (neg CGASv4.TM4.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM395.eqv (pass_no Eqv_v3.TM396.eqv (neg CGASv4.TM4.nonhalt)))) :::
    (forever (pass_no Eqv_v2.TM2522.eqv (neg Loop4v1.TM7.nonhalt))) :::
    (forever (neg CPS_LRU_v3.nonhalt46762)) ::: nilC).
Qed.

Lemma part054 : Covers (List.map TM_from_str block054).
Proof.
  exact (
    (forever (neg CPS_LRU_v4.nonhalt68705)) :::
    (forever (pass_no Eqv_v3.TM271.eqv (neg PR54Anchor.TM4.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM401.eqv (neg PR54Anchor.TM2.nonhalt))) :::
    (forever (neg RRBAv1_Part01.tm120)) :::
    (forever (neg RWL_mod_v3.nonhalt57136)) :::
    (forever (pass_no EqvJoin01.TM758.eqv (neg CTLv1.nonhalt18761))) :::
    (forever (pass_no EqvJoin02.TM1664.eqv (neg NG_v1_Part02.nonhalt12531))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4526.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4456.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1891.eqv) (neg NG_v1_Part02.nonhalt12531))))) :::
    (forever (neg RWL_mod_v4.nonhalt71826)) :::
    (forever (neg CSv1.TM23.nonhalt)) :::
    (forever (neg CPS_LRU_v4.nonhalt67819)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4947.eqv) (neg CTLv1.nonhalt12248))) :::
    (one (at_slot (slot RWLAccHaltv1.tm855)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1516)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm556)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2285.eqv (pass_no Eqv_v3.TM265.eqv (pass_no Eqv_v3.TM266.eqv (neg SOCMisc.TM5.nonhalt))))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt46)) :::
    (forever (neg IndSBCv1.nonhalt77)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM655.eqv) (pass_no EqvJoin01.TM1305.eqv (neg Indv3_Part05.nonhalt1410)))) :::
    (forever (neg NG_v1_Part03.nonhalt13477)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm75)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11760)) :::
    (forever (pass_no Eqv_v2.TM312.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM270.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2081.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))))) :::
    (forever (pass_no Eqv_v2.TM1775.eqv (neg RGRv3.TM1.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM451.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2082.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2)))))) :::
    (one (pass Eqv_v2.TM409.eqv (at_slot (slot RWLAccHaltv7_Part01_tm9_tm10.tm10))) eq_refl) :::
    (one (pass EqvJoin01.TM561.eqv (at_slot (slot RWLAccHaltv1.tm1247))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2081.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2082.eqv) (pass_no EqvJoin02.TM2076.eqv (pass_no Eqv_v2.TM1484.eqv (neg RGRv1.nonhalt2))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2138.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))) :::
    (forever (pass_no EqvJoin02.TM1665.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))) :::
    (forever (pass_no Eqv_Misc.TM44.eqv (neg M_1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RCHHH_0RA0LD.TM1.nonhalt))) :::
    (forever (neg RWL_mod_v4.nonhalt73501)) :::
    (forever (neg CPS_LRU_v4.nonhalt68750)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77206)) :::
    (forever (pass_no EqvJoin02.TM1666.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2696.eqv) (neg RWL_mod_v5_Part04.nonhalt77206)))) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77186)) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt42)) :::
    (forever (neg NG_v1_Part01.nonhalt11243)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2140.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))) :::
    (one (pass Eqv_v2.TM1024.eqv (pos CCA9.TM26.halt)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm504)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2699.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5085.eqv) (neg CPS_LRU_v4.nonhalt68750)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM177.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2695.eqv) (neg RWL_mod_v5_Part04.nonhalt77206)))) :::
    (forever (neg NG_v1_Part02.nonhalt13353)) :::
    (forever (neg NG_v1_Part01.nonhalt11795)) :::
    (forever (neg NG_v1_Part01.nonhalt12323)) :::
    (forever (neg NG_v1_Part02.nonhalt12489)) :::
    (one (pass EqvJoin02.TM1667.eqv (at_slot (slot UBRRBAHaltv2.tm34))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12271)) :::
    (forever (neg NG_v1_Part02.nonhalt13323)) :::
    (forever (neg NG_v1_Part02.nonhalt12483)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM966.eqv) (pass (@iff_sym _ _ EqvJoin03.TM3454.eqv) (pass Eqv_v2.TM2583.eqv (pass EqvJoin02.TM1667.eqv (at_slot (slot UBRRBAHaltv2.tm34)))))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13274)) :::
    (forever (neg CPS_LRU_v4.nonhalt66440)) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2572.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm566))) eq_refl) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM2573.eqv) (at_slot (slot RWLAccHaltv3_Part02.tm566))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM689.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4731.eqv) (neg NG_v1_Part01.nonhalt12323)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2700.eqv) (neg CPS_LRU_v4.nonhalt66440))) :::
    (one (pass Eqv_v2.TM932.eqv (at_slot (slot UBRRBAHaltv2.tm37))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11448)) :::
    (forever (pass_no EqvJoin02.TM2701.eqv (neg RWL_mod_v5_Part04.nonhalt77206))) :::
    (forever (pass_no EqvJoin02.TM2702.eqv (neg NG_v1_Part01.nonhalt11243))) :::
    (forever (neg NG_v1_Part02.nonhalt13328)) :::
    (forever (neg NG_v1_Part02.nonhalt13288)) :::
    (forever (neg NG_v1_Part02.nonhalt13309)) :::
    (forever (neg NG_v1_Part03.nonhalt13510)) :::
    (forever (pass_no EqvJoin01.TM176.eqv (pass_no EqvJoin02.TM2699.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5085.eqv) (neg CPS_LRU_v4.nonhalt68750))))) :::
    (forever (neg NG_v1_Part01.nonhalt12101)) :::
    (forever (pass_no EqvJoin02.TM2704.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340)))) :::
    (forever (neg NG_v1_Part02.nonhalt13304)) :::
    (forever (pass_no EqvJoin02.TM1668.eqv (pass_no EqvJoin02.TM2699.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5085.eqv) (neg CPS_LRU_v4.nonhalt68750))))) :::
    (forever (neg NG_v1_Part02.nonhalt13335)) :::
    (forever (pass_no EqvJoin02.TM1669.eqv (pass_no EqvJoin02.TM2704.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340))))) :::
    (forever (neg NG_v1_Part01.nonhalt11979)) :::
    (forever (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340))) :::
    (forever (neg NG_v1_Part02.nonhalt13277)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2703.eqv) (neg NG_v1_Part02.nonhalt13288))) :::
    (forever (pass_no EqvJoin02.TM1670.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340)))) :::
    (forever (neg NG_v1_Part02.nonhalt13294)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5085.eqv) (neg CPS_LRU_v4.nonhalt68750))) :::
    (forever (neg NG_v1_Part02.nonhalt13225)) :::
    (forever (neg NG_v1_Part01.nonhalt11738)) :::
    (forever (neg NG_v1_Part02.nonhalt13372)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2695.eqv) (neg RWL_mod_v5_Part04.nonhalt77206))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2696.eqv) (neg RWL_mod_v5_Part04.nonhalt77206))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2698.eqv) (neg NG_v1_Part01.nonhalt11243))) :::
    (forever (neg NG_v1_Part01.nonhalt11605)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4733.eqv) (pass_no EqvJoin02.TM2704.eqv (pass_no EqvJoin01.TM562.eqv (neg NG_v1_Part02.nonhalt13340))))) :::
    (forever (pass_no EqvJoin02.TM2705.eqv (neg NG_v1_Part01.nonhalt11738))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4732.eqv) (neg NG_v1_Part02.nonhalt13288))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM822.eqv) (pass_no EqvJoin01.TM1400.eqv (neg Indv7.tm144)))) :::
    (forever (neg CTLv1.nonhalt702)) :::
    (forever (pass_no EqvJoin02.TM2706.eqv (neg CTLv1.nonhalt702))) :::
    (one (pass Eqv_v2.TM274.eqv (at_slot (slot RRBAHaltv1_Short.tm4))) eq_refl) :::
    (forever (neg FARv4.nonhalt5)) :::
    (forever (pass_no Eqv_v2.TM2294.eqv (neg FARv4.nonhalt5))) ::: nilC).
Qed.

Lemma part053
    (k7319 : Known (TM_from_str (List.nth 2 block053 "")))
    (k7337 : Known (TM_from_str (List.nth 20 block053 ""))) : Covers (List.map TM_from_str block053).
Proof.
  exact (
    (forever (pass_no EqvJoin02.TM1948.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1910.eqv) (neg NG_v1_Part02.nonhalt12410)))) :::
    (one (pass EqvJoin02.TM2707.eqv (at_slot (slot RWLAccHaltv3_Part01.tm270))) eq_refl) :::
    k7319 :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2697.eqv) (neg RWL_mod_v5_Part04.nonhalt77206))) :::
    (forever (neg BGASv2.TM30.nonhalt)) :::
    (one (pass EqvJoin04.TM4529.eqv (pass Eqv_v3.TM194.eqv (pos SOBCv8.TM23.halt))) eq_refl) :::
    (forever (neg CTLv1.nonhalt20162)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2694.eqv) (neg CPS_LRU_v4.nonhalt68750))) :::
    (forever (pass_no EqvJoin01.TM1391.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2151.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1798.eqv) (pass_no EqvJoin01.TM1392.eqv (pass_no EqvJoin01.TM1324.eqv (neg Indv3_Part03.nonhalt912))))) :::
    (forever (pass_no EqvJoin03.TM4038.eqv (neg NG_v1_Part02.nonhalt12415))) :::
    (forever (neg RWL_mod_v3.nonhalt56136)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM2826.eqv) (neg Indv3_Part04.nonhalt1170))) :::
    (forever (pass_no EqvJoin01.TM974.eqv (neg NG_v1_Part01.nonhalt11982))) :::
    (forever (neg RWL_mod_v4.nonhalt71561)) :::
    (forever (neg NG_v1_Part01.nonhalt10604)) :::
    (one (pass EqvJoin01.TM759.eqv (pass (@iff_sym _ _ EqvJoin02.TM2032.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265)))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1898.eqv (pass_no EqvJoin02.TM1899.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1907.eqv) (neg RRBAv9.tm8))))) :::
    (forever (neg IndBECv1.Others.nonhalt20)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm315)) eq_refl) :::
    k7337 :::
    (forever (neg Indv3_Part05.nonhalt1504)) :::
    (forever (neg Loop4v1.TM57.nonhalt)) :::
    (forever (neg Loop4v1.TM58.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1391.eqv (pass_no (@iff_sym _ _ Eqv.TM21.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM251.eqv) (neg LongLoopv3_TM1.TM3.nonhalt))))) :::
    (forever (neg M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM480.eqv (pass_no Eqv_v3.TM481.eqv (neg M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.nonhalt)))) :::
    (forever (pass_no EqvJoin02.TM1671.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt)))) :::
    (forever (pass_no EqvJoin04.TM4594.eqv (pass_no Eqv_v2.TM2309.eqv (neg Loop4v1.TM17.nonhalt)))) :::
    (forever (neg IndBGAS_Part01.nonhalt130)) :::
    (one (pass Eqv_v3.TM236.eqv (pos SOTCv1.TM5.halt)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm126)) eq_refl) :::
    (one (pass EqvJoin01.TM563.eqv (at_slot (slot RWLAccHaltv3_Part02.tm612))) eq_refl) :::
    (forever (neg Indv3_Part04.nonhalt975)) :::
    (forever (neg NG_v1_Part01.nonhalt10116)) :::
    (one (pass EqvJoin01.TM760.eqv (at_slot (slot RWLAccHaltv5.tm379))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2886)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm808)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76956)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1389.eqv) (pass_no EqvJoin01.TM673.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2140.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))) :::
    (forever (pass_no Eqv_v2.TM814.eqv (neg IndSBCv1.nonhalt14))) :::
    (forever (neg CPS_LRU_v4.nonhalt69072)) :::
    (one (pass EqvJoin01.TM178.eqv (pass EqvJoin02.TM1986.eqv (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (one (pass EqvJoin01.TM179.eqv (pass EqvJoin04.TM4495.eqv (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216)))))) eq_refl) :::
    (one (pass EqvJoin04.TM4501.eqv (pass (@iff_sym _ _ EqvJoin04.TM4494.eqv) (pass EqvJoin04.TM4640.eqv (at_slot (slot RWLAccHaltv3_Part01.tm216))))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2709.eqv) (pass_no EqvJoin04.TM4595.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))))) :::
    (forever (pass_no EqvJoin04.TM4595.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))))) :::
    (forever (neg CTLv1.nonhalt13023)) :::
    (forever (neg CTLv1.nonhalt9684)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76896)) :::
    (forever (neg NG_v1_Part01.nonhalt9981)) :::
    (forever (pass_no EqvJoin02.TM1939.eqv (neg CPS_LRU_v4.nonhalt67100))) :::
    (forever (neg NG_v1_Part01.nonhalt9378)) :::
    (forever (neg SOC_3_3_v3.TM3.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt9634)) :::
    (forever (pass_no EqvJoin02.TM1672.eqv (pass_no EqvJoin04.TM4595.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))))) :::
    (forever (pass_no EqvJoin02.TM1673.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2709.eqv) (pass_no EqvJoin04.TM4595.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))))))) :::
    (forever (pass_no EqvJoin02.TM1674.eqv (pass_no EqvJoin02.TM2708.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368)))))))) :::
    (forever (pass_no EqvJoin01.TM761.eqv (pass_no EqvJoin02.TM2402.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))) :::
    (forever (pass_no EqvJoin02.TM2710.eqv (pass_no EqvJoin01.TM757.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4840.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM78.eqv) (pass_no EqvJoin04.TM4698.eqv (neg RWL_mod_v5_First.nonhalt76368))))))) :::
    (forever (neg PR69Shared.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1680.eqv (neg SOCSSv3.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2711.eqv (pass_no EqvJoin04.TM4550.eqv (neg CTLv1.nonhalt13477)))) :::
    (forever (pass_no EqvJoin02.TM2712.eqv (neg CTLv1.nonhalt13753))) :::
    (forever (neg NG_v1_Part03.nonhalt13528)) :::
    (forever (neg IndBGAS_Part02.nonhalt33)) :::
    (forever (neg IndBGAS_Part02.nonhalt29)) :::
    (forever (neg FIBv3.TM3.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM172.eqv (neg FIBv3.TM3.nonhalt))) ::: nilC).
Qed.

Lemma part052
    (k7512 : Known (TM_from_str (List.nth 124 block052 "")))
    (k7503 : Known (TM_from_str (List.nth 115 block052 "")))
    (k8541 : Known (TM_from_str (List.nth 15 block047 "")))
    (k7485 : Known (TM_from_str (List.nth 97 block052 "")))
    (k1535 : Known (TM_from_str (List.nth 15 block099 "")))
    (k7508 : Known (TM_from_str (List.nth 120 block052 "")))
    (k7482 : Known (TM_from_str (List.nth 94 block052 "")))
    (k4266 : Known (TM_from_str (List.nth 93 block080 "")))
    (k1547 : Known (TM_from_str (List.nth 27 block099 "")))
    (k7491 : Known (TM_from_str (List.nth 103 block052 "")))
    (k7492 : Known (TM_from_str (List.nth 104 block052 "")))
    (k7559 : Known (TM_from_str (List.nth 171 block052 "")))
    (k7572 : Known (TM_from_str (List.nth 184 block052 "")))
    (k7626 : Known (TM_from_str (List.nth 238 block052 "")))
    (k7662 : Known (TM_from_str (List.nth 274 block052 ""))) : Covers (List.map TM_from_str block052).
Proof.
  exact (
    (forever (pass_no EqvJoin04.TM4867.eqv (neg BECv4.TM4.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM949.eqv) (pass_no EqvJoin04.TM5201.eqv (neg RWL_mod_v4.nonhalt65243)))) :::
    (forever (neg NG_v1_Part01.nonhalt9551)) :::
    (forever (neg RRBAv5.tm1329)) :::
    (forever (pass_no EqvJoin03.TM4041.eqv (neg RRBAv4.tm1131))) :::
    (forever (pass_no EqvJoin03.TM4042.eqv (neg RRBAv4.tm1131))) :::
    (forever (neg RRBAv4.tm1263)) :::
    (forever (pass_no EqvJoin02.TM2713.eqv (neg RRBAv5.tm1329))) :::
    (forever (neg NG_v1_Part01.nonhalt9146)) :::
    (one (pass Eqv_v2.TM1573.eqv (at_slot (slot LongAccHaltv1_Part01_tm12_tm13.tm13))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM129.eqv (pass_no Eqv_v3.TM254.eqv (neg LongAccv1_Part02_tm28_tm29.tm29)))) :::
    (forever (pass_no Eqv.TM43.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt)))) :::
    (forever (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM436.eqv (pass_no Eqv_v3.TM437.eqv (neg PR96_104Shared.TM104.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM433.eqv (pass_no Eqv.TM42.eqv (pass_no Eqv.TM43.eqv (pass_no Eqv.TM44.eqv (neg PR96_104Shared.TM104.nonhalt)))))) :::
    (forever (neg FARv3.nonhalt204)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt14)) :::
    (forever (pass_no EqvJoin02.TM2714.eqv (neg SBCv1_6x2_solved.nonhalt14))) :::
    (forever (pass_no EqvJoin02.TM2715.eqv (pass_no EqvJoin02.TM2714.eqv (neg SBCv1_6x2_solved.nonhalt14)))) :::
    (forever (neg NG_v1_Part01.nonhalt9731)) :::
    (forever (neg NG_v1_Part02.nonhalt13259)) :::
    (forever (neg NG_v1_Part01.nonhalt12024)) :::
    (forever (pass_no EqvJoin03.TM4043.eqv (neg NG_v1_Part01.nonhalt12024))) :::
    (forever (neg RWL_mod_v3.nonhalt56662)) :::
    (forever (pass_no EqvJoin01.TM1314.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2149.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))))) :::
    (one (at_slot (slot RWLAccHaltv1.tm642)) eq_refl) :::
    (one (pass EqvJoin02.TM2716.eqv (at_slot (slot RWLAccHaltv1.tm642))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm467)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt12051)) :::
    (forever (neg CPS_LRU_v3.nonhalt47669)) :::
    (forever (pass_no EqvJoin02.TM2717.eqv (neg CPS_LRU_v3.nonhalt47669))) :::
    (forever (neg CTLv2_Part07_nonhalt399.nonhalt399)) :::
    (forever (neg CPS_LRU_v4.nonhalt66945)) :::
    (forever (pass_no Eqv_v2.TM1365.eqv (pass_no EqvJoin03.TM3749.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3748.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt))))))) :::
    (forever (pass_no EqvJoin02.TM2718.eqv (neg CPS_LRU_v4.nonhalt66945))) :::
    (forever (neg Loop4Mono_v3.TM1.nonhalt)) :::
    (forever (neg TCv1_Part01.tm308)) :::
    (forever (pass_no EqvJoin02.TM2719.eqv (neg FARv4.nonhalt87))) :::
    (forever (neg NG_v1_Part02.nonhalt13267)) :::
    (forever (pass_no Eqv_v2.TM1198.eqv (neg FARv1_Part01.nonhalt63))) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt25)) :::
    (forever (pass_no EqvJoin02.TM2720.eqv (neg RRBAv1_Part01.tm99))) :::
    (forever (neg NG_v1_Part01.nonhalt12334)) :::
    (forever (neg CTLv2_Tail.nonhalt659)) :::
    (one (pass Eqv_v2.TM1552.eqv (pos PR47Shared.TM1.halt)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM48.eqv) (pass Eqv_Misc.TM50.eqv (root (one (pass (@iff_sym _ _ Eqv_Misc.TM50.eqv) (pos CCA3.TM1.halt)) eq_refl)))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_Last.tm187)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2721.eqv (neg NG_v1_Part02.nonhalt13267))) :::
    (forever (neg Indv6.tm206)) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM525.eqv) (pass Eqv_v3.TM620.eqv (pass Eqv_v2.TM1552.eqv (pos PR47Shared.TM1.halt)))) eq_refl) :::
    (one (pass Eqv_v3.TM620.eqv (pass Eqv_v2.TM1552.eqv (pos PR47Shared.TM1.halt))) eq_refl) :::
    (one (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))) eq_refl) :::
    (one (pass Eqv.TM4.eqv (root k7512)) eq_refl) :::
    (forever (neg Indv1.nonhalt628)) :::
    (forever (pass_no EqvJoin02.TM2722.eqv (neg Indv1.nonhalt628))) :::
    (forever (pass_no EqvJoin04.TM4734.eqv (neg Indv1.nonhalt628))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5089.eqv) (pass_no EqvJoin02.TM2722.eqv (neg Indv1.nonhalt628)))) :::
    (forever (pass_no EqvJoin02.TM2723.eqv (pass_no EqvJoin04.TM4734.eqv (neg Indv1.nonhalt628)))) :::
    (forever (pass_no EqvJoin02.TM2724.eqv (pass_no EqvJoin04.TM4734.eqv (neg Indv1.nonhalt628)))) :::
    (forever (pass_no EqvJoin02.TM2725.eqv (pass_no EqvJoin04.TM4734.eqv (neg Indv1.nonhalt628)))) :::
    (forever (pass_no EqvJoin03.TM4044.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5089.eqv) (pass_no EqvJoin02.TM2722.eqv (neg Indv1.nonhalt628))))) :::
    (forever (pass_no EqvJoin03.TM4045.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5089.eqv) (pass_no EqvJoin02.TM2722.eqv (neg Indv1.nonhalt628))))) :::
    (forever (pass_no EqvJoin02.TM2726.eqv (pass_no EqvJoin04.TM4734.eqv (neg Indv1.nonhalt628)))) :::
    (forever (pass_no EqvJoin02.TM2727.eqv (pass_no EqvJoin04.TM4734.eqv (neg Indv1.nonhalt628)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1936.eqv) (neg RWL_mod_v5_Part04.nonhalt77273))) :::
    (forever (neg Indv3_Part04.nonhalt1018)) :::
    (forever (pass_no Eqv_v2.TM1916.eqv (neg CSv1.TM15.nonhalt))) :::
    (forever (neg CTLv1.nonhalt22166)) :::
    (forever (pass_no Eqv_v2.TM1941.eqv (neg SBCv1_6x2_solved.nonhalt153))) :::
    (forever (neg NG_v1_Part01.nonhalt11886)) :::
    (forever (pass_no EqvJoin01.TM1045.eqv (neg CPS_LRU_v4.nonhalt65794))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm337)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm485)) eq_refl) :::
    (one (pass Eqv_v3.TM579.eqv (pass Eqv_v4.TM3.eqv (pass Eqv.TM82.eqv (root k7503)))) eq_refl) :::
    (one (pass Eqv_v2.TM2251.eqv (pos PR_SOMDC23Halt.TM4.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM1864.eqv (pass (@iff_sym _ _ Eqv_v3.TM554.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2554.eqv) (pass Eqv_v3.TM579.eqv (pass Eqv_v4.TM3.eqv (pass Eqv.TM82.eqv (root k7503))))))) eq_refl) :::
    (one (pass Eqv_v3.TM128.eqv (pass Eqv.TM9.eqv (root k8541))) eq_refl) :::
    (one (pass Eqv_v2.TM1044.eqv (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM775.eqv (pass Eqv_v3.TM115.eqv (pass Eqv_v3.TM116.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1204.eqv (pass (@iff_sym _ _ Eqv_v3.TM121.eqv) (pass (@iff_sym _ _ Eqv_v3.TM120.eqv) (pass (@iff_sym _ _ Eqv_v3.TM119.eqv) (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))))))))) eq_refl) :::
    (one (pass Eqv.TM81.eqv (pass (@iff_sym _ _ Eqv_v3.TM121.eqv) (pass (@iff_sym _ _ Eqv_v3.TM120.eqv) (pass (@iff_sym _ _ Eqv_v3.TM119.eqv) (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM22.eqv) (pass Eqv_Misc_v2.TM67.eqv (pass Eqv_Misc.TM10.eqv (root k7508)))) eq_refl) :::
    (one (pass Eqv_v2.TM2304.eqv (pass Eqv_Misc.TM66.eqv (pos PR_SOMDC23Halt.TM1.halt))) eq_refl) :::
    (one (pass Eqv_v3.TM125.eqv (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))))))))) eq_refl) :::
    (one (pass Eqv_v3.TM116.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535))))) eq_refl) :::
    (one (pass EqvJoin01.TM762.eqv (at_slot (slot RWLAccHaltv3_Part01.tm237))) eq_refl) :::
    (one (pass Eqv_v3.TM124.eqv (pass Eqv_v3.TM125.eqv (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))))))))) eq_refl) :::
    (one (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1306.eqv (root k1535)) eq_refl) :::
    (one (pass Eqv_v3.TM127.eqv (pass Eqv_v3.TM128.eqv (pass Eqv.TM9.eqv (root k8541)))) eq_refl) :::
    (one (pass Eqv_v3.TM123.eqv (pass Eqv_v3.TM124.eqv (pass Eqv_v3.TM125.eqv (pass Eqv_v3.TM126.eqv (pass Eqv.TM10.eqv (pass (@iff_sym _ _ Eqv_Misc.TM23.eqv) (pass (@iff_sym _ _ Eqv_v2.TM44.eqv) (pass (@iff_sym _ _ Eqv.TM102.eqv) (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))))))))))) eq_refl) :::
    (one (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535))) eq_refl) :::
    (one (pass EqvJoin04.TM4735.eqv (pass EqvJoin01.TM762.eqv (at_slot (slot RWLAccHaltv3_Part01.tm237)))) eq_refl) :::
    (one (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))) eq_refl) :::
    k7482 :::
    (one (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266)))) eq_refl) :::
    (one (pass Eqv.TM82.eqv (root k7503)) eq_refl) :::
    k7485 :::
    (one (pass Eqv_v3.TM575.eqv (pass Eqv_v2.TM1615.eqv (pass Eqv_v3.TM199.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM2558.eqv (root k1547)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1597.eqv) (pass Eqv_v4.TM22.eqv (pass Eqv_v2.TM1087.eqv (root k7508)))) eq_refl) :::
    (one (pass Eqv_v3.TM117.eqv (pass Eqv_v3.TM118.eqv (pass Eqv.TM5.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))))) eq_refl) :::
    k7491 :::
    k7492 :::
    (one (pass Eqv_v3.TM118.eqv (pass Eqv.TM5.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))) eq_refl) :::
    (one (pass Eqv_v2.TM926.eqv (pass Eqv.TM86.eqv (pass (@iff_sym _ _ Eqv_v2.TM1706.eqv) (pass Eqv_v3.TM578.eqv (pass Eqv_v2.TM2251.eqv (pos PR_SOMDC23Halt.TM4.halt)))))) eq_refl) :::
    (one (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503))) eq_refl) :::
    (one (pass Eqv_v2.TM2176.eqv (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))) eq_refl) :::
    (one (pass Eqv.TM7.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266)))))) eq_refl) :::
    (one (pos PR_SOMDC23Halt.TM1.halt) eq_refl) :::
    (one (pass Eqv.TM5.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))) eq_refl) :::
    (one (pass Eqv_v2.TM320.eqv (pass Eqv_v3.TM203.eqv (pass Eqv.TM12.eqv (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM2485.eqv (pass Eqv_Misc.TM62.eqv (root k4266))) eq_refl) :::
    k7503 :::
    (one (pass Eqv.TM83.eqv (root k7485)) eq_refl) :::
    (one (pass Eqv_v2.TM1451.eqv (pass Eqv_v3.TM201.eqv (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))))) eq_refl) :::
    (one (pos PR_SOMDC23Halt.TM2.halt) eq_refl) :::
    (one (pass Eqv.TM80.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266)))))) eq_refl) :::
    k7508 :::
    (one (pass Eqv_v3.TM577.eqv (root k7512)) eq_refl) :::
    (one (pass Eqv_v2.TM724.eqv (root (one (at_slot (slot SOC1827.TM18.halt)) eq_refl))) eq_refl) :::
    (one (pass Eqv_v2.TM1053.eqv (pass Eqv_v4.TM24.eqv (pass Eqv_v2.TM73.eqv (root k7492)))) eq_refl) :::
    k7512 :::
    (one (pass Eqv_v3.TM578.eqv (pass Eqv_v2.TM2251.eqv (pos PR_SOMDC23Halt.TM4.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM2475.eqv (pass (@iff_sym _ _ Eqv_v3.TM559.eqv) (pass (@iff_sym _ _ Eqv_v3.TM554.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2554.eqv) (pass Eqv_v3.TM579.eqv (pass Eqv_v4.TM3.eqv (pass Eqv.TM82.eqv (root k7503)))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1780.eqv (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM2381.eqv (pass Eqv.TM12.eqv (pass (@iff_sym _ _ Eqv.TM85.eqv) (pass (@iff_sym _ _ Eqv.TM13.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1133.eqv) (pass (@iff_sym _ _ Eqv_Misc.TM20.eqv) (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))))) eq_refl) :::
    (one (pass Eqv_v2.TM80.eqv (pass Eqv_v3.TM202.eqv (pass Eqv_Misc.TM62.eqv (root k4266)))) eq_refl) :::
    (one (pass Eqv_v2.TM1921.eqv (pass Eqv_v4.TM23.eqv (pass Eqv_v2.TM408.eqv (pos PR_SOMDC23Halt.TM1.halt)))) eq_refl) :::
    (one (pass Eqv_v2.TM700.eqv (pass Eqv_v3.TM200.eqv (pass (@iff_sym _ _ Eqv_v2.TM2401.eqv) (pass Eqv_v3.TM577.eqv (root k7512))))) eq_refl) :::
    (one (pass Eqv_v3.TM122.eqv (pass Eqv.TM82.eqv (root k7503))) eq_refl) :::
    (one (pass Eqv_v4.TM3.eqv (pass Eqv.TM82.eqv (root k7503))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4046.eqv (neg CTLv2_Part03.nonhalt358))) :::
    (forever (pass_no EqvJoin03.TM4047.eqv (neg CTLv2_Part03.nonhalt358))) :::
    (forever (neg CTLv1.nonhalt16228)) :::
    (one (pass Eqv_v2.TM16.eqv (pos SOTCv1.TM3.halt)) eq_refl) :::
    (forever (neg CTLv2_Part03.nonhalt365)) :::
    (forever (pass_no Eqv_v2.TM2633.eqv (neg HLv2_Part02.nonhalt57))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1675.eqv) (neg HLv2_Part02.nonhalt59))) :::
    (forever (pass_no Eqv_v2.TM1036.eqv (neg HLv2_Part02.nonhalt60))) :::
    (forever (neg HLv2_Part02.nonhalt59)) :::
    (forever (neg TCv1_Part01.tm318)) :::
    (one (pos SOBCv8.TM18.halt) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm125)) eq_refl) :::
    (one (pass EqvJoin02.TM2728.eqv (at_slot (slot RWLAccHaltv3_Part01.tm125))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm694)) eq_refl) :::
    (forever (neg CTLv1.nonhalt18917)) :::
    (forever (neg IndBGAS_Part01.nonhalt114)) :::
    (one (pos SOBCv5.TM59.halt) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13256)) :::
    (forever (pass_no EqvJoin02.TM2729.eqv (neg NG_v1_Part02.nonhalt13256))) :::
    (forever (neg IndBGAS_Part01.nonhalt113)) :::
    (forever (neg IndBGAS_Part01.nonhalt111)) :::
    (forever (neg Indv1.nonhalt313)) :::
    (forever (pass_no EqvJoin02.TM2730.eqv (neg Indv1.nonhalt313))) :::
    (forever (pass_no EqvJoin04.TM4736.eqv (neg Indv1.nonhalt313))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5090.eqv) (pass_no EqvJoin02.TM2730.eqv (neg Indv1.nonhalt313)))) :::
    (forever (pass_no EqvJoin02.TM2731.eqv (pass_no EqvJoin04.TM4736.eqv (neg Indv1.nonhalt313)))) :::
    (forever (pass_no EqvJoin02.TM2732.eqv (pass_no EqvJoin04.TM4736.eqv (neg Indv1.nonhalt313)))) :::
    (forever (pass_no EqvJoin02.TM2733.eqv (pass_no EqvJoin04.TM4736.eqv (neg Indv1.nonhalt313)))) :::
    (forever (pass_no EqvJoin03.TM4048.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5090.eqv) (pass_no EqvJoin02.TM2730.eqv (neg Indv1.nonhalt313))))) :::
    (forever (pass_no EqvJoin03.TM4049.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5090.eqv) (pass_no EqvJoin02.TM2730.eqv (neg Indv1.nonhalt313))))) :::
    (forever (pass_no EqvJoin02.TM2734.eqv (pass_no EqvJoin04.TM4736.eqv (neg Indv1.nonhalt313)))) :::
    (forever (pass_no EqvJoin02.TM2735.eqv (pass_no EqvJoin04.TM4736.eqv (neg Indv1.nonhalt313)))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm102)) eq_refl) :::
    (one (pass EqvJoin04.TM5024.eqv (at_slot (slot RWLAccHaltv3_Part02.tm414))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm630)) eq_refl) :::
    (one (pass EqvJoin04.TM4596.eqv (at_slot (slot UBRRBAHaltv2.tm102))) eq_refl) :::
    (one (pass EqvJoin02.TM2736.eqv (at_slot (slot RWLAccHaltv3_Part02.tm630))) eq_refl) :::
    k7559 :::
    (forever (neg CTLv1.nonhalt23081)) :::
    (forever (neg FARv1_Part01.nonhalt65)) :::
    (forever (pass_no EqvJoin01.TM1326.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2151.eqv) (pass_no EqvJoin01.TM1376.eqv (pass_no EqvJoin02.TM2028.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM1394.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2137.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1322.eqv) (pass_no EqvJoin01.TM673.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2140.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))) :::
    (forever (neg Indv3_Part01.nonhalt189)) :::
    (forever (pass_no Eqv_v2.TM187.eqv (pass_no EqvJoin02.TM1467.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM21.eqv) (pass_no EqvJoin03.TM3750.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3748.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM5041.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM2053.eqv) (neg SBCv4.TM17.nonhalt))))))) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt43)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1309.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1085.eqv) (pass_no EqvJoin01.TM676.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2138.eqv) (pass_no EqvJoin02.TM2139.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912)))))))))) :::
    (forever (pass_no EqvJoin03.TM4050.eqv (neg NG_v1_Part01.nonhalt12218))) :::
    (forever (pass_no EqvJoin02.TM1676.eqv (pass_no EqvJoin03.TM4050.eqv (neg NG_v1_Part01.nonhalt12218)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1319.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1128.eqv) (pass_no EqvJoin01.TM675.eqv (pass_no EqvJoin02.TM1665.eqv (pass_no (@iff_sym _ _ EqvJoin01.TM674.eqv) (pass_no EqvJoin01.TM1323.eqv (pass_no EqvJoin02.TM2012.eqv (neg Indv3_Part03.nonhalt912))))))))) :::
    k7572 :::
    (forever (pass_no EqvJoin02.TM2737.eqv (neg CPS_LRU_v4.nonhalt66945))) :::
    (forever (pass_no EqvJoin02.TM2738.eqv (neg CPS_LRU_v4.nonhalt66945))) :::
    (forever (pass_no EqvJoin02.TM1677.eqv (pass_no EqvJoin02.TM2738.eqv (neg CPS_LRU_v4.nonhalt66945)))) :::
    (forever (neg NG_v1_Part02.nonhalt13234)) :::
    (forever (neg CPS_LRU_v4.nonhalt61174)) :::
    (forever (neg CTLv1.nonhalt37544)) :::
    (forever (neg Indv4_Part02.nonhalt33)) :::
    (forever (neg RWL_mod_v4.nonhalt72997)) :::
    (forever (pass_no Eqv_v2.TM2510.eqv (neg FractalInv.TM6.nonhalt))) :::
    (forever (neg SOC_3_3_v1.tm40)) :::
    (forever (pass_no Eqv_v2.TM2443.eqv (neg SBCv5.TM19.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2530.eqv (neg SBCv2_6x2_solved.nonhalt162))) :::
    (forever (pass_no Eqv_v2.TM269.eqv (pass_no EqvJoin02.TM1468.eqv (neg SBCv1_6x2_solved.nonhalt200)))) :::
    (forever (pass_no Eqv_v2.TM1568.eqv (pass_no EqvJoin02.TM2168.eqv (neg SBCv1_6x2_solved.nonhalt200)))) :::
    (forever (neg FARv3.nonhalt245)) :::
    (forever (pass_no EqvJoin02.TM2739.eqv (neg FARv3.nonhalt245))) :::
    (forever (neg NG_v1_Part01.nonhalt10471)) :::
    (forever (neg SOC_2_4_v4.TM212.nonhalt)) :::
    (forever (neg CTLv2_Tail.nonhalt622)) :::
    (one (pass EqvJoin01.TM564.eqv (pass (@iff_sym _ _ EqvJoin02.TM2031.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2037.eqv) (pass (@iff_sym _ _ EqvJoin02.TM2162.eqv) (at_slot (slot UBRRBAHaltv2.tm47)))) eq_refl) :::
    (one (pass EqvJoin01.TM565.eqv (pass (@iff_sym _ _ EqvJoin02.TM2032.eqv) (at_slot (slot RWLAccHaltv3_Part01.tm265)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM730.eqv) (pass EqvJoin02.TM2161.eqv (pass (@iff_sym _ _ EqvJoin02.TM2162.eqv) (at_slot (slot UBRRBAHaltv2.tm47))))) eq_refl) :::
    (one (pass Eqv_v2.TM2018.eqv (pass Eqv_Misc.TM51.eqv (pos BLv2.TM1.halt))) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt9818)) :::
    (forever (pass_no Eqv_v2.TM437.eqv (pass_no EqvJoin02.TM2691.eqv (neg SBCv1_6x2_solved.nonhalt200)))) :::
    (one (pos CubicCapHalt_halt24.halt45) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1796.eqv (neg SBCv2_6x2_solved.nonhalt7))) :::
    (forever (pass_no Eqv_v2.TM1252.eqv (neg IndSBCv1.nonhalt41))) :::
    (forever (neg NG_v1_Part01.nonhalt11146)) :::
    (forever (neg NG_v1_Part03.nonhalt13623)) :::
    (forever (neg Indv1.nonhalt1348)) :::
    (forever (neg NG_v1_Part02.nonhalt13105)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2740.eqv) (neg RWL_mod_v3.nonhalt59541))) :::
    (forever (neg CTLv1.nonhalt18811)) :::
    (forever (neg RWL_mod_v3.nonhalt59541)) :::
    (forever (neg CTLv1.nonhalt34705)) :::
    (forever (neg Indv1.nonhalt3060)) :::
    (forever (neg CTLv2_Tail.nonhalt605)) :::
    (forever (neg Indv1.nonhalt1537)) :::
    (forever (pass_no EqvJoin04.TM5126.eqv (neg Indv1.nonhalt1537))) :::
    (forever (neg NG_v1_Part01.nonhalt7248)) :::
    (forever (pass_no EqvJoin04.TM4737.eqv (neg Indv1.nonhalt3060))) :::
    (forever (pass_no EqvJoin02.TM1678.eqv (pass_no EqvJoin04.TM4737.eqv (neg Indv1.nonhalt3060)))) :::
    (forever (pass_no EqvJoin03.TM4051.eqv (pass_no EqvJoin04.TM4737.eqv (neg Indv1.nonhalt3060)))) :::
    (forever (pass_no EqvJoin01.TM464.eqv (neg Indv3_Part05.nonhalt1591))) :::
    (forever (pass_no EqvJoin03.TM4052.eqv (pass_no EqvJoin04.TM4737.eqv (neg Indv1.nonhalt3060)))) :::
    (forever (neg CTLv2_Tail.nonhalt637)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt170)) :::
    (forever (pass_no EqvJoin02.TM2741.eqv (neg CTLv2_Tail.nonhalt637))) :::
    (forever (pass_no EqvJoin02.TM2742.eqv (neg CTLv2_Tail.nonhalt637))) :::
    (forever (pass_no EqvJoin02.TM2743.eqv (neg CTLv2_Tail.nonhalt637))) :::
    (forever (neg CTLv1.nonhalt23894)) :::
    k7626 :::
    (forever (neg NG_v1_Part01.nonhalt12146)) :::
    (one (at_slot (slot RWLAccHaltv5.tm29)) eq_refl) :::
    (forever (neg IndBGAS_Part02.nonhalt15)) :::
    (forever (neg Indv3_Part01.nonhalt281)) :::
    (forever (neg CTLv2_Part08.nonhalt495)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm532)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13299)) :::
    (forever (pass_no EqvJoin01.TM465.eqv (neg NG_v1_Part03.nonhalt13594))) :::
    (forever (neg CTLv2_Part02.nonhalt62)) :::
    (forever (pass_no Eqv_v2.TM944.eqv (neg CSv1.TM14.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv1.tm862)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1867.eqv (neg LongAccv1_Part01_tm1.tm16))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1679.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2534.eqv) (pass EqvJoin03.TM3680.eqv (at_slot (slot RWLAccHaltv9_Short.tm5))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2534.eqv) (pass EqvJoin03.TM3680.eqv (at_slot (slot RWLAccHaltv9_Short.tm5)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM507.eqv) (pass EqvJoin02.TM1460.eqv (at_slot (slot RWLAccHaltv9_Short.tm5)))) eq_refl) :::
    (one (pass Eqv_v2.TM1102.eqv (at_slot (slot RWLAccHaltv9_Short.tm5))) eq_refl) :::
    (forever (neg SOCSS.TM21.nonhalt)) :::
    (forever (neg Sk1Class2_v2.TM9.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76520)) :::
    (forever (neg RWL_mod_v3.nonhalt56955)) :::
    (forever (pass_no EqvJoin01.TM975.eqv (neg RWL_mod_v4.nonhalt68038))) :::
    (forever (pass_no EqvJoin02.TM2744.eqv (pass_no EqvJoin01.TM975.eqv (neg RWL_mod_v4.nonhalt68038)))) :::
    (forever (neg CTLv2_Tail.nonhalt665)) :::
    (forever (neg TCv1_Part01.tm309)) :::
    (forever (neg CTLv2_Part02.nonhalt65)) :::
    (forever (neg HLv2_Part01.nonhalt31)) :::
    (forever (neg SBCv1_6x2_solved.nonhalt39)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2745.eqv) (pass_no Eqv_v2.TM358.eqv (neg SBCv1_6x2_solved.nonhalt18)))) :::
    (forever (neg IndSBCv1.nonhalt81)) :::
    (forever (pass_no Eqv_v2.TM358.eqv (neg SBCv1_6x2_solved.nonhalt18))) :::
    (forever (pass_no Eqv_v2.TM741.eqv (neg SBCv1_6x2_solved.nonhalt153))) :::
    (forever (neg TCv1_Part01.tm11)) :::
    (forever (neg TCv1_Part01.tm38)) :::
    (one (pos Others_v3.TM7.halt) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4868.eqv (neg TCv1_Part01.tm38))) :::
    k7662 :::
    (forever (pass_no EqvJoin03.TM4053.eqv (pass_no EqvJoin04.TM4868.eqv (neg TCv1_Part01.tm38)))) :::
    (forever (pass_no EqvJoin02.TM1680.eqv (pass_no EqvJoin03.TM4053.eqv (pass_no EqvJoin04.TM4868.eqv (neg TCv1_Part01.tm38))))) :::
    (forever (pass_no EqvJoin01.TM180.eqv (neg NG_v1_Part02.nonhalt12669))) :::
    (forever (neg HLv1_native.nonhalt1)) ::: nilC).
Qed.

Lemma part051
    (k7685 : Known (TM_from_str (List.nth 18 block051 "")))
    (k8560 : Known (TM_from_str (List.nth 34 block047 "")))
    (k7724 : Known (TM_from_str (List.nth 57 block051 "")))
    (k7725 : Known (TM_from_str (List.nth 58 block051 "")))
    (k5360 : Known (TM_from_str (List.nth 103 block074 "")))
    (k7782 : Known (TM_from_str (List.nth 115 block051 "")))
    (k6274 : Known (TM_from_str (List.nth 98 block062 "")))
    (k7842 : Known (TM_from_str (List.nth 175 block051 "")))
    (k7853 : Known (TM_from_str (List.nth 186 block051 ""))) : Covers (List.map TM_from_str block051).
Proof.
  exact (
    (forever (neg CPS_LRU_v3.nonhalt55299)) :::
    (forever (neg NG_v1_Part01.nonhalt11117)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76348)) :::
    (forever (neg SOC_2_4_v3.TM117.nonhalt)) :::
    (one (pass EqvJoin01.TM1077.eqv (pass EqvJoin03.TM3948.eqv (at_slot (slot RWLAccHaltv5.tm5)))) eq_refl) :::
    (one (pass EqvJoin01.TM1123.eqv (at_slot (slot RWLAccHaltv5.tm5))) eq_refl) :::
    (one (pass EqvJoin01.TM1104.eqv (pass EqvJoin03.TM3949.eqv (at_slot (slot RWLAccHaltv5.tm5)))) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv2.tm63)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm52)) eq_refl) :::
    (one (pass EqvJoin03.TM4054.eqv (at_slot (slot RWLAccHaltv2_First.tm52))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm1398)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm890)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm110)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm140)) eq_refl) :::
    (one (pass EqvJoin02.TM2746.eqv (at_slot (slot RWLAccHaltv2_First.tm110))) eq_refl) :::
    (one (pass EqvJoin02.TM2747.eqv (at_slot (slot RWLAccHaltv2_First.tm110))) eq_refl) :::
    (one (pass EqvJoin02.TM2748.eqv (at_slot (slot RWLAccHaltv6.tm140))) eq_refl) :::
    (one (pass EqvJoin02.TM2749.eqv (at_slot (slot RWLAccHaltv2_First.tm110))) eq_refl) :::
    k7685 :::
    (one (pass Eqv_v4.TM27.eqv (root k8560)) eq_refl) :::
    (forever (neg FractalInv.TM9.nonhalt)) :::
    (forever (neg SOCSS.TM6.nonhalt)) :::
    (forever (neg M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.nonhalt)) :::
    (forever (neg Indv5_Part01.nonhalt28)) :::
    (forever (neg NG_v1_Part01.nonhalt9840)) :::
    (forever (neg FARv2.nonhalt23)) :::
    (forever (neg CTLv1.nonhalt10682)) :::
    (forever (pass_no EqvJoin02.TM2750.eqv (neg NG_v1_Part01.nonhalt10604))) :::
    (forever (neg CTLv2_Part08.nonhalt481)) :::
    (forever (pass_no EqvJoin03.TM4055.eqv (neg CTLv2_Part08.nonhalt481))) :::
    (forever (neg NG_v1_Part01.nonhalt11136)) :::
    (forever (neg RWL_mod_v5_First.nonhalt75902)) :::
    (forever (neg TranslatedBellv3.TM3.nonhalt)) :::
    (forever (neg CTLv1.nonhalt23930)) :::
    (forever (neg CTLv1.nonhalt39595)) :::
    (forever (neg IndBGAS_Part01.nonhalt119)) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm770)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt70245)) :::
    (forever (neg NG_v1_Part01.nonhalt12076)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1041)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75374)) :::
    (forever (neg CTLv1.nonhalt23670)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm361)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM466.eqv (neg RWL_mod_v5_First.nonhalt75847))) :::
    (forever (pass_no EqvJoin01.TM467.eqv (pass_no EqvJoin02.TM2102.eqv (neg RWL_mod_v5_First.nonhalt75847)))) :::
    (forever (pass_no EqvJoin02.TM2751.eqv (neg NG_v1_Part02.nonhalt12707))) :::
    (forever (pass_no EqvJoin02.TM2752.eqv (neg NG_v1_Part02.nonhalt12707))) :::
    (forever (neg NG_v1_Part02.nonhalt12553)) :::
    (forever (pass_no EqvJoin03.TM4056.eqv (neg NG_v1_Part02.nonhalt12553))) :::
    (one (pass Eqv_v2.TM1664.eqv (pass Eqv_Misc.TM46.eqv (pos M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF.TM1.halt))) eq_refl) :::
    (one (pass Eqv_v2.TM899.eqv (pass (@iff_sym _ _ Eqv_v2.TM248.eqv) (pass Eqv_v3.TM605.eqv (pos BECv10.TM5.halt)))) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt122)) :::
    (forever (pass_no Eqv_v2.TM1984.eqv (neg IndBGAS_Part01.nonhalt119))) :::
    (forever (pass_no Eqv_v2.TM1003.eqv (neg FARv1_Part01.nonhalt65))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76770)) :::
    (forever (neg CTLv1.nonhalt22519)) :::
    (forever (pass_no EqvJoin02.TM2753.eqv (neg RWL_mod_v5_Part03.nonhalt76770))) :::
    k7724 :::
    k7725 :::
    (forever (neg BECv4.TM5.nonhalt)) :::
    (one (pass Eqv_v2.TM489.eqv (root k5360)) eq_refl) :::
    (forever (neg SOCv1_6x2_solved.nonhalt68)) :::
    (forever (pass_no EqvJoin03.TM4057.eqv (neg SOCv1_6x2_solved.nonhalt68))) :::
    (forever (neg SOC_2_4_v3.TM93.nonhalt)) :::
    (forever (neg RWL_mod_v4.nonhalt73093)) :::
    (forever (pass_no EqvJoin02.TM2754.eqv (neg RWL_mod_v5_First.nonhalt75870))) :::
    (forever (neg SqrtSk17Like_v2.TM3.nonhalt)) :::
    (forever (neg SqrtSk17Like_v2.TM1.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM556.eqv (neg SBCv7.TM34.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM160.eqv (pass_no Eqv_v3.TM556.eqv (neg SBCv7.TM34.nonhalt)))) :::
    (forever (neg NG_v1_Part02.nonhalt13371)) :::
    (forever (pass_no EqvJoin02.TM2755.eqv (neg NG_v1_Part02.nonhalt13371))) :::
    (forever (neg SBCv7.TM34.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM159.eqv (neg SBCv7.TM34.nonhalt))) :::
    (forever (neg SqrtSk17Like_v2.TM2.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM229.eqv (neg SqrtSk17Like_v2.TM2.nonhalt))) :::
    (forever (neg SOMDCv1.TM19.nonhalt)) :::
    (forever (neg SOMDCv1.TM17.nonhalt)) :::
    (forever (neg CTLv2_Part03.nonhalt320)) :::
    (forever (neg CTLv1.nonhalt10643)) :::
    (forever (pass_no EqvJoin03.TM4058.eqv (neg CTLv1.nonhalt10643))) :::
    (one (pass Eqv_v3.TM591.eqv (pass Eqv_v2.TM1661.eqv (pass Eqv_v3.TM300.eqv (pass Eqv_v3.TM301.eqv (pass Eqv_v3.TM302.eqv (pass Eqv_Misc_v2.TM76.eqv (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt))))))))) eq_refl) :::
    (forever (neg NG_v1_Part04.nonhalt13728)) :::
    (forever (pass_no EqvJoin02.TM2756.eqv (neg NG_v1_Part04.nonhalt13728))) :::
    (forever (pass_no EqvJoin02.TM1681.eqv (neg NG_v1_Part04.nonhalt13728))) :::
    (forever (pass_no EqvJoin04.TM5025.eqv (neg NG_v1_Part04.nonhalt13728))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM592.eqv) (pass Eqv_v3.TM592.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt)))) eq_refl) :::
    (one (pass Eqv_v2.TM1661.eqv (pass Eqv_v3.TM300.eqv (pass Eqv_v3.TM301.eqv (pass Eqv_v3.TM302.eqv (pass Eqv_Misc_v2.TM76.eqv (pass Eqv_v3.TM304.eqv (pass Eqv_v3.TM305.eqv (pos PR_ChaoticBell4.TM3.halt)))))))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13270)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76722)) :::
    (forever (pass_no Eqv_v2.TM2155.eqv (neg SBCv2.nonhalt7))) :::
    (forever (neg SBCv8.TM6.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM181.eqv (neg RWL_mod_v2.nonhalt32100))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1319.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1990.eqv) (neg FARv2.nonhalt18)))) :::
    (forever (neg CPS_LRU_v4.nonhalt67002)) :::
    (forever (neg CPS_LRU_v3.nonhalt47653)) :::
    (forever (neg CPS_LRU_v3.nonhalt49124)) :::
    (forever (pass_no Eqv_v2.TM449.eqv (neg Loop4Mono.TM36.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4745.eqv) (pass_no Eqv_v2.TM310.eqv (neg IndSBCv1.nonhalt87)))) :::
    (forever (neg NG_v1_Part01.nonhalt9860)) :::
    (forever (pass_no Eqv_v2.TM2484.eqv (neg Loop4Mono.TM37.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2757.eqv (neg NG_v1_Part01.nonhalt9860))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1197.eqv) (pass_no EqvJoin03.TM3551.eqv (pass_no EqvJoin01.TM1196.eqv (pass_no EqvJoin02.TM1682.eqv (neg CTLv1.nonhalt10643)))))) :::
    (forever (pass_no EqvJoin02.TM1682.eqv (neg CTLv1.nonhalt10643))) :::
    (forever (neg CTLv1.nonhalt18638)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt3)) :::
    (forever (neg Indv3_Part04.nonhalt1261)) :::
    (forever (neg Indv3_Part04.nonhalt1218)) :::
    (forever (pass_no EqvJoin03.TM4059.eqv (neg Indv3_Part04.nonhalt1218))) :::
    (forever (neg FARv1_Part01.nonhalt25)) :::
    (forever (neg CTLv1.nonhalt5780)) :::
    (forever (pass_no Eqv_v2.TM1847.eqv (neg SBCv2_6x2_solved.nonhalt161))) :::
    (forever (neg SOCv1_6x2_solved.nonhalt65)) :::
    (forever (neg NG_v1_Part01.nonhalt8113)) :::
    (forever (pass_no EqvJoin04.TM4869.eqv (neg BECv4.TM5.nonhalt))) :::
    k7782 :::
    (forever (neg Indv7.tm113)) :::
    (forever (pass_no EqvJoin01.TM468.eqv (neg RWL_mod_v5_Part03.nonhalt76822))) :::
    (forever (pass_no EqvJoin01.TM469.eqv (neg CTLv2_Part03.nonhalt323))) :::
    (forever (neg CTLv1.nonhalt12144)) :::
    (forever (neg CTLv2_Part03.nonhalt351)) :::
    (forever (pass_no EqvJoin03.TM4060.eqv (neg CTLv2_Part03.nonhalt351))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76745)) :::
    (forever (pass_no EqvJoin03.TM4061.eqv (neg CTLv2_Part03.nonhalt351))) :::
    (forever (neg CTLv1.nonhalt24249)) :::
    (forever (neg NG_v1_Part02.nonhalt12725)) :::
    (forever (neg TCv1_Part02.tm353)) :::
    (forever (neg NG_v1_Part01.nonhalt12122)) :::
    (forever (neg CTLv2_Part09.nonhalt524)) :::
    (forever (neg RWL_mod_v3.nonhalt57357)) :::
    (forever (neg Indv6.tm432)) :::
    (forever (neg CPS_LRU_v3.nonhalt59597)) :::
    (forever (pass_no EqvJoin01.TM1004.eqv (neg CTLv2_Part02.nonhalt44))) :::
    (forever (pass_no EqvJoin02.TM2758.eqv (neg SBCv2_6x2_solved.nonhalt109))) :::
    (forever (pass_no Eqv_v2.TM2033.eqv (neg LongLoopv2.TM13.nonhalt))) :::
    (forever (neg NG_v1_Part01.nonhalt10268)) :::
    (forever (neg RWL_mod_v4.nonhalt70347)) :::
    (one (pos SOBCv5.TM33.halt) eq_refl) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm73)) eq_refl) :::
    (one (pass EqvJoin03.TM4062.eqv (pos SOBCv5.TM33.halt)) eq_refl) :::
    (one (pass EqvJoin03.TM4063.eqv (pos SOBCv5.TM33.halt)) eq_refl) :::
    (one (pass EqvJoin02.TM2759.eqv (at_slot (slot RWLAccHaltv3_Part01.tm190))) eq_refl) :::
    (forever (neg SOCv2_6x2_solved.nonhalt111)) :::
    (forever (pass_no EqvJoin03.TM4064.eqv (neg SOCv2_6x2_solved.nonhalt111))) :::
    (forever (neg SOCv2_6x2_solved.nonhalt87)) :::
    (forever (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM274.eqv (pass_no Eqv_v3.TM275.eqv (neg SOC_3_3_v5.TM114.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM273.eqv (pass_no Eqv_v3.TM274.eqv (pass_no Eqv_v3.TM275.eqv (neg SOC_3_3_v5.TM114.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM1093.eqv (neg SBCv2_6x2_solved.nonhalt139))) :::
    (forever (pass_no EqvJoin01.TM182.eqv (neg CTLv2_Part03.nonhalt278))) :::
    (forever (neg RWL_mod_v4.nonhalt67228)) :::
    (forever (neg NG_v1_Part01.nonhalt9618)) :::
    (forever (pass_no EqvJoin01.TM1005.eqv (pass_no EqvJoin02.TM1469.eqv (neg CTLv2_Part02.nonhalt44)))) :::
    (forever (neg SOC_2_5_v1_First.TM82.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2760.eqv) (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85))))) :::
    (forever (neg SOC_2_4_v4.TM231.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM388.eqv (neg SOC_2_4_v5.TM242.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM2382.eqv (pass_no EqvJoin02.TM2668.eqv (neg SOCv2_6x2_solved.nonhalt85)))) :::
    (one (pass Eqv_v3.TM130.eqv (pass Eqv_v3.TM131.eqv (pass Eqv.TM56.eqv (pass Eqv_WordPairs.TM98.eqv (pos PR_SOBC.TM2.halt))))) eq_refl) :::
    (forever (neg LongLoopv2.TM13.nonhalt)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76968)) :::
    (one (pass Eqv_v3.TM442.eqv (root k6274)) eq_refl) :::
    (forever (neg FARv3.nonhalt218)) :::
    (forever (neg RRBAv4.tm177)) :::
    (forever (neg BTCv4.TM1.nonhalt)) :::
    (forever (neg TranslatedBellv2.TM2.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm590)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1554.eqv (neg IndBGAS_Part01.nonhalt107))) :::
    (forever (neg CTLv2_Part05.nonhalt393)) :::
    (forever (pass_no EqvJoin04.TM4536.eqv (neg CPS_LRU_v4.nonhalt64731))) :::
    (forever (neg HLv1_native.nonhalt2)) :::
    (one (at_slot (slot UBRRBAHaltv2.tm7)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12576)) :::
    (forever (neg NG_v1_Part02.nonhalt12515)) :::
    (forever (neg CTLv2_Part03.nonhalt353)) :::
    k7842 :::
    (one (pass Eqv_v3.TM75.eqv (root k7842)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv4_Part01.tm241)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM470.eqv (neg RWL_mod_v4.nonhalt65621))) :::
    (forever (pass_no EqvJoin01.TM471.eqv (neg RWL_mod_v4.nonhalt65626))) :::
    (forever (pass_no EqvJoin01.TM472.eqv (neg RWL_mod_v4.nonhalt65627))) :::
    (forever (neg NG_v1_Part03.nonhalt13439)) :::
    (forever (neg NG_v1_Part01.nonhalt11455)) :::
    (forever (pass_no Eqv_v2.TM2550.eqv (neg TranslatedBellv2.TM2.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm61)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv6.tm132)) eq_refl) :::
    k7853 :::
    (one (at_slot (slot UBRRBAHaltv2.tm96)) eq_refl) :::
    (forever (neg CGASv1.nonhalt25)) :::
    (one (pass EqvJoin04.TM4597.eqv (at_slot (slot UBRRBAHaltv2.tm96))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm438)) eq_refl) :::
    (one (pass EqvJoin03.TM4065.eqv (at_slot (slot RWLAccHaltv3_Part02.tm590))) eq_refl) :::
    (one (pass EqvJoin01.TM183.eqv (at_slot (slot RWLAccHaltv3_Part02.tm590))) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5006.eqv (neg CGASv1.nonhalt25))) :::
    (forever (pass_no Eqv_v2.TM1932.eqv (neg M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA.TM1.nonhalt))) :::
    (forever (neg IndBGAS_Part01.nonhalt109)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76268)) :::
    (forever (neg IndBGAS_Part01.nonhalt107)) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt5)) :::
    (forever (pass_no EqvJoin04.TM4738.eqv (neg IndBECv1.Eat1Digit.nonhalt5))) :::
    (forever (neg IndBGAS_Part01.nonhalt108)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm463)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM4870.eqv (neg CGASv1.nonhalt25))) :::
    (forever (pass_no EqvJoin01.TM473.eqv (neg CTLv1.nonhalt20256))) ::: nilC).
Qed.

Lemma part050
    (k6381 : Known (TM_from_str (List.nth 80 block061 "")))
    (k8007 : Known (TM_from_str (List.nth 136 block050 "")))
    (k8053 : Known (TM_from_str (List.nth 182 block050 "")))
    (k8061 : Known (TM_from_str (List.nth 190 block050 "")))
    (k8105 : Known (TM_from_str (List.nth 234 block050 "")))
    (k8108 : Known (TM_from_str (List.nth 237 block050 "")))
    (k10757 : Known (TM_from_str (List.nth 124 block036 ""))) : Covers (List.map TM_from_str block050).
Proof.
  exact (
    (one (at_slot (slot RWLAccHaltv8_Part01_tm3_tm3.tm3)) eq_refl) :::
    (forever (neg CTLv1.nonhalt39686)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4039.eqv) (neg RWL_mod_v4.nonhalt71561))) :::
    (forever (neg NG_v1_Part01.nonhalt11732)) :::
    (forever (neg BECv10.TM27.nonhalt)) :::
    (forever (neg BECv1_6x2_solved.nonhalt108)) :::
    (forever (neg BECv10.TM29.nonhalt)) :::
    (forever (neg CTLv2_Part01.nonhalt18)) :::
    (forever (pass_no EqvJoin02.TM2761.eqv (neg CTLv2_Part01.nonhalt18))) :::
    (forever (pass_no Eqv_v2.TM2335.eqv (neg SBCv6.TM8.nonhalt))) :::
    (forever (neg FARv1_Part01.nonhalt84)) :::
    (forever (neg Loop3v2.TM37.nonhalt)) :::
    (forever (neg CTLv1.nonhalt24266)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2762.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))))) :::
    (forever (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))) :::
    (forever (pass_no EqvJoin01.TM1007.eqv (pass_no EqvJoin04.TM4945.eqv (neg NG_v1_Part01.nonhalt8632)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1960.eqv) (neg NG_v1_Part01.nonhalt8632))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000)))) :::
    (forever (pass_no EqvJoin02.TM2763.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))))) :::
    (forever (pass_no EqvJoin01.TM567.eqv (pass_no EqvJoin02.TM2132.eqv (neg Indv3_Part01.nonhalt62)))) :::
    (forever (pass_no EqvJoin02.TM2764.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))))) :::
    (forever (pass_no EqvJoin01.TM184.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))))) :::
    (forever (neg CTLv1.nonhalt20184)) :::
    (forever (pass_no EqvJoin02.TM2765.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))))) :::
    (forever (pass_no EqvJoin02.TM2766.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))))) :::
    (forever (pass_no EqvJoin02.TM2767.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))))) :::
    (forever (pass_no EqvJoin01.TM573.eqv (pass_no EqvJoin02.TM2170.eqv (neg Indv3_Part01.nonhalt62)))) :::
    (forever (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000))) :::
    (forever (pass_no EqvJoin01.TM185.eqv (pass_no EqvJoin02.TM2766.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2768.eqv) (pass_no EqvJoin01.TM574.eqv (neg RWL_mod_v5_First.nonhalt76000)))))) :::
    (forever (pass_no EqvJoin01.TM934.eqv (neg NG_v1_Part01.nonhalt11159))) :::
    (forever (pass_no EqvJoin03.TM4066.eqv (neg IndBGAS_Part01.nonhalt41))) :::
    (forever (pass_no EqvJoin03.TM4067.eqv (neg IndBGAS_Part02.nonhalt37))) :::
    (forever (pass_no EqvJoin03.TM4068.eqv (neg IndBGAS_Part02.nonhalt37))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm32)) eq_refl) :::
    (forever (neg SOCv2_6x2_solved.nonhalt59)) :::
    (forever (neg SOC_2_4_v3.TM83.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11123)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5076.eqv) (neg SOC_3_3_v1.tm40))) :::
    (forever (neg SOC_3_3_v5.TM116.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt12)) :::
    (forever (neg NG_v1_Part01.nonhalt11690)) :::
    (forever (pass_no Eqv_v2.TM346.eqv (neg CGASv1.nonhalt37))) :::
    (forever (neg CGASv1.nonhalt17)) :::
    (forever (neg NG_v1_Part01.nonhalt10675)) :::
    (forever (neg NG_v1_Part01.nonhalt11726)) :::
    (forever (neg RWL_mod_v2.nonhalt30552)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4645.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM646.eqv) (pass_no EqvJoin01.TM647.eqv (pass_no EqvJoin02.TM2770.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2762.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))))))))) :::
    (forever (pass_no Eqv_v2.TM316.eqv (neg BGASv2.TM31.nonhalt))) :::
    (forever (neg CTLv1.nonhalt21947)) :::
    (forever (pass_no EqvJoin02.TM1684.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))))) :::
    (forever (pass_no EqvJoin02.TM1685.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))))) :::
    (forever (neg FractalType1v1_6x2_solved.nonhalt69)) :::
    (forever (neg RWL_mod_v4.nonhalt67996)) :::
    (forever (pass_no EqvJoin02.TM2769.eqv (neg RWL_mod_v4.nonhalt67996))) :::
    (forever (pass_no EqvJoin01.TM474.eqv (neg NG_v1_Part02.nonhalt12966))) :::
    (forever (pass_no EqvJoin02.TM2770.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2762.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1015.eqv) (pass_no EqvJoin02.TM1432.eqv (pass_no EqvJoin03.TM3631.eqv (neg IndBGAS_Part01.nonhalt41))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM619.eqv) (pass_no EqvJoin03.TM3631.eqv (neg IndBGAS_Part01.nonhalt41)))) :::
    (forever (neg SBCv2_6x2_solved.nonhalt118)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2471.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4561.eqv) (pass_no Eqv_v2.TM1515.eqv (neg SBCv2_6x2_solved.nonhalt118))))) :::
    (forever (pass_no Eqv_v2.TM2628.eqv (neg IndBGAS_Part02.nonhalt37))) :::
    (forever (pass_no Eqv_v2.TM79.eqv (pass_no EqvJoin03.TM3633.eqv (neg IndBGAS_Part02.nonhalt37)))) :::
    (forever (neg CTLv2_Part09.nonhalt513)) :::
    (one (at_slot (slot RRBAHaltv1_Short.tm31)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1823.eqv (neg SOBCv9.TM2.nonhalt))) :::
    (forever (neg TCv1_Part01.tm338)) :::
    (forever (pass_no EqvJoin02.TM2771.eqv (neg TCv1_Part01.tm338))) :::
    (forever (neg CGASv1.nonhalt19)) :::
    (forever (neg CTLv1.nonhalt19533)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2015)) eq_refl) :::
    (one (pass EqvJoin02.TM2772.eqv (at_slot (slot RWLAccHaltv1.tm2015))) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm62)) eq_refl) :::
    (forever (pass_no EqvJoin04.TM5007.eqv (neg CGASv1.nonhalt19))) :::
    (forever (neg M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA.TM1.nonhalt)) :::
    (one (pass (@iff_sym _ _ Eqv_WordPairs.TM84.eqv) (pass Eqv_WordPairs.TM86.eqv (root k6381))) eq_refl) :::
    (forever (neg IndBGAS_Part01.nonhalt44)) :::
    (forever (neg RRBAv4.tm256)) :::
    (forever (neg SBCv3.TM135.nonhalt)) :::
    (forever (neg IndSBCv1.nonhalt83)) :::
    (forever (pass_no EqvJoin02.TM2773.eqv (neg SBCv3.TM135.nonhalt))) :::
    (forever (neg CTLv1.nonhalt11734)) :::
    (forever (neg TCv1_Part01.tm25)) :::
    (forever (neg CTLv1.nonhalt6383)) :::
    (forever (pass_no EqvJoin02.TM2774.eqv (neg CTLv1.nonhalt6383))) :::
    (forever (neg CTLv1.nonhalt16980)) :::
    (forever (neg CTLv2_Part03.nonhalt194)) :::
    (forever (pass_no EqvJoin02.TM2775.eqv (neg CTLv1.nonhalt11734))) :::
    (forever (neg NG_v1_Part02.nonhalt13046)) :::
    (forever (pass_no EqvJoin03.TM4069.eqv (neg CTLv2_Part03.nonhalt194))) :::
    (forever (neg Loop3v2.TM24.nonhalt)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76621)) :::
    (forever (neg Indv3_Part02.nonhalt573)) :::
    (forever (neg NG_v1_Part01.nonhalt12371)) :::
    (forever (pass_no EqvJoin01.TM475.eqv (neg NG_v1_Part01.nonhalt11743))) :::
    (forever (neg NG_v1_Part01.nonhalt11334)) :::
    (forever (neg CTLv1.nonhalt36607)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4040.eqv) (neg RWL_mod_v4.nonhalt71561))) :::
    (forever (neg NG_v1_Part01.nonhalt11023)) :::
    (forever (neg FARv1_Part01.nonhalt119)) :::
    (forever (neg NG_v1_Part01.nonhalt11466)) :::
    (forever (neg NG_v1_Part03.nonhalt13541)) :::
    (forever (pass_no EqvJoin01.TM476.eqv (neg NG_v1_Part01.nonhalt9534))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4070.eqv) (neg NG_v1_Part01.nonhalt12371))) :::
    (forever (neg RWL_mod_v5_First.nonhalt76554)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4072.eqv) (neg NG_v1_Part01.nonhalt11023))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin03.TM4071.eqv) (neg NG_v1_Part01.nonhalt12371))) :::
    (forever (neg FARv1_Part01.nonhalt86)) :::
    (forever (neg NG_v1_Part02.nonhalt13173)) :::
    (forever (pass_no EqvJoin01.TM186.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4039.eqv) (neg RWL_mod_v4.nonhalt71561)))) :::
    (forever (pass_no Eqv_v3.TM417.eqv (neg FARv1_Part01.nonhalt119))) :::
    (forever (neg NG_v1_Part02.nonhalt12893)) :::
    (forever (pass_no EqvJoin04.TM4739.eqv (neg NG_v1_Part01.nonhalt12396))) :::
    (forever (neg PR80Search.TM1.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1266.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM1041.eqv) (neg CPS_LRU_v4.nonhalt68352)))) :::
    (forever (neg IndBGAS_Part02.nonhalt10)) :::
    (forever (pass_no EqvJoin03.TM4073.eqv (neg IndBGAS_Part02.nonhalt10))) :::
    (one (at_slot (slot RWLAccHaltv6.tm163)) eq_refl) :::
    (forever (neg TCv1_Part01.tm94)) :::
    (one (pass Eqv_v2.TM1422.eqv (pass (@iff_sym _ _ EqvJoin04.TM4428.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM8.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4429.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM566.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4431.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))))) eq_refl) :::
    (one (pass Eqv_v2.TM1196.eqv (pass (@iff_sym _ _ EqvJoin04.TM4432.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4558.eqv) (pass_no EqvJoin01.TM1154.eqv (pass_no EqvJoin01.TM542.eqv (pass_no EqvJoin02.TM2156.eqv (neg Indv3_Part03.nonhalt745)))))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2104.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM2361.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))))) eq_refl) :::
    (one (pos PR_ChaoticBell4.TM5.halt) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1686.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1683.eqv) (pass_no EqvJoin01.TM933.eqv (pass_no EqvJoin02.TM1450.eqv (neg NG_v1_Part01.nonhalt8632)))))) :::
    (one (pass Eqv_v2.TM38.eqv (pass (@iff_sym _ _ EqvJoin04.TM4430.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163)))))) eq_refl) :::
    (one (pass Eqv_v2.TM1276.eqv (pass (@iff_sym _ _ EqvJoin04.TM4433.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin01.TM1119.eqv) (pass_no EqvJoin04.TM4627.eqv (pass_no EqvJoin01.TM1100.eqv (neg TCv1_Part01.tm94))))) :::
    (one (pass Eqv_v2.TM776.eqv (pass (@iff_sym _ _ EqvJoin04.TM4434.eqv) (pass (@iff_sym _ _ EqvJoin04.TM4626.eqv) (pass EqvJoin04.TM4427.eqv (pass Eqv_v2.TM252.eqv (at_slot (slot RWLAccHaltv6.tm163))))))) eq_refl) :::
    (one (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt)) eq_refl) :::
    (one (pass Eqv_v2.TM1604.eqv (pass (@iff_sym _ _ Eqv_v2.TM2629.eqv) (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt)))))) eq_refl) :::
    (one (pass Eqv_v2.TM2388.eqv (pass Eqv.TM61.eqv (pass (@iff_sym _ _ Eqv_v2.TM2629.eqv) (pass Eqv_v3.TM603.eqv (pass Eqv_v2.TM521.eqv (pass Eqv_v3.TM522.eqv (pos PR_ChaoticBell4.TM4.halt))))))) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5149.eqv) (neg NG_v1_Part01.nonhalt8632))) :::
    k8007 :::
    (forever (neg CTLv1.nonhalt1004)) :::
    (forever (neg FractalBEC.nonhalt2)) :::
    (forever (neg NG_v1_Part01.nonhalt10199)) :::
    (forever (pass_no Eqv_v2.TM470.eqv (neg IndBECv1.PeriodicBadDigit.nonhalt6))) :::
    (forever (pass_no Eqv_v2.TM1926.eqv (neg BECv10.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM976.eqv (neg IndBECv1.PeriodicBadDigit.nonhalt8))) :::
    (forever (neg RWL_mod_v2.nonhalt35399)) :::
    (one (at_slot (slot RWLAccHaltv1.tm2733)) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12920)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76532)) :::
    (one (pass EqvJoin02.TM2776.eqv (at_slot (slot RWLAccHaltv1.tm2733))) eq_refl) :::
    (one (pass EqvJoin01.TM187.eqv (at_slot (slot RWLAccHaltv1.tm2733))) eq_refl) :::
    (forever (neg FARv1_Part01.nonhalt54)) :::
    (one (pos SOBCv5.TM63.halt) eq_refl) :::
    (forever (neg NG_v1_Part04.nonhalt13726)) :::
    (forever (neg RRBAv1_Part01.tm95)) :::
    (one (at_slot (slot RRBAHaltv1_Part03_tm62.tm62)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt67629)) :::
    (one (at_slot (slot RWLAccHaltv1.tm1697)) eq_refl) :::
    (forever (neg CTLv1.nonhalt40127)) :::
    (forever (neg Loop3v2.TM34.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt81)) :::
    (forever (neg CTLv1.nonhalt23644)) :::
    (forever (neg IndSBCv1.nonhalt52)) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1688.eqv) (neg IndSBCv1.nonhalt35))) :::
    (forever (pass_no EqvJoin02.TM1687.eqv (neg IndSBCv1.nonhalt52))) :::
    (one (at_slot (slot RWLAccHaltv1.tm2741)) eq_refl) :::
    (forever (neg SOCSS.TM23.nonhalt)) :::
    (forever (neg SOCSS.TM14.nonhalt)) :::
    (forever (neg TCv2_Part06.tm47)) :::
    (forever (neg IndSBCv1.nonhalt35)) :::
    (forever (pass_no EqvJoin04.TM4871.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1688.eqv) (neg IndSBCv1.nonhalt35)))) :::
    (forever (pass_no Eqv_v2.TM2588.eqv (pass_no EqvJoin02.TM1687.eqv (neg IndSBCv1.nonhalt52)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2067.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1688.eqv) (neg IndSBCv1.nonhalt35)))) :::
    (forever (pass_no Eqv_v2.TM69.eqv (neg IndSBCv1.nonhalt52))) :::
    (forever (neg IndSBCv1.nonhalt16)) :::
    (forever (neg IndSBCv1.nonhalt33)) :::
    (forever (pass_no Eqv_v2.TM797.eqv (pass_no EqvJoin02.TM2169.eqv (neg Loop3v2.TM3.nonhalt)))) :::
    (forever (neg IndBECv1.Eat1Digit.nonhalt2)) :::
    (one (at_slot (slot RWLAccHaltv3_Part04.tm719)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv9_Part01_tm20_tm21.tm21)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1239.eqv (neg RWL_mod_v4.nonhalt73064))) :::
    (forever (neg NG_v1_Part01.nonhalt7268)) :::
    (one (pos TetraBell.TM11.halt) eq_refl) :::
    (forever (neg LongLoopv2.TM19.nonhalt)) :::
    k8053 :::
    (forever (neg RWL_mod_v4.nonhalt72338)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76818)) :::
    (forever (pass_no EqvJoin01.TM1398.eqv (pass_no EqvJoin01.TM836.eqv (neg NG_v1_Part02.nonhalt13034)))) :::
    (forever (neg TCv1_Part01.tm163)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm170)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm38)) eq_refl) :::
    (forever (neg TCv1_Part01.tm106)) :::
    k8061 :::
    (forever (neg Indv7.tm145)) :::
    (one (pass Eqv_v2.TM2125.eqv (at_slot (slot RWLAccHaltv7_Part01_tm3.tm3))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM2777.eqv (neg TCv1_Part01.tm106))) :::
    (forever (pass_no EqvJoin03.TM4074.eqv (neg Indv7.tm145))) :::
    (forever (neg TCv1_Part01.tm329)) :::
    (forever (neg TCv1_Part01.tm39)) :::
    (forever (neg LMv1.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv4_Part02.tm252)) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76974)) :::
    (forever (pass_no EqvJoin02.TM2778.eqv (neg RWL_mod_v5_Part03.nonhalt76974))) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt8)) :::
    (forever (pass_no Eqv_v2.TM1719.eqv (neg BECv10.TM1.nonhalt))) :::
    (forever (neg BECv5.TM3.nonhalt)) :::
    (forever (neg IndBECv1.PeriodicBadDigit.nonhalt6)) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76969)) :::
    (forever (pass_no EqvJoin04.TM4966.eqv (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86)))) :::
    (forever (neg Indv3_Part01.nonhalt145)) :::
    (forever (pass_no EqvJoin04.TM4554.eqv (neg CTLv1.nonhalt6383))) :::
    (forever (pass_no EqvJoin03.TM4075.eqv (pass_no EqvJoin04.TM4554.eqv (neg CTLv1.nonhalt6383)))) :::
    (forever (neg Loop3v2.TM28.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13665)) :::
    (forever (pass_no EqvJoin03.TM4076.eqv (neg NG_v1_Part03.nonhalt13665))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM45.eqv) (pass_no EqvJoin03.TM2885.eqv (pass_no Eqv_v2.TM23.eqv (pass_no EqvJoin04.TM4729.eqv (neg SOC_2_3_v1.TM74.nonhalt)))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM4663.eqv) (neg SOCv1_6x2_solved.nonhalt223))) :::
    (forever (pass_no EqvJoin02.TM2779.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4663.eqv) (neg SOCv1_6x2_solved.nonhalt223)))) :::
    (forever (pass_no EqvJoin04.TM4740.eqv (pass_no EqvJoin02.TM1892.eqv (pass_no Eqv_v2.TM2661.eqv (neg SOC_2_4_v6.Skelet33.nonhalt))))) :::
    (forever (pass_no EqvJoin01.TM765.eqv (neg Indv3_Part05.nonhalt1423))) :::
    (forever (pass_no EqvJoin01.TM188.eqv (neg NG_v1_Part03.nonhalt13665))) :::
    (forever (pass_no EqvJoin04.TM4741.eqv (neg SOCv1_6x2_solved.nonhalt162))) :::
    (one (at_slot (slot RWLAccHaltv1.tm1879)) eq_refl) :::
    (one (at_slot (slot UBRRBAHaltv1.tm55)) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76690)) :::
    (forever (neg CTLv1.nonhalt16643)) :::
    (forever (neg NG_v1_Part01.nonhalt12302)) :::
    (one (pos SOBCv5.TM69.halt) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1078.eqv (pass_no EqvJoin04.TM4727.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2653.eqv) (pass_no EqvJoin01.TM1055.eqv (neg Indv3_Part04.nonhalt1112)))))) :::
    (forever (pass_no Eqv_v2.TM352.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM429.eqv) (pass_no EqvJoin03.TM4135.eqv (pass_no Eqv_v2.TM618.eqv (neg Loop4v1.TM32.nonhalt)))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm506)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm371)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11439)) :::
    (forever (neg RWL_mod_v4.nonhalt72603)) :::
    (forever (neg NG_v1_Part02.nonhalt12908)) :::
    (forever (neg RWL_mod_v2.nonhalt33204)) :::
    k8105 :::
    (forever (neg FARv1_Part03_nonhalt139.nonhalt142)) :::
    (forever (neg CTLv1.nonhalt10605)) :::
    k8108 :::
    (one (pos TetraBell.TM3.halt) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13113)) :::
    (forever (neg CTLv1.nonhalt40115)) :::
    (one (pass Eqv_v2.TM2426.eqv (pos SOBCv5.TM69.halt)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM189.eqv (neg NG_v1_Part01.nonhalt12302))) :::
    (one (pos SOTCv1.TM2.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2592.eqv) (pass_no EqvJoin02.TM2719.eqv (neg FARv4.nonhalt87)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1689.eqv) (pass_no Eqv_v2.TM537.eqv (neg FARv4.nonhalt87)))) :::
    (forever (pass_no Eqv_v2.TM537.eqv (neg FARv4.nonhalt87))) :::
    (forever (pass_no EqvJoin02.TM2780.eqv (neg RWL_mod_v4.nonhalt72603))) :::
    (forever (neg HLv2_Part02.nonhalt67)) :::
    (forever (neg CTLv1.nonhalt16652)) :::
    (forever (neg NG_v1_Part01.nonhalt10305)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76355)) :::
    (one (at_slot (slot RWLAccHaltv5.tm358)) eq_refl) :::
    (one (pass Eqv_v2.TM1446.eqv (root k10757)) eq_refl) :::
    (one (pass EqvJoin03.TM4077.eqv (at_slot (slot UBRRBAHaltv1.tm60))) eq_refl) :::
    (forever (neg Indv3_Part05.nonhalt1522)) :::
    (forever (pass_no EqvJoin02.TM2781.eqv (neg RWL_mod_v5_First.nonhalt76355))) :::
    (forever (pass_no EqvJoin02.TM1690.eqv (pass_no EqvJoin02.TM2781.eqv (neg RWL_mod_v5_First.nonhalt76355)))) :::
    (forever (pass_no Eqv_v2.TM1510.eqv (neg Loop4Mono.TM20.nonhalt))) :::
    (forever (neg Sk1Class2_v2.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4872.eqv (neg TCv1_Part01.tm61))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm617)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM4078.eqv (pass_no EqvJoin04.TM4872.eqv (neg TCv1_Part01.tm61)))) :::
    (forever (pass_no EqvJoin02.TM1691.eqv (pass_no EqvJoin03.TM4078.eqv (pass_no EqvJoin04.TM4872.eqv (neg TCv1_Part01.tm61))))) :::
    (forever (pass_no Eqv_v2.TM2068.eqv (neg SOMDC_Class1.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM927.eqv (pass_no Eqv_v3.TM261.eqv (neg SOMDC_Class1.TM1.nonhalt)))) :::
    (forever (neg SOMDC_Class1.TM4.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM92.eqv (pass_no Eqv_v3.TM93.eqv (neg SOMDC_Class1.TM11.nonhalt)))) :::
    (forever (neg SOMDC_Class1.TM11.nonhalt)) :::
    (forever (neg PR_SOMDC_Class1.TM1.nonhalt)) :::
    (forever (neg SOMDC_Class1.TM6.nonhalt)) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v3.TM233.eqv) (pass_no Eqv_v3.TM585.eqv (pass_no Eqv_v2.TM927.eqv (pass_no Eqv_v3.TM261.eqv (neg SOMDC_Class1.TM1.nonhalt)))))) :::
    (forever (pass_no Eqv_v3.TM93.eqv (neg SOMDC_Class1.TM11.nonhalt))) :::
    (forever (neg LongLoopv2.TM9.nonhalt)) :::
    (forever (pass_no Eqv_v3.TM585.eqv (pass_no Eqv_v2.TM927.eqv (pass_no Eqv_v3.TM261.eqv (neg SOMDC_Class1.TM1.nonhalt))))) :::
    (forever (pass_no EqvJoin02.TM2782.eqv (neg CPS_LRU_v4.nonhalt66438))) :::
    (forever (pass_no EqvJoin02.TM2783.eqv (neg CPS_LRU_v4.nonhalt66438))) :::
    (forever (neg NG_v1_Part02.nonhalt12693)) :::
    (forever (pass_no EqvJoin02.TM2784.eqv (neg CPS_LRU_v4.nonhalt66438))) :::
    (forever (pass_no EqvJoin02.TM1692.eqv (pass_no EqvJoin02.TM2784.eqv (neg CPS_LRU_v4.nonhalt66438)))) :::
    (forever (pass_no EqvJoin02.TM2785.eqv (neg NG_v1_Part02.nonhalt12693))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5161.eqv) (pass_no EqvJoin02.TM2085.eqv (pass_no Eqv_v2.TM849.eqv (neg SBCv3.TM103.nonhalt))))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1790.eqv) (pass_no Eqv_v2.TM849.eqv (neg SBCv3.TM103.nonhalt)))) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin04.TM5086.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM2410.eqv) (pass_no EqvJoin02.TM2055.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2093.eqv) (pass_no Eqv_v2.TM1799.eqv (pass_no EqvJoin04.TM5147.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM3090.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM1390.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt))))))))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2272.eqv) (pass_no EqvJoin02.TM1451.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4652.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM956.eqv (pass_no EqvJoin02.TM1452.eqv (pass_no (@iff_sym _ _ EqvJoin04.TM4652.eqv) (pass_no EqvJoin04.TM4651.eqv (neg SBCv3.TM94.nonhalt)))))) :::
    (forever (pass_no Eqv_v2.TM2225.eqv (pass_no Eqv_v3.TM534.eqv (pass_no Eqv_v4.TM15.eqv (neg LongLoopv3_Short.TM8.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM276.eqv (pass_no Eqv_v3.TM532.eqv (pass_no Eqv_v3.TM533.eqv (neg LongLoopv3_Short.TM8.nonhalt))))) :::
    (forever (pass_no Eqv_v2.TM2425.eqv (pass_no Eqv_v4.TM15.eqv (neg LongLoopv3_Short.TM8.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM533.eqv (neg LongLoopv3_Short.TM8.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part05.tm754)) eq_refl) :::
    (forever (neg BECv1_6x2_solved.nonhalt13)) :::
    (forever (pass_no EqvJoin03.TM4079.eqv (pass_no (@iff_sym _ _ EqvJoin03.TM4153.eqv) (pass_no Eqv_v2.TM2183.eqv (neg BECv1_6x2_solved.nonhalt77))))) :::
    (forever (pass_no EqvJoin02.TM2786.eqv (neg BECv1_6x2_solved.nonhalt66))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm291)) eq_refl) :::
    (forever (neg RWL_mod_v3.nonhalt59204)) :::
    (forever (pass_no EqvJoin04.TM4598.eqv (neg RWL_mod_v3.nonhalt59204))) :::
    (forever (neg Indv6.tm378)) :::
    (forever (pass_no Eqv_v3.TM534.eqv (pass_no Eqv_v4.TM15.eqv (neg LongLoopv3_Short.TM8.nonhalt)))) :::
    (forever (pass_no Eqv_v3.TM532.eqv (pass_no Eqv_v3.TM533.eqv (neg LongLoopv3_Short.TM8.nonhalt)))) :::
    (forever (pass_no Eqv_v4.TM15.eqv (neg LongLoopv3_Short.TM8.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM459.eqv (pass_no Eqv_v3.TM533.eqv (neg LongLoopv3_Short.TM8.nonhalt)))) :::
    (forever (neg TCv1_Part01.tm151)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt281)) :::
    (forever (pass_no EqvJoin02.TM2787.eqv (neg SOCv1_6x2_solved.nonhalt281))) :::
    (one (pass EqvJoin04.TM4742.eqv (pos SOBCv5.TM37.halt)) eq_refl) :::
    (one (pass EqvJoin03.TM4080.eqv (at_slot (slot UBRRBAHaltv1.tm60))) eq_refl) :::
    (forever (neg Loop4Mono.TM18.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM2788.eqv (neg Loop4Mono.TM18.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM2789.eqv (neg NG_v1_Part01.nonhalt11070))) :::
    (forever (neg Loop4Mono.TM11.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4743.eqv (neg Loop4Mono.TM11.nonhalt))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm47)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2332.eqv (neg SBCv2_6x2_solved.nonhalt17))) :::
    (forever (pass_no Eqv_v2.TM2353.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2603.eqv) (pass_no (@iff_sym _ _ EqvJoin02.TM1621.eqv) (neg SBCv2_6x2_solved.nonhalt4))))) :::
    (forever (pass_no Eqv_v3.TM104.eqv (neg SOC_Long49b.SOC20.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM74.eqv (neg SBCv2_6x2_solved.nonhalt4))) :::
    (forever (neg Long49.Long49.nonhalt)) :::
    (forever (neg M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM1722.eqv (neg SBCv2.nonhalt0))) :::
    (forever (pass_no EqvJoin03.TM4081.eqv (pass_no EqvJoin04.TM4872.eqv (neg TCv1_Part01.tm61)))) ::: nilC).
Qed.

Lemma part049
    (k8205 : Known (TM_from_str (List.nth 13 block049 "")))
    (k8235 : Known (TM_from_str (List.nth 43 block049 "")))
    (k1513 : Known (TM_from_str (List.nth 108 block100 ""))) : Covers (List.map TM_from_str block049).
Proof.
  exact (
    (forever (pass_no EqvJoin01.TM190.eqv (neg RWL_mod_v5_Part04.nonhalt77122))) :::
    (one (pass EqvJoin01.TM191.eqv (at_slot (slot RWLAccHaltv3_Part02.tm407))) eq_refl) :::
    (forever (pass_no Eqv_v2.TM2101.eqv (neg SBCv5.TM16.nonhalt))) :::
    (forever (pass_no Eqv_v2.TM1225.eqv (neg SBCv1_6x2_solved.nonhalt89))) :::
    (forever (pass_no Eqv_v2.TM874.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1544.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4560.eqv) (pass_no Eqv_v2.TM2616.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32))))))))) :::
    (forever (pass_no Eqv_v2.TM1662.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2573.eqv) (pass_no EqvJoin02.TM1429.eqv (neg SBCv1_6x2_solved.nonhalt89))))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM1944.eqv) (pass_no EqvJoin04.TM4559.eqv (neg SBCv1_6x2_solved.nonhalt89)))) :::
    (forever (pass_no Eqv_v2.TM1770.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1323.eqv) (pass_no EqvJoin03.TM3638.eqv (pass_no Eqv_v2.TM847.eqv (neg SBCv2_6x2_solved.nonhalt32)))))) :::
    (forever (pass_no Eqv_v2.TM1546.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM1970.eqv) (pass_no EqvJoin02.TM1430.eqv (pass_no EqvJoin04.TM4559.eqv (neg SBCv1_6x2_solved.nonhalt89)))))) :::
    (forever (pass_no EqvJoin01.TM192.eqv (neg RWL_mod_v5_Part04.nonhalt77122))) :::
    (forever (neg SBCv8.TM14.nonhalt)) :::
    (one (pass EqvJoin02.TM2791.eqv (at_slot (slot RWLAccHaltv3_Part01.tm64))) eq_refl) :::
    (one (pass EqvJoin02.TM2792.eqv (at_slot (slot RWLAccHaltv1.tm1936))) eq_refl) :::
    k8205 :::
    (one (pass Eqv_v3.TM354.eqv (root k8205)) eq_refl) :::
    (forever (neg Indv3_Part05.nonhalt1392)) :::
    (forever (neg IndSBCv1.nonhalt102)) :::
    (forever (neg NG_v1_Part01.nonhalt8243)) :::
    (one (pass EqvJoin01.TM193.eqv (at_slot (slot RWLAccHaltv3_Part02.tm506))) eq_refl) :::
    (forever (neg LongLoopv2.TM12.nonhalt)) :::
    (forever (pass_no EqvJoin02.TM1693.eqv (neg CPS_LRU_v4.nonhalt65865))) :::
    (forever (pass_no Eqv_v3.TM314.eqv (neg SOBCv11.TM1.nonhalt))) :::
    (forever (pass_no Eqv_v3.TM313.eqv (pass_no Eqv_v3.TM314.eqv (neg SOBCv11.TM1.nonhalt)))) :::
    (one (at_slot (slot UBRRBAHaltv1.tm47)) eq_refl) :::
    (forever (pass_no Eqv_v2.TM1885.eqv (neg SBCv1_6x2_solved.nonhalt151))) :::
    (forever (neg SBCv1_6x2_solved.nonhalt208)) :::
    (forever (pass_no EqvJoin02.TM1694.eqv (neg SBCv1_6x2_solved.nonhalt208))) :::
    (one (at_slot (slot UBRRBAHaltv2.tm39)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part03.tm689)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm71)) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ EqvJoin02.TM1764.eqv) (neg SBCv1_6x2_solved.nonhalt209))) :::
    (forever (neg CTLv1.nonhalt24779)) :::
    (forever (neg RWL_mod_v4.nonhalt75178)) :::
    (forever (pass_no EqvJoin02.TM2793.eqv (neg CTLv1.nonhalt24779))) :::
    (forever (pass_no EqvJoin04.TM4981.eqv (neg SOCv1_6x2_solved.nonhalt86))) :::
    (forever (pass_no EqvJoin04.TM4549.eqv (neg CTLv1.nonhalt6383))) :::
    (forever (pass_no EqvJoin02.TM2794.eqv (pass_no EqvJoin04.TM4549.eqv (neg CTLv1.nonhalt6383)))) :::
    (forever (neg RWL_mod_v2.nonhalt35190)) :::
    (forever (pass_no EqvJoin01.TM194.eqv (pass_no EqvJoin02.TM1690.eqv (pass_no EqvJoin02.TM2781.eqv (neg RWL_mod_v5_First.nonhalt76355))))) :::
    (forever (pass_no EqvJoin01.TM195.eqv (pass_no EqvJoin02.TM2781.eqv (neg RWL_mod_v5_First.nonhalt76355)))) :::
    (forever (pass_no EqvJoin01.TM196.eqv (neg Indv3_Part05.nonhalt1522))) :::
    (forever (neg Loop4v3.TM11.nonhalt)) :::
    (forever (neg BGASv2.TM6.nonhalt)) :::
    k8235 :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm317)) eq_refl) :::
    (forever (neg CTLv1.nonhalt35686)) :::
    (forever (pass_no EqvJoin01.TM477.eqv (neg FARv3.nonhalt183))) :::
    (forever (pass_no EqvJoin01.TM478.eqv (pass_no EqvJoin02.TM2133.eqv (neg FARv3.nonhalt183)))) :::
    (forever (neg NG_v1_Part02.nonhalt13326)) :::
    (one (pass Eqv_v2.TM1745.eqv (at_slot (slot RWLAccHaltv3_Part04.tm709))) eq_refl) :::
    (forever (neg Indv6.tm193)) :::
    (forever (neg CPS_LRU_v4.nonhalt64694)) :::
    (forever (pass_no EqvJoin02.TM2798.eqv (neg CTLv2_Part02.nonhalt44))) :::
    (forever (neg CTLv2_Part02.nonhalt38)) :::
    (one (at_slot (slot UBRRBAHaltv1.tm34)) eq_refl) :::
    (forever (neg PR115_119Dispatch.TM118.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt10550)) :::
    (forever (pass_no Eqv_v3.TM275.eqv (neg SOC_3_3_v5.TM114.nonhalt))) :::
    (forever (pass_no EqvJoin03.TM4082.eqv (neg SOCv2_6x2_solved.nonhalt111))) :::
    (forever (pass_no EqvJoin03.TM4083.eqv (neg SOCv2_6x2_solved.nonhalt111))) :::
    (forever (pass_no EqvJoin03.TM4084.eqv (neg SOCv2_6x2_solved.nonhalt87))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM632.eqv) (pass_no (@iff_sym _ _ EqvJoin03.TM3370.eqv) (pass_no Eqv_v2.TM273.eqv (pass_no EqvJoin04.TM5127.eqv (neg SOC_2_4_v3.TM117.nonhalt)))))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm129)) eq_refl) :::
    (forever (neg Sk1Machines_TM17.TM17.nonhalt)) :::
    (forever (neg Indv3_Part03.nonhalt902)) :::
    (forever (pass_no EqvJoin02.TM1695.eqv (neg Indv3_Part03.nonhalt902))) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1402.eqv) (pass EqvJoin01.TM1219.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086))))) eq_refl) :::
    (one (pass EqvJoin02.TM2799.eqv (pass (@iff_sym _ _ EqvJoin02.TM1402.eqv) (pass EqvJoin01.TM1219.eqv (pass EqvJoin02.TM2240.eqv (at_slot (slot RWLAccHaltv1.tm1086)))))) eq_refl) :::
    (forever (neg RWL_mod_v5_First.nonhalt76656)) :::
    (forever (pass_no EqvJoin01.TM1234.eqv (neg Indv3_Part05.nonhalt1522))) :::
    (one (at_slot (slot RWLAccHaltv6.tm111)) eq_refl) :::
    (forever (neg Loop3v2.TM25.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt9788)) :::
    (forever (pass_no EqvJoin01.TM197.eqv (neg CPS_LRU_v4.nonhalt64694))) :::
    (forever (neg Indv3_Part05.nonhalt1362)) :::
    (one (pass (@iff_sym _ _ EqvJoin02.TM1413.eqv) (pass EqvJoin01.TM1229.eqv (at_slot (slot RWLAccHaltv1.tm1086)))) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1696.eqv (pass_no EqvJoin02.TM2798.eqv (neg CTLv2_Part02.nonhalt44)))) :::
    (forever (pass_no EqvJoin02.TM2800.eqv (pass_no EqvJoin04.TM4550.eqv (neg CTLv1.nonhalt13477)))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM836.eqv) (pass_no EqvJoin02.TM2669.eqv (neg SOCv2_6x2_solved.nonhalt85)))) :::
    (forever (pass_no EqvJoin01.TM1124.eqv (neg NG_v1_Part01.nonhalt9866))) :::
    (forever (pass_no EqvJoin03.TM2801.eqv (neg NG_v1_Part03.nonhalt13528))) :::
    (forever (neg RRBAv1_Part01.tm93)) :::
    (forever (neg CPS_LRU_v4.nonhalt67692)) :::
    (forever (pass_no EqvJoin03.TM2802.eqv (neg CPS_LRU_v4.nonhalt67692))) :::
    (one (pass EqvJoin04.TM4518.eqv (pos SOBCv5.TM55.halt)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1697.eqv (neg CTLv1.nonhalt21133))) :::
    (forever (pass_no EqvJoin02.TM1698.eqv (neg CTLv1.nonhalt22524))) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76876)) :::
    (forever (pass_no EqvJoin04.TM4744.eqv (neg RWL_mod_v5_Part03.nonhalt76876))) :::
    (forever (pass_no EqvJoin02.TM1699.eqv (neg CTLv1.nonhalt21861))) :::
    (forever (pass_no EqvJoin02.TM1899.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1907.eqv) (neg RRBAv9.tm8)))) :::
    (forever (neg BECv9.nonhalt)) :::
    (forever (neg SOMDCv6.TM7.nonhalt)) :::
    (forever (neg SOMDCv6.TM8.nonhalt)) :::
    (forever (neg PR_BEC.TM3.nonhalt)) :::
    (forever (neg Indv3_Part05.nonhalt1408)) :::
    (forever (neg NG_v1_Part02.nonhalt12480)) :::
    (forever (pass_no Eqv_CSv1.Class1.TM39_34.eqv (pass_no (@iff_sym _ _ Eqv.TM77.eqv) (pass_no (@iff_sym _ _ Eqv.TM76.eqv) (pass_no (@iff_sym _ _ Eqv.TM75.eqv) (pass_no (@iff_sym _ _ Eqv.TM74.eqv) (pass_no (@iff_sym _ _ Eqv.TM73.eqv) (pass_no (@iff_sym _ _ Eqv.TM72.eqv) (neg BMO9.TM1.nonhalt))))))))) :::
    (one (pos SOBCv9.TM3.halt) eq_refl) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM684.eqv) (pass_no Eqv_Misc_v2.TM71.eqv (neg SOC_2_5_v2.TM78.nonhalt)))) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm245)) eq_refl) :::
    (forever (neg NG_v1_Part01.nonhalt11295)) :::
    (forever (neg NG_v1_Part01.nonhalt9792)) :::
    (forever (neg PR_BellLike.TM4.nonhalt)) :::
    (forever (neg SBCv2_6x2_solved.nonhalt145)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm4)) eq_refl) :::
    (one (pos SOBCv5.TM15.halt) eq_refl) :::
    (one (pass EqvJoin02.TM1700.eqv (at_slot (slot RWLAccHaltv3_Part01.tm4))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM479.eqv (neg CTLv1.nonhalt23841))) :::
    (forever (pass_no EqvJoin03.TM2803.eqv (pass_no EqvJoin01.TM479.eqv (neg CTLv1.nonhalt23841)))) :::
    (one (pass Eqv_Long45.TM108.eqv (root k1513)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv1.tm2662)) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2804.eqv (neg NG_v1_Part01.nonhalt9792))) :::
    (forever (pass_no Eqv_v2.TM310.eqv (neg IndSBCv1.nonhalt87))) :::
    (forever (neg Queue_v1.TM1.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm153)) eq_refl) :::
    (forever (neg TCv1_Part02.tm363)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77238)) ::: nilC).
Qed.

Lemma part048
    (k8310 : Known (TM_from_str (List.nth 0 block048 "")))
    (k8321 : Known (TM_from_str (List.nth 11 block048 "")))
    (k7503 : Known (TM_from_str (List.nth 115 block052 "")))
    (k8344 : Known (TM_from_str (List.nth 34 block048 "")))
    (k8350 : Known (TM_from_str (List.nth 40 block048 "")))
    (k8380 : Known (TM_from_str (List.nth 70 block048 "")))
    (k8398 : Known (TM_from_str (List.nth 88 block048 "")))
    (k9151 : Known (TM_from_str (List.nth 155 block045 "")))
    (k8541 : Known (TM_from_str (List.nth 15 block047 "")))
    (k7485 : Known (TM_from_str (List.nth 97 block052 "")))
    (k1535 : Known (TM_from_str (List.nth 15 block099 "")))
    (k7512 : Known (TM_from_str (List.nth 124 block052 "")))
    (k7491 : Known (TM_from_str (List.nth 103 block052 "")))
    (k7508 : Known (TM_from_str (List.nth 120 block052 "")))
    (k8459 : Known (TM_from_str (List.nth 149 block048 "")))
    (k8460 : Known (TM_from_str (List.nth 150 block048 "")))
    (k7482 : Known (TM_from_str (List.nth 94 block052 "")))
    (k4266 : Known (TM_from_str (List.nth 93 block080 "")))
    (k1547 : Known (TM_from_str (List.nth 27 block099 "")))
    (k7492 : Known (TM_from_str (List.nth 104 block052 "")))
    (k8512 : Known (TM_from_str (List.nth 202 block048 "")))
    (k8514 : Known (TM_from_str (List.nth 204 block048 ""))) : Covers (List.map TM_from_str block048).
Proof.
  exact (
    k8310 :::
    (forever (neg CTLv2_Part03.nonhalt301)) :::
    (forever (neg CPS_LRU_v4.nonhalt64240)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm584)) eq_refl) :::
    (forever (neg CPS_LRU_v4.nonhalt68440)) :::
    (forever (neg RWL_mod_v4.nonhalt75311)) :::
    (forever (neg TCv1_Part01.tm222)) :::
    (forever (neg CGASv4.TM3.nonhalt)) :::
    (forever (neg NG_v1_Part01.nonhalt11879)) :::
    (forever (neg NG_v1_Part01.nonhalt8802)) :::
    (forever (neg NG_v1_Part01.nonhalt11711)) :::
    k8321 :::
    (one (pass Eqv_v3.TM487.eqv (root k8321)) eq_refl) :::
    (forever (pass_no EqvJoin02.TM1942.eqv (neg Indv4_Part01.nonhalt9))) :::
    (forever (neg CTLv1.nonhalt20126)) :::
    (forever (neg CTLv1.nonhalt22715)) :::
    (forever (neg CTLv1.nonhalt24318)) :::
    (forever (pass_no EqvJoin03.TM2805.eqv (neg CPS_LRU_v4.nonhalt68440))) :::
    (forever (pass_no EqvJoin03.TM2806.eqv (neg CPS_LRU_v4.nonhalt68440))) :::
    (forever (pass_no EqvJoin01.TM198.eqv (neg CPS_LRU_v4.nonhalt68440))) :::
    (forever (neg NG_v1_Part01.nonhalt12365)) :::
    (forever (neg FARv3.nonhalt167)) :::
    (forever (pass_no EqvJoin03.TM2807.eqv (neg FARv3.nonhalt167))) :::
    (forever (neg CTLv1.nonhalt20065)) :::
    (forever (neg Indv3_Part04.nonhalt1039)) :::
    (forever (neg RWL_mod_v5_Part05.nonhalt77291)) :::
    (forever (neg SBCv8.TM16.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4949.eqv (pass_no EqvJoin02.TM1944.eqv (neg Indv1.nonhalt891)))) :::
    (forever (neg IndBGAS_Part01.nonhalt123)) :::
    (one (pass EqvJoin01.TM1270.eqv (pass EqvJoin02.TM2505.eqv (at_slot (slot RWLAccHaltv5.tm349)))) eq_refl) :::
    (one (pass EqvJoin01.TM1271.eqv (pass EqvJoin02.TM2506.eqv (at_slot (slot RWLAccHaltv5.tm349)))) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt75543)) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM1957.eqv) (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503)))) eq_refl) :::
    (one (pass Eqv_v2.TM1399.eqv (pass (@iff_sym _ _ Eqv_v3.TM559.eqv) (pass (@iff_sym _ _ Eqv_v3.TM554.eqv) (pass (@iff_sym _ _ Eqv_v2.TM2554.eqv) (pass Eqv_v3.TM579.eqv (pass Eqv_v4.TM3.eqv (pass Eqv.TM82.eqv (root k7503)))))))) eq_refl) :::
    k8344 :::
    (forever (neg NG_v1_Part01.nonhalt11194)) :::
    (forever (pass_no EqvJoin03.TM2808.eqv (neg RWL_mod_v5_First.nonhalt76465))) :::
    (one (pass Eqv_v3.TM497.eqv (root k8344)) eq_refl) :::
    (one (pass Eqv_v3.TM496.eqv (pass Eqv_v3.TM497.eqv (root k8344))) eq_refl) :::
    (one (pass Eqv_v2.TM118.eqv (root k8344)) eq_refl) :::
    k8350 :::
    (forever (pass_no EqvJoin01.TM766.eqv (neg NG_v1_Part02.nonhalt13045))) :::
    (forever (pass_no EqvJoin01.TM767.eqv (pass_no EqvJoin02.TM2011.eqv (neg NG_v1_Part02.nonhalt13045)))) :::
    (forever (neg CTLv2_Part03.nonhalt173)) :::
    (forever (pass_no EqvJoin03.TM2809.eqv (neg CTLv1.nonhalt24339))) :::
    (one (pass (@iff_sym _ _ Eqv_v2.TM725.eqv) (pass Eqv_v3.TM626.eqv (pos PR84.TM1.halt))) eq_refl) :::
    (forever (neg LongNv1.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin01.TM1189.eqv (neg RWL_mod_v5_Part03.nonhalt76956))) :::
    (forever (pass_no EqvJoin01.TM199.eqv (pass_no EqvJoin01.TM1189.eqv (neg RWL_mod_v5_Part03.nonhalt76956)))) :::
    (forever (pass_no EqvJoin01.TM1183.eqv (neg RWL_mod_v5_Part03.nonhalt76940))) :::
    (forever (neg RWL_mod_v5_First.nonhalt75862)) :::
    (forever (pass_no EqvJoin01.TM200.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1994.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM202.eqv) (neg NG_v1_Part03.nonhalt13589))))) :::
    (forever (pass_no EqvJoin01.TM201.eqv (pass_no EqvJoin02.TM1992.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1994.eqv) (pass_no (@iff_sym _ _ EqvJoin01.TM202.eqv) (neg NG_v1_Part03.nonhalt13589)))))) :::
    (forever (neg NG_v1_Part03.nonhalt13589)) :::
    (forever (neg RWL_mod_v4.nonhalt75679)) :::
    (forever (neg NG_v1_Part01.nonhalt11216)) :::
    (forever (pass_no EqvJoin03.TM2810.eqv (neg NG_v1_Part01.nonhalt11216))) :::
    (forever (pass_no EqvJoin01.TM481.eqv (neg CPS_LRU_v4.nonhalt61733))) :::
    (forever (pass_no EqvJoin04.TM5047.eqv (pass_no EqvJoin01.TM481.eqv (neg CPS_LRU_v4.nonhalt61733)))) :::
    (forever (pass_no EqvJoin03.TM4085.eqv (pass_no EqvJoin04.TM4949.eqv (pass_no EqvJoin02.TM1944.eqv (neg Indv1.nonhalt891))))) :::
    (forever (pass_no Eqv_v2.TM1988.eqv (pass_no EqvJoin03.TM3557.eqv (pass_no Eqv_v2.TM1598.eqv (neg SBCv1_6x2_solved.nonhalt245))))) :::
    (forever (pass_no EqvJoin01.TM482.eqv (neg CTLv1.nonhalt16360))) :::
    (forever (neg CTLv1.nonhalt21795)) :::
    (forever (neg RWL_mod_v5_Part04.nonhalt77276)) :::
    (forever (pass_no EqvJoin01.TM768.eqv (neg NG_v1_Part03.nonhalt13665))) :::
    (forever (pass_no EqvJoin01.TM769.eqv (pass_no EqvJoin03.TM4076.eqv (neg NG_v1_Part03.nonhalt13665)))) :::
    (forever (pass_no EqvJoin01.TM1046.eqv (neg NG_v1_Part02.nonhalt13028))) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm415)) eq_refl) :::
    (forever (neg NG_v1_Part03.nonhalt13442)) :::
    (forever (neg CTLv2_Part03.nonhalt156)) :::
    k8380 :::
    (forever (pass_no EqvJoin03.TM2811.eqv (neg FIB.TM10.nonhalt))) :::
    (forever (neg TCv1_Part01.tm120)) :::
    (forever (neg SOCv1_6x2_solved.nonhalt234)) :::
    (forever (pass_no Eqv_v2.TM1710.eqv (neg IndSBCv1.nonhalt105))) :::
    (forever (neg CTLv1.nonhalt22794)) :::
    (forever (neg NG_v1_Part01.nonhalt11788)) :::
    (forever (neg FARv3.nonhalt163)) :::
    (forever (neg CTLv2_Part10_nonhalt585.nonhalt595)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76543)) :::
    (one (pass EqvJoin01.TM203.eqv (at_slot (slot RWLAccHaltv3_Part01.tm4))) eq_refl) :::
    (forever (neg CTLv2_Part05.nonhalt392)) :::
    (forever (neg FARv2.nonhalt2)) :::
    (forever (pass_no EqvJoin01.TM575.eqv (neg NG_v1_Part01.nonhalt12072))) :::
    (forever (pass_no Eqv_v2.TM1387.eqv (pass_no (@iff_sym _ _ Eqv_v3.TM132.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM266.eqv) (pass_no Eqv_v3.TM570.eqv (neg FIBv6.TM2.nonhalt)))))) :::
    (forever (neg FIBv6.TM2.nonhalt)) :::
    (forever (neg NG_v1_Part03.nonhalt13574)) :::
    (forever (pass_no EqvJoin03.TM2812.eqv (neg NG_v1_Part03.nonhalt13574))) :::
    k8398 :::
    (forever (neg NG_v1_Part02.nonhalt13268)) :::
    (forever (neg NG_v1_Part01.nonhalt12195)) :::
    (one (pass Eqv_v2.TM2541.eqv (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt13131)) :::
    (forever (neg FractalType1v2.nonhalt12)) :::
    (forever (neg RWL_mod_v5_First.nonhalt76495)) :::
    (forever (pass_no EqvJoin02.TM1941.eqv (pass_no EqvJoin02.TM1947.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1599.eqv) (pass_no (@iff_sym _ _ EqvJoin04.TM4647.eqv) (pass_no EqvJoin02.TM2042.eqv (neg SBCv1_6x2_solved.nonhalt130))))))) :::
    (one (pass Eqv_v3.TM378.eqv (pass Eqv.TM91.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503)))))) eq_refl) :::
    (one (pass Eqv_v3.TM376.eqv (pass Eqv.TM92.eqv (pass Eqv_Misc.TM35.eqv (pass Eqv_v2.TM926.eqv (pass Eqv.TM86.eqv (pass (@iff_sym _ _ Eqv_v2.TM1706.eqv) (pass Eqv_v3.TM578.eqv (pass Eqv_v2.TM2251.eqv (pos PR_SOMDC23Halt.TM4.halt))))))))) eq_refl) :::
    (one (pass Eqv_v3.TM555.eqv (pass Eqv.TM91.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503)))))) eq_refl) :::
    (forever (neg RWLAcc_v2_Part01.nonhalt28)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm144)) eq_refl) :::
    (forever (pass_no EqvJoin01.TM1105.eqv (pass_no EqvJoin04.TM4673.eqv (neg NG_v1_Part01.nonhalt9866)))) :::
    (one (pass Eqv_v3.TM382.eqv (pass (@iff_sym _ _ Eqv.TM40.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1326.eqv) (pass Eqv_Misc.TM25.eqv (root k8541))))) eq_refl) :::
    (one (pass Eqv_v3.TM385.eqv (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM362.eqv) (pass (@iff_sym _ _ Eqv_v3.TM361.eqv) (pass Eqv.TM101.eqv (pass Eqv_v2.TM374.eqv (pass Eqv_Misc.TM8.eqv (pass Eqv.TM8.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535)))))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))) eq_refl) :::
    (one (pass Eqv.TM35.eqv (pass Eqv.TM90.eqv (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))) eq_refl) :::
    (forever (neg SBCv1_6x2_solved.nonhalt325)) :::
    (forever (pass_no EqvJoin03.TM4086.eqv (neg RRBAv4.tm1131))) :::
    (forever (pass_no EqvJoin03.TM4087.eqv (neg RRBAv4.tm1131))) :::
    (one (pass Eqv_v3.TM475.eqv (pos PR47Shared.TM2.halt)) eq_refl) :::
    (one (pos PR47Shared.TM2.halt) eq_refl) :::
    (forever (neg SBCv6.TM8.nonhalt)) :::
    (one (pass Eqv_v2.TM326.eqv (pass Eqv_WordPairs.TM98.eqv (pos PR_SOBC.TM2.halt))) eq_refl) :::
    (forever (neg SOC_3_3_v5.TM114.nonhalt)) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm153)) eq_refl) :::
    (forever (neg RWL_mod_v4.nonhalt74774)) :::
    (forever (neg SOC_2_3_v2.TM138.nonhalt)) :::
    (one (pass Eqv_WordPairs.TM98.eqv (pos PR_SOBC.TM2.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM131.eqv (pass Eqv.TM56.eqv (pass Eqv_WordPairs.TM98.eqv (pos PR_SOBC.TM2.halt)))) eq_refl) :::
    (one (pos PR_SOBC.TM2.halt) eq_refl) :::
    (one (pass Eqv_v3.TM636.eqv (pass Eqv_v3.TM637.eqv (pos PR_SOBC.TM2.halt))) eq_refl) :::
    (forever (neg NG_v1_Part02.nonhalt12844)) :::
    (forever (neg FARv2.nonhalt28)) :::
    (forever (pass_no Eqv_v2.TM658.eqv (neg FARv2.nonhalt30))) :::
    (one (pass EqvJoin03.TM2813.eqv (at_slot (slot RWLAccHaltv1.tm1398))) eq_refl) :::
    (forever (pass_no EqvJoin03.TM2814.eqv (neg SOC_4_4_v2.TM2.nonhalt))) :::
    (forever (pass_no EqvJoin02.TM1701.eqv (neg RWLAcc_v2_Part01.nonhalt28))) :::
    (forever (neg NG_v1_Part01.nonhalt10470)) :::
    (one (at_slot (slot RWLAccHaltv3_Part02.tm635)) eq_refl) :::
    (one (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))) eq_refl) :::
    (one (pass Eqv.TM32.eqv (pass Eqv.TM33.eqv (pass Eqv.TM88.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))))) eq_refl) :::
    (one (pass Eqv.TM36.eqv (pass Eqv.TM37.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))))) eq_refl) :::
    (one (pass Eqv.TM33.eqv (pass Eqv.TM88.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))))) eq_refl) :::
    (forever (pass_no EqvJoin01.TM483.eqv (neg RWL_mod_v5_Part03.nonhalt76757))) :::
    (one (pass Eqv_v2.TM497.eqv (pass Eqv_Misc.TM12.eqv (root k7491))) eq_refl) :::
    (one (at_slot (slot SOC1827.TM27.halt)) eq_refl) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm165)) eq_refl) :::
    (one (pass Eqv_Misc_v2.TM67.eqv (pass Eqv_Misc.TM10.eqv (root k7508))) eq_refl) :::
    (one (pass Eqv_Misc.TM32.eqv (pass Eqv_v2.TM2304.eqv (pass Eqv_Misc.TM66.eqv (pos PR_SOMDC23Halt.TM1.halt)))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM386.eqv) (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM363.eqv) (pass (@iff_sym _ _ Eqv_v3.TM362.eqv) (pass (@iff_sym _ _ Eqv_v3.TM361.eqv) (pass Eqv.TM101.eqv (pass Eqv_v2.TM374.eqv (pass Eqv_Misc.TM8.eqv (pass Eqv.TM8.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535))))))))))) eq_refl) :::
    (one (pass EqvJoin04.TM4873.eqv (at_slot (slot RWLAccHaltv3_Part01.tm165))) eq_refl) :::
    (one (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))) eq_refl) :::
    (one (pass Eqv_v3.TM384.eqv (pass Eqv_v3.TM385.eqv (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))))) eq_refl) :::
    (one (pass Eqv.TM101.eqv (pass Eqv_v2.TM374.eqv (pass Eqv_Misc.TM8.eqv (pass Eqv.TM8.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535)))))))) eq_refl) :::
    (one (pass Eqv_v3.TM381.eqv (pass Eqv_v3.TM382.eqv (pass (@iff_sym _ _ Eqv.TM40.eqv) (pass (@iff_sym _ _ Eqv_v2.TM1326.eqv) (pass Eqv_Misc.TM25.eqv (root k8541)))))) eq_refl) :::
    (one (pass Eqv_v3.TM383.eqv (pass Eqv_v3.TM384.eqv (pass Eqv_v3.TM385.eqv (pass Eqv_Misc_v2.TM68.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))))))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM361.eqv) (pass Eqv.TM101.eqv (pass Eqv_v2.TM374.eqv (pass Eqv_Misc.TM8.eqv (pass Eqv.TM8.eqv (pass (@iff_sym _ _ Eqv_v2.TM1080.eqv) (pass Eqv_v3.TM573.eqv (pass Eqv_v2.TM1306.eqv (root k1535))))))))) eq_refl) :::
    k8459 :::
    k8460 :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM62.eqv) (neg NG_v1_Part02.nonhalt13001))) :::
    (one (pass Eqv.TM93.eqv (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485)))) eq_refl) :::
    (one (pass Eqv_Misc.TM13.eqv (root k7482)) eq_refl) :::
    (one (pass Eqv_v3.TM600.eqv (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))) eq_refl) :::
    (one (pass Eqv_v3.TM371.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503))))) eq_refl) :::
    (one (pass Eqv_v3.TM364.eqv (pass Eqv.TM38.eqv (pass Eqv.TM89.eqv (pass Eqv_Misc.TM19.eqv (pass Eqv.TM80.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266)))))))))) eq_refl) :::
    (one (pass Eqv_Misc.TM15.eqv (pass Eqv_v2.TM2558.eqv (root k1547))) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))) eq_refl) :::
    (one (pass Eqv_Misc.TM11.eqv (pass (@iff_sym _ _ Eqv_v2.TM1597.eqv) (pass Eqv_v4.TM22.eqv (pass Eqv_v2.TM1087.eqv (root k7508))))) eq_refl) :::
    (one (pass Eqv.TM38.eqv (pass Eqv.TM89.eqv (pass Eqv_Misc.TM19.eqv (pass Eqv.TM80.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266))))))))) eq_refl) :::
    (one (pass Eqv_Misc.TM12.eqv (root k7491)) eq_refl) :::
    (one (pass Eqv_v3.TM370.eqv (pass Eqv.TM37.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))))) eq_refl) :::
    (one (pass Eqv_Misc.TM14.eqv (root k7492)) eq_refl) :::
    (one (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))) eq_refl) :::
    (one (pass Eqv.TM89.eqv (pass Eqv_Misc.TM19.eqv (pass Eqv.TM80.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266)))))))) eq_refl) :::
    (one (pass Eqv_Misc.TM35.eqv (pass Eqv_v2.TM926.eqv (pass Eqv.TM86.eqv (pass (@iff_sym _ _ Eqv_v2.TM1706.eqv) (pass Eqv_v3.TM578.eqv (pass Eqv_v2.TM2251.eqv (pos PR_SOMDC23Halt.TM4.halt))))))) eq_refl) :::
    (one (pass Eqv.TM37.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))) eq_refl) :::
    (one (pass Eqv_Misc.TM33.eqv (pos PR_SOMDC23Halt.TM1.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM369.eqv (pass Eqv_v3.TM370.eqv (pass Eqv.TM37.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))))) eq_refl) :::
    (one (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503)))) eq_refl) :::
    (one (pass Eqv_v3.TM365.eqv (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))) eq_refl) :::
    (one (pass Eqv_Misc.TM16.eqv (pass Eqv.TM83.eqv (root k7485))) eq_refl) :::
    (one (pass Eqv_v3.TM380.eqv (pass Eqv.TM90.eqv (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))) eq_refl) :::
    (one (pass Eqv_v3.TM377.eqv (pass Eqv_v3.TM378.eqv (pass Eqv.TM91.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503))))))) eq_refl) :::
    (one (pass Eqv_v3.TM379.eqv (pass Eqv.TM34.eqv (pass Eqv_Misc.TM19.eqv (pass Eqv.TM80.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266))))))))) eq_refl) :::
    (one (pass Eqv_Misc.TM18.eqv (pos PR_SOMDC23Halt.TM2.halt)) eq_refl) :::
    (one (pass Eqv_v3.TM372.eqv (pass Eqv_v3.TM373.eqv (pass Eqv.TM35.eqv (pass Eqv.TM90.eqv (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541)))))))))))) eq_refl) :::
    (one (pass Eqv_Misc.TM10.eqv (root k7508)) eq_refl) :::
    (one (pass Eqv_Misc.TM19.eqv (pass Eqv.TM80.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266))))))) eq_refl) :::
    (one (pass Eqv_v2.TM2599.eqv (root (one (at_slot (slot SOC1827.TM27.halt)) eq_refl))) eq_refl) :::
    (one (pass Eqv_v3.TM375.eqv (pass Eqv.TM88.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512)))))) eq_refl) :::
    (one (pass Eqv_Misc.TM17.eqv (pass Eqv_v2.TM1053.eqv (pass Eqv_v4.TM24.eqv (pass Eqv_v2.TM73.eqv (root k7492))))) eq_refl) :::
    (one (pass Eqv.TM90.eqv (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))) eq_refl) :::
    (one (pass Eqv.TM34.eqv (pass Eqv_Misc.TM19.eqv (pass Eqv.TM80.eqv (pass (@iff_sym _ _ Eqv_v3.TM574.eqv) (pass Eqv_v2.TM2013.eqv (pass Eqv.TM84.eqv (pass Eqv_Misc.TM62.eqv (root k4266)))))))) eq_refl) :::
    (one (pass Eqv.TM92.eqv (pass Eqv_Misc.TM35.eqv (pass Eqv_v2.TM926.eqv (pass Eqv.TM86.eqv (pass (@iff_sym _ _ Eqv_v2.TM1706.eqv) (pass Eqv_v3.TM578.eqv (pass Eqv_v2.TM2251.eqv (pos PR_SOMDC23Halt.TM4.halt)))))))) eq_refl) :::
    (one (pass Eqv_v3.TM374.eqv (pass Eqv_v3.TM375.eqv (pass Eqv.TM88.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))))) eq_refl) :::
    (one (pass Eqv_Misc.TM34.eqv (pass Eqv_v2.TM1921.eqv (pass Eqv_v4.TM23.eqv (pass Eqv_v2.TM408.eqv (pos PR_SOMDC23Halt.TM1.halt))))) eq_refl) :::
    (one (pass Eqv.TM88.eqv (pass Eqv_Misc.TM24.eqv (pass Eqv.TM6.eqv (pass Eqv.TM79.eqv (root k7512))))) eq_refl) :::
    (one (pass Eqv.TM91.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503))))) eq_refl) :::
    (one (pass Eqv_v3.TM373.eqv (pass Eqv.TM35.eqv (pass Eqv.TM90.eqv (pass (@iff_sym _ _ Eqv.TM39.eqv) (pass (@iff_sym _ _ Eqv_v3.TM368.eqv) (pass (@iff_sym _ _ Eqv_v3.TM367.eqv) (pass (@iff_sym _ _ Eqv_v3.TM366.eqv) (pass (@iff_sym _ _ Eqv_v2.TM604.eqv) (pass Eqv_Misc_v2.TM69.eqv (pass Eqv_Misc.TM25.eqv (root k8541))))))))))) eq_refl) :::
    (one (pass Eqv_v3.TM601.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503))))) eq_refl) :::
    (one (pass Eqv_v2.TM1696.eqv (pass Eqv.TM94.eqv (pass (@iff_sym _ _ Eqv_v2.TM2630.eqv) (pass Eqv_v3.TM601.eqv (pass Eqv_Misc.TM21.eqv (pass Eqv_v3.TM576.eqv (pass Eqv.TM82.eqv (root k7503)))))))) eq_refl) :::
    (forever (neg LongLoopv3_Short.TM8.nonhalt)) :::
    (forever (pass_no Eqv_v2.TM2631.eqv (neg LongLoopv3_Short.TM8.nonhalt))) :::
    (forever (neg SOBCv11.TM1.nonhalt)) :::
    (forever (neg FARv1_Part01.nonhalt87)) :::
    (forever (pass_no EqvJoin03.TM2815.eqv (pass_no EqvJoin04.TM4549.eqv (neg CTLv1.nonhalt6383)))) :::
    (forever (pass_no EqvJoin03.TM2816.eqv (pass_no EqvJoin04.TM4549.eqv (neg CTLv1.nonhalt6383)))) :::
    (forever (pass_no Eqv_v2.TM1688.eqv (neg SBCv2_6x2_solved.nonhalt123))) :::
    (one (at_slot (slot RWLAccHaltv2_First.tm91)) eq_refl) :::
    (forever (neg FractalType1v2.nonhalt2)) :::
    k8512 :::
    (forever (pass_no Eqv_v2.TM2241.eqv (neg BMO7.nonhalt))) :::
    k8514 :::
    (forever (pass_no Eqv_v3.TM541.eqv (neg CounterClass2v4.nonhalt))) :::
    (forever (pass_no (@iff_sym _ _ Eqv_v2.TM2346.eqv) (pass_no (@iff_sym _ _ Eqv_v3.TM631.eqv) (pass_no (@iff_sym _ _ Eqv_v2.TM2319.eqv) (pass_no EqvJoin04.TM5012.eqv (neg CounterClass2v4.nonhalt)))))) :::
    (forever (neg NG_v1_Part01.nonhalt9547)) :::
    (one (at_slot (slot RWLAccHaltv8_Part02_tm24.tm24)) eq_refl) :::
    (one (pass Eqv_CarryWaveShort.CarryWave.eqv12 (root k9151)) eq_refl) :::
    (forever (neg BC.TM2.nonhalt)) :::
    (forever (pass_no EqvJoin04.TM4953.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM2582.eqv) (pass_no EqvJoin02.TM2588.eqv (pass_no Eqv_v2.TM2684.eqv (pass_no (@iff_sym _ _ Eqv_v2.TM2693.eqv) (pass_no EqvJoin02.TM1843.eqv (pass_no (@iff_sym _ _ EqvJoin02.TM1900.eqv) (pass_no EqvJoin04.TM4753.eqv (neg SOCv1_6x2_solved.nonhalt162)))))))))) :::
    (one (pass EqvJoin03.TM2817.eqv (at_slot (slot RWLAccHaltv1.tm1398))) eq_refl) :::
    (forever (neg RWL_mod_v5_Part03.nonhalt76752)) :::
    (one (at_slot (slot RWLAccHaltv3_Part01.tm6)) eq_refl) :::
    (forever (neg FractalType5v1.nonhalt1)) ::: nilC).
Qed.
