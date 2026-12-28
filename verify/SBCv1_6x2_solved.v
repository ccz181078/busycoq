
From BusyCoq Require Import Individual62.
From BusyCoq Require Import SBCv1.
Require Import ZArith.
Require Import String.

Definition tm0 := Eval compute in (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RF_0LA0RE").

Theorem nonhalt0: ~halts tm0 c0.
Proof.
  solve_SBCv1 tm0(Build_SBC_cert_v1 E D[0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;0;1;1] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.




Definition tm2 := Eval compute in (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0LF_0RA0LA").

Theorem nonhalt2: ~halts tm2 c0.
Proof.
  solve_SBCv1 tm2(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm3 := Eval compute in (TM_from_str "1RB0LC_0RC0RB_0RD1LE_1LB1RA_0LF---_0LA1RD").

Theorem nonhalt3: ~halts tm3 c0.
Proof.
  solve_SBCv1 tm3(Build_SBC_cert_v1 F D[0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0;0] [0;1;1;0] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.








Definition tm7 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0LB").

Theorem nonhalt7: ~halts tm7 c0.
Proof.
  solve_SBCv1 tm7(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.


Definition tm8 := Eval compute in (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF0LC_1RA0RD").

Theorem nonhalt8: ~halts tm8 c0.
Proof.
  solve_SBCv1 tm8(Build_SBC_cert_v1 B A[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;0;1] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm9 := Eval compute in (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC0LE_1RD1LE").

Theorem nonhalt9: ~halts tm9 c0.
Proof.
  solve_SBCv1 tm9(Build_SBC_cert_v1 E A[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [1] [0] [1;0;0] [1;0;1] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm12 := Eval compute in (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RC0RD").

Theorem nonhalt12: ~halts tm12 c0.
Proof.
  solve_SBCv1 tm12(Build_SBC_cert_v1 A C[0;1;1;0] [1;1;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm14 := Eval compute in (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA---_0RF1RA_0RC0LF").

Theorem nonhalt14: ~halts tm14 c0.
Proof.
  solve_SBCv1 tm14(Build_SBC_cert_v1 E A[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [1] [1] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm15 := Eval compute in (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA0LE_0RA0RF_0RE---").

Theorem nonhalt15: ~halts tm15 c0.
Proof.
  solve_SBCv1 tm15(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm16 := Eval compute in (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RD0RF_0LC---").

Theorem nonhalt16: ~halts tm16 c0.
Proof.
  solve_SBCv1 tm16(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm18 := Eval compute in (TM_from_str "1LB0RD_0LC0LD_0RD---_1RE1LF_1RA0RE_0RF0LA").

Theorem nonhalt18: ~halts tm18 c0.
Proof.
  solve_SBCv1 tm18(Build_SBC_cert_v1 B A[1;0;1;0] [1;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm19 := Eval compute in (TM_from_str "1LB1RE_0LC1RD_1RA0LD_0RA0LB_0RF---_1RC0RD").

Theorem nonhalt19: ~halts tm19 c0.
Proof.
  solve_SBCv1 tm19(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0;0;0] [1;1;0;1;0] [0;0;0] [1;0;0] [1;0] [1;0] 3 1).
Qed.








Definition tm23 := Eval compute in (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RB1RF_0LB---").

Theorem nonhalt23: ~halts tm23 c0.
Proof.
  solve_SBCv1 tm23(Build_SBC_cert_v1 B D[1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [1;1;0;0] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.


Definition tm24 := Eval compute in (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RD_0LA0RB").

Theorem nonhalt24: ~halts tm24 c0.
Proof.
  solve_SBCv1 tm24(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm25 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF").

Theorem nonhalt25: ~halts tm25 c0.
Proof.
  solve_SBCv1 tm25(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.


Definition tm26 := Eval compute in (TM_from_str "1RB1RC_0LA0RC_0RD1RE_1LE1RF_0LF---_0RB0LC").

Theorem nonhalt26: ~halts tm26 c0.
Proof.
  solve_SBCv1 tm26(Build_SBC_cert_v1 F D[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm28 := Eval compute in (TM_from_str "1RB1LE_0RC1RF_0LD0LC_1LA---_0LF1LA_0RA0RB").

Theorem nonhalt28: ~halts tm28 c0.
Proof.
  solve_SBCv1 tm28(Build_SBC_cert_v1 A B[0;1] [1;1] [1;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;0;1] [0;0] [1;0] [1] [1] 3 0).
Qed.


Definition tm29 := Eval compute in (TM_from_str "1RB0LE_0RC1LD_1LD1RA_0LA0RF_0RC1RD_---0RE").

Theorem nonhalt29: ~halts tm29 c0.
Proof.
  solve_SBCv1 tm29(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm30 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1RB_0LC0RD").

Theorem nonhalt30: ~halts tm30 c0.
Proof.
  solve_SBCv1 tm30(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm33 := Eval compute in (TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE1RD").

Theorem nonhalt33: ~halts tm33 c0.
Proof.
  solve_SBCv1 tm33(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm34 := Eval compute in (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA---_0RF1RD_0LA0RB").

Theorem nonhalt34: ~halts tm34 c0.
Proof.
  solve_SBCv1 tm34(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm36 := Eval compute in (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA0RE_0LA0RF_0RA---").

Theorem nonhalt36: ~halts tm36 c0.
Proof.
  solve_SBCv1 tm36(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm39 := Eval compute in (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RE0LF_1LC---").

Theorem nonhalt39: ~halts tm39 c0.
Proof.
  solve_SBCv1 tm39(Build_SBC_cert_v1 C B[1;0;1;0] [1;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 7 3).
Qed.




Definition tm41 := Eval compute in (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RA").

Theorem nonhalt41: ~halts tm41 c0.
Proof.
  solve_SBCv1 tm41(Build_SBC_cert_v1 B D[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm42 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF1RF_0LC0RD").

Theorem nonhalt42: ~halts tm42 c0.
Proof.
  solve_SBCv1 tm42(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm43 := Eval compute in (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LA_0RF---_1RC0RD").

Theorem nonhalt43: ~halts tm43 c0.
Proof.
  solve_SBCv1 tm43(Build_SBC_cert_v1 C D[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.


Definition tm44 := Eval compute in (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD0RF_0LD---").

Theorem nonhalt44: ~halts tm44 c0.
Proof.
  solve_SBCv1 tm44(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm46 := Eval compute in (TM_from_str "1LB0LE_1RC---_0RC0LD_1LA0RE_1RF1LC_1RD0RF").

Theorem nonhalt46: ~halts tm46 c0.
Proof.
  solve_SBCv1 tm46(Build_SBC_cert_v1 A D[1;0;1;0] [1;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






















Definition tm57 := Eval compute in (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB1RA").

Theorem nonhalt57: ~halts tm57 c0.
Proof.
  solve_SBCv1 tm57(Build_SBC_cert_v1 C E[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm58 := Eval compute in (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RE_1RE0LA").

Theorem nonhalt58: ~halts tm58 c0.
Proof.
  solve_SBCv1 tm58(Build_SBC_cert_v1 E D[0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;0;1;1] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.


Definition tm59 := Eval compute in (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RB_1LB1RF_0RB1RA").

Theorem nonhalt59: ~halts tm59 c0.
Proof.
  solve_SBCv1 tm59(Build_SBC_cert_v1 C E[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.




Definition tm61 := Eval compute in (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LF_0RD0LA_---0RE").

Theorem nonhalt61: ~halts tm61 c0.
Proof.
  solve_SBCv1 tm61(Build_SBC_cert_v1 B A[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm62 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF1RB_0LC0RD").

Theorem nonhalt62: ~halts tm62 c0.
Proof.
  solve_SBCv1 tm62(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.




Definition tm64 := Eval compute in (TM_from_str "1RB---_1RC1RD_1LD0RF_1RB0LE_1LA1LC_0RA0LC").

Theorem nonhalt64: ~halts tm64 c0.
Proof.
  solve_SBCv1 tm64(Build_SBC_cert_v1 D C[1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [1;1;0;0] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.








Definition tm68 := Eval compute in (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1RE_---0RF_1RA0RB").

Theorem nonhalt68: ~halts tm68 c0.
Proof.
  solve_SBCv1 tm68(Build_SBC_cert_v1 A B[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 0).
Qed.




Definition tm70 := Eval compute in (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RC---").

Theorem nonhalt70: ~halts tm70 c0.
Proof.
  solve_SBCv1 tm70(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm71 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_1LD0RA").

Theorem nonhalt71: ~halts tm71 c0.
Proof.
  solve_SBCv1 tm71(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 0).
Qed.






Definition tm74 := Eval compute in (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD1RD").

Theorem nonhalt74: ~halts tm74 c0.
Proof.
  solve_SBCv1 tm74(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.








Definition tm78 := Eval compute in (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC0RB_0LD0RA").

Theorem nonhalt78: ~halts tm78 c0.
Proof.
  solve_SBCv1 tm78(Build_SBC_cert_v1 D C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 7 3).
Qed.




Definition tm80 := Eval compute in (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0RB_0RD1RD_0RE---").

Theorem nonhalt80: ~halts tm80 c0.
Proof.
  solve_SBCv1 tm80(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.








Definition tm84 := Eval compute in (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0LB_0RA1RB_0RE---").

Theorem nonhalt84: ~halts tm84 c0.
Proof.
  solve_SBCv1 tm84(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm87 := Eval compute in (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LA1LE_0RF---_1RA0RB").

Theorem nonhalt87: ~halts tm87 c0.
Proof.
  solve_SBCv1 tm87(Build_SBC_cert_v1 A B[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 0).
Qed.


Definition tm88 := Eval compute in (TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD0LC").

Theorem nonhalt88: ~halts tm88 c0.
Proof.
  solve_SBCv1 tm88(Build_SBC_cert_v1 D C[0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;1;1;0] [0] [1] [1;0;0] [1;0;0] 7 4).
Qed.


Definition tm89 := Eval compute in (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE0LC_1RB0RF_0RB---").

Theorem nonhalt89: ~halts tm89 c0.
Proof.
  solve_SBCv1 tm89(Build_SBC_cert_v1 A B[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm90 := Eval compute in (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LC").

Theorem nonhalt90: ~halts tm90 c0.
Proof.
  solve_SBCv1 tm90(Build_SBC_cert_v1 A C[0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;1;0;1] [0;0;0] [0;1;0] [0;1] [0;1] 3 0).
Qed.




Definition tm92 := Eval compute in (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1LC_0RC1RA").

Theorem nonhalt92: ~halts tm92 c0.
Proof.
  solve_SBCv1 tm92(Build_SBC_cert_v1 C B[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.








Definition tm96 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RF_0RF1RB_0LC0RD").

Theorem nonhalt96: ~halts tm96 c0.
Proof.
  solve_SBCv1 tm96(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.










Definition tm101 := Eval compute in (TM_from_str "1LB---_1RC1LF_0RE1RD_0RB0RC_0LA0LE_0LD1LB").

Theorem nonhalt101: ~halts tm101 c0.
Proof.
  solve_SBCv1 tm101(Build_SBC_cert_v1 B C[0;1] [1;1] [1;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;0;1] [0;0] [1;0] [1] [1] 3 1).
Qed.


Definition tm102 := Eval compute in (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LE---_0RF1LF_0LA0RB").

Theorem nonhalt102: ~halts tm102 c0.
Proof.
  solve_SBCv1 tm102(Build_SBC_cert_v1 E C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm103 := Eval compute in (TM_from_str "1RB0LC_0LA1RA_1RD1LB_0RE---_0RF0RD_1LB1RC").

Theorem nonhalt103: ~halts tm103 c0.
Proof.
  solve_SBCv1 tm103(Build_SBC_cert_v1 B F[0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;0;1;1] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.




Definition tm105 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LB").

Theorem nonhalt105: ~halts tm105 c0.
Proof.
  solve_SBCv1 tm105(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 4).
Qed.












Definition tm111 := Eval compute in (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LE_---0RF_0LB0RD").

Theorem nonhalt111: ~halts tm111 c0.
Proof.
  solve_SBCv1 tm111(Build_SBC_cert_v1 B A[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.




Definition tm113 := Eval compute in (TM_from_str "1LB1RC_0LC0RD_1RD1RE_0RA0LE_1LB0RF_0RD---").

Theorem nonhalt113: ~halts tm113 c0.
Proof.
  solve_SBCv1 tm113(Build_SBC_cert_v1 B A[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.








Definition tm117 := Eval compute in (TM_from_str "1LB1RA_0LC1RE_1RD0LD_0RA0LB_---0RF_1RC0RD").

Theorem nonhalt117: ~halts tm117 c0.
Proof.
  solve_SBCv1 tm117(Build_SBC_cert_v1 C D[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.


Definition tm118 := Eval compute in (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RD1RF_0LA---").

Theorem nonhalt118: ~halts tm118 c0.
Proof.
  solve_SBCv1 tm118(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm120 := Eval compute in (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA0LF_0RF---_1RA0RB").

Theorem nonhalt120: ~halts tm120 c0.
Proof.
  solve_SBCv1 tm120(Build_SBC_cert_v1 A B[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 0).
Qed.










Definition tm125 := Eval compute in (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RA---").

Theorem nonhalt125: ~halts tm125 c0.
Proof.
  solve_SBCv1 tm125(Build_SBC_cert_v1 B A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.










Definition tm130 := Eval compute in (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0LB---").

Theorem nonhalt130: ~halts tm130 c0.
Proof.
  solve_SBCv1 tm130(Build_SBC_cert_v1 E A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm131 := Eval compute in (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE").

Theorem nonhalt131: ~halts tm131 c0.
Proof.
  solve_SBCv1 tm131(Build_SBC_cert_v1 B A[0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;0;1;1] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.
















Definition tm139 := Eval compute in (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE0LB_0RB0RA_0RD1LF").

Theorem nonhalt139: ~halts tm139 c0.
Proof.
  solve_SBCv1 tm139(Build_SBC_cert_v1 C B[1;0;1;0] [0;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;0] [0] [1] [1;0] [1;0] 7 3).
Qed.






Definition tm142 := Eval compute in (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RC1LD_---0RA").

Theorem nonhalt142: ~halts tm142 c0.
Proof.
  solve_SBCv1 tm142(Build_SBC_cert_v1 A C[1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm143 := Eval compute in (TM_from_str "1RB1RC_0RC0LF_1LD1RA_0LA0RE_0RB0LC_---0RE").

Theorem nonhalt143: ~halts tm143 c0.
Proof.
  solve_SBCv1 tm143(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm144 := Eval compute in (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RB_0LD---").

Theorem nonhalt144: ~halts tm144 c0.
Proof.
  solve_SBCv1 tm144(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.














Definition tm151 := Eval compute in (TM_from_str "1RB0LD_1RC1RA_1LA0RE_1LA1LC_0RA1RF_0LA---").

Theorem nonhalt151: ~halts tm151 c0.
Proof.
  solve_SBCv1 tm151(Build_SBC_cert_v1 A C[1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [1;1;0;0] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.




Definition tm153 := Eval compute in (TM_from_str "1RB---_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RF0LB").

Theorem nonhalt153: ~halts tm153 c0.
Proof.
  solve_SBCv1 tm153(Build_SBC_cert_v1 C B[1;0;1;0] [1;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 7 3).
Qed.


Definition tm154 := Eval compute in (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---1RD").

Theorem nonhalt154: ~halts tm154 c0.
Proof.
  solve_SBCv1 tm154(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm155 := Eval compute in (TM_from_str "1LB1RF_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LC").

Theorem nonhalt155: ~halts tm155 c0.
Proof.
  solve_SBCv1 tm155(Build_SBC_cert_v1 E A[0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0;0] [0;1;1;0] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.






Definition tm158 := Eval compute in (TM_from_str "1LB0LA_0LC1RE_1RC1LD_---1LE_0RA0RF_0RA1RF").

Theorem nonhalt158: ~halts tm158 c0.
Proof.
  solve_SBCv1 tm158(Build_SBC_cert_v1 D A[1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0;1] [1;0] [1;0;0] [1;0;1] [0] [1] [1;0] [1;0] 3 0).
Qed.






Definition tm161 := Eval compute in (TM_from_str "1RB0RE_0RC0LD_1LD1RA_0LA0RF_0LC---_0RB0LC").

Theorem nonhalt161: ~halts tm161 c0.
Proof.
  solve_SBCv1 tm161(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.










Definition tm166 := Eval compute in (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RC_1LE0LD").

Theorem nonhalt166: ~halts tm166 c0.
Proof.
  solve_SBCv1 tm166(Build_SBC_cert_v1 E D[0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;1;1;0] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.






Definition tm169 := Eval compute in (TM_from_str "1RB0RB_0RC1LD_1LD1RE_0LE---_0RF0LB_0LA1RF").

Theorem nonhalt169: ~halts tm169 c0.
Proof.
  solve_SBCv1 tm169(Build_SBC_cert_v1 E C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm170 := Eval compute in (TM_from_str "1RB1LD_0RC1LE_1LD1RA_0LA1RE_---0RF_0LD0RB").

Theorem nonhalt170: ~halts tm170 c0.
Proof.
  solve_SBCv1 tm170(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.






Definition tm173 := Eval compute in (TM_from_str "1LB1RC_0LC0RF_1RD0RE_0RA0LB_0LA---_0RD0LA").

Theorem nonhalt173: ~halts tm173 c0.
Proof.
  solve_SBCv1 tm173(Build_SBC_cert_v1 B A[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.












Definition tm179 := Eval compute in (TM_from_str "1RB0RE_0RC0LC_1LD1RF_0LA0RB_0LC---_0RD0RE").

Theorem nonhalt179: ~halts tm179 c0.
Proof.
  solve_SBCv1 tm179(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm180 := Eval compute in (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RF_0RA0LF_0RA0RB").

Theorem nonhalt180: ~halts tm180 c0.
Proof.
  solve_SBCv1 tm180(Build_SBC_cert_v1 C A[0;1;1;0] [1;1;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.




Definition tm182 := Eval compute in (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RC---").

Theorem nonhalt182: ~halts tm182 c0.
Proof.
  solve_SBCv1 tm182(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm183 := Eval compute in (TM_from_str "1RB1LD_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB").

Theorem nonhalt183: ~halts tm183 c0.
Proof.
  solve_SBCv1 tm183(Build_SBC_cert_v1 D C[1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.












Definition tm189 := Eval compute in (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1LB_1RD1RB_---0RD").

Theorem nonhalt189: ~halts tm189 c0.
Proof.
  solve_SBCv1 tm189(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm192 := Eval compute in (TM_from_str "1RB0RC_1RC1LE_0RD0LC_1LE1RF_0LB0LA_0RA---").

Theorem nonhalt192: ~halts tm192 c0.
Proof.
  solve_SBCv1 tm192(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 4).
Qed.


Definition tm193 := Eval compute in (TM_from_str "1LB0RD_0LC0RA_0RD1LC_1RE0LA_0RA1RF_1RA---").

Theorem nonhalt193: ~halts tm193 c0.
Proof.
  solve_SBCv1 tm193(Build_SBC_cert_v1 B A[1;1;1;0] [0;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.














Definition tm200 := Eval compute in (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LF0RF_0RB0LA").

Theorem nonhalt200: ~halts tm200 c0.
Proof.
  solve_SBCv1 tm200(Build_SBC_cert_v1 A E[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [1] [0] [1;0;0] [1;0;1] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm202 := Eval compute in (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_0RB0LA_1RC---").

Theorem nonhalt202: ~halts tm202 c0.
Proof.
  solve_SBCv1 tm202(Build_SBC_cert_v1 B A[1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [1;1;0;0] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.




Definition tm204 := Eval compute in (TM_from_str "1RB1RE_0RC0LE_1LD1RA_0LA0RB_1LD0RF_0RB---").

Theorem nonhalt204: ~halts tm204 c0.
Proof.
  solve_SBCv1 tm204(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm205 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_1LA0RF_1RC0RD").

Theorem nonhalt205: ~halts tm205 c0.
Proof.
  solve_SBCv1 tm205(Build_SBC_cert_v1 C D[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.






Definition tm208 := Eval compute in (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RF0LD_1RA---").

Theorem nonhalt208: ~halts tm208 c0.
Proof.
  solve_SBCv1 tm208(Build_SBC_cert_v1 C B[1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [1;1;0;0] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.


Definition tm209 := Eval compute in (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD1LA").

Theorem nonhalt209: ~halts tm209 c0.
Proof.
  solve_SBCv1 tm209(Build_SBC_cert_v1 C A[0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;1;0;1] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.












Definition tm215 := Eval compute in (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RA0RD").

Theorem nonhalt215: ~halts tm215 c0.
Proof.
  solve_SBCv1 tm215(Build_SBC_cert_v1 A B[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0;0;0] [1;1;0;1;0] [0;0;0] [1;0;0] [1;0] [1;0] 3 0).
Qed.










Definition tm220 := Eval compute in (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD0RF_0LC---").

Theorem nonhalt220: ~halts tm220 c0.
Proof.
  solve_SBCv1 tm220(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm221 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0RB").

Theorem nonhalt221: ~halts tm221 c0.
Proof.
  solve_SBCv1 tm221(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 5).
Qed.






Definition tm224 := Eval compute in (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_0RF0LA_1RC---").

Theorem nonhalt224: ~halts tm224 c0.
Proof.
  solve_SBCv1 tm224(Build_SBC_cert_v1 B A[1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [1;1;0;0] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.


Definition tm225 := Eval compute in (TM_from_str "1RB0LB_0RC0LE_1LD1RA_0LA---_0RC0RF_0RE---").

Theorem nonhalt225: ~halts tm225 c0.
Proof.
  solve_SBCv1 tm225(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.






Definition tm228 := Eval compute in (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1LF_0LC0RB_---1RB").

Theorem nonhalt228: ~halts tm228 c0.
Proof.
  solve_SBCv1 tm228(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm229 := Eval compute in (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RF_1RB0LB_---0RB").

Theorem nonhalt229: ~halts tm229 c0.
Proof.
  solve_SBCv1 tm229(Build_SBC_cert_v1 E C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.










Definition tm234 := Eval compute in (TM_from_str "1LB1RD_0LC1RC_0LD0LD_1RE1LB_0RF---_0RA0RE").

Theorem nonhalt234: ~halts tm234 c0.
Proof.
  solve_SBCv1 tm234(Build_SBC_cert_v1 B A[0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;0;1;1] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.


Definition tm235 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1RF_0LC0RD").

Theorem nonhalt235: ~halts tm235 c0.
Proof.
  solve_SBCv1 tm235(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm238 := Eval compute in (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RB_0RA1LB").

Theorem nonhalt238: ~halts tm238 c0.
Proof.
  solve_SBCv1 tm238(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm241 := Eval compute in (TM_from_str "1LB0RC_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LA").

Theorem nonhalt241: ~halts tm241 c0.
Proof.
  solve_SBCv1 tm241(Build_SBC_cert_v1 B A[0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;1;1;0] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.




Definition tm243 := Eval compute in (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LF_0RB1RB_0RE---").

Theorem nonhalt243: ~halts tm243 c0.
Proof.
  solve_SBCv1 tm243(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm244 := Eval compute in (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RD_0LB---").

Theorem nonhalt244: ~halts tm244 c0.
Proof.
  solve_SBCv1 tm244(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm245 := Eval compute in (TM_from_str "1RB0LD_1RC1RA_1LA0RE_1LF1LC_0RA0LC_1RB---").

Theorem nonhalt245: ~halts tm245 c0.
Proof.
  solve_SBCv1 tm245(Build_SBC_cert_v1 A C[1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [1;1;0;0] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.






Definition tm248 := Eval compute in (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RB_0RA0LF").

Theorem nonhalt248: ~halts tm248 c0.
Proof.
  solve_SBCv1 tm248(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm251 := Eval compute in (TM_from_str "1RB1RE_0RC0LE_1LD1RF_0LA0RB_1LD---_0RD1RE").

Theorem nonhalt251: ~halts tm251 c0.
Proof.
  solve_SBCv1 tm251(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm253 := Eval compute in (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RE0LF_1LA---").

Theorem nonhalt253: ~halts tm253 c0.
Proof.
  solve_SBCv1 tm253(Build_SBC_cert_v1 A C[1;0;1;0] [1;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.










Definition tm258 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0RC").

Theorem nonhalt258: ~halts tm258 c0.
Proof.
  solve_SBCv1 tm258(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 1).
Qed.




Definition tm260 := Eval compute in (TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE1RE").

Theorem nonhalt260: ~halts tm260 c0.
Proof.
  solve_SBCv1 tm260(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.










Definition tm265 := Eval compute in (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LB1LA_0RF0LA_1RC---").

Theorem nonhalt265: ~halts tm265 c0.
Proof.
  solve_SBCv1 tm265(Build_SBC_cert_v1 B A[1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [1;1;0;0] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.






Definition tm268 := Eval compute in (TM_from_str "1RB0LE_0RC0LD_1LD1RA_0LA0RF_0RC1RD_0RE---").

Theorem nonhalt268: ~halts tm268 c0.
Proof.
  solve_SBCv1 tm268(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm270 := Eval compute in (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LE_0LB0RA").

Theorem nonhalt270: ~halts tm270 c0.
Proof.
  solve_SBCv1 tm270(Build_SBC_cert_v1 D B[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [1] [1] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm271 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0LF").

Theorem nonhalt271: ~halts tm271 c0.
Proof.
  solve_SBCv1 tm271(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 1).
Qed.










Definition tm276 := Eval compute in (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LE_0RD1RD").

Theorem nonhalt276: ~halts tm276 c0.
Proof.
  solve_SBCv1 tm276(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm277 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0LC").

Theorem nonhalt277: ~halts tm277 c0.
Proof.
  solve_SBCv1 tm277(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 4).
Qed.




Definition tm279 := Eval compute in (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0RF_0RB1RB_0LA---").

Theorem nonhalt279: ~halts tm279 c0.
Proof.
  solve_SBCv1 tm279(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.




Definition tm281 := Eval compute in (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0RF0LA_1RC0RB").

Theorem nonhalt281: ~halts tm281 c0.
Proof.
  solve_SBCv1 tm281(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;0;1] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm282 := Eval compute in (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RF_1RD---").

Theorem nonhalt282: ~halts tm282 c0.
Proof.
  solve_SBCv1 tm282(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm283 := Eval compute in (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RE0LC_1RC---").

Theorem nonhalt283: ~halts tm283 c0.
Proof.
  solve_SBCv1 tm283(Build_SBC_cert_v1 A C[1;0;1;0] [1;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


















Definition tm292 := Eval compute in (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RC_1LE0LF").

Theorem nonhalt292: ~halts tm292 c0.
Proof.
  solve_SBCv1 tm292(Build_SBC_cert_v1 E D[0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;1;1;0] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.




Definition tm294 := Eval compute in (TM_from_str "1LB1RE_0LC0LF_1RD1LB_0RA0LD_0RF---_1RC0RD").

Theorem nonhalt294: ~halts tm294 c0.
Proof.
  solve_SBCv1 tm294(Build_SBC_cert_v1 C D[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.




Definition tm296 := Eval compute in (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_---0RC").

Theorem nonhalt296: ~halts tm296 c0.
Proof.
  solve_SBCv1 tm296(Build_SBC_cert_v1 C A[1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.




Definition tm298 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LC0RD").

Theorem nonhalt298: ~halts tm298 c0.
Proof.
  solve_SBCv1 tm298(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm299 := Eval compute in (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RD0RF_0LD---").

Theorem nonhalt299: ~halts tm299 c0.
Proof.
  solve_SBCv1 tm299(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm301 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_0RF---_1RC0RD").

Theorem nonhalt301: ~halts tm301 c0.
Proof.
  solve_SBCv1 tm301(Build_SBC_cert_v1 C D[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.


Definition tm302 := Eval compute in (TM_from_str "1LB1RD_0LC1RC_0LD0RB_1RE1LB_0RF---_0RA0RE").

Theorem nonhalt302: ~halts tm302 c0.
Proof.
  solve_SBCv1 tm302(Build_SBC_cert_v1 B A[0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;0;1;1] [0] [1] [1;0;0] [1;0;0] 3 1).
Qed.












Definition tm308 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1RE").

Theorem nonhalt308: ~halts tm308 c0.
Proof.
  solve_SBCv1 tm308(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 4).
Qed.






Definition tm311 := Eval compute in (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD1RF_1RD---").

Theorem nonhalt311: ~halts tm311 c0.
Proof.
  solve_SBCv1 tm311(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm312 := Eval compute in (TM_from_str "1LB1RC_0LC---_0RD0LF_0LE1RD_1RF0RF_0RA1LB").

Theorem nonhalt312: ~halts tm312 c0.
Proof.
  solve_SBCv1 tm312(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.










Definition tm317 := Eval compute in (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD1RF_1RD---").

Theorem nonhalt317: ~halts tm317 c0.
Proof.
  solve_SBCv1 tm317(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm319 := Eval compute in (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LD_0LC0RD").

Theorem nonhalt319: ~halts tm319 c0.
Proof.
  solve_SBCv1 tm319(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.












Definition tm325 := Eval compute in (TM_from_str "1RB0LB_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA1LC").

Theorem nonhalt325: ~halts tm325 c0.
Proof.
  solve_SBCv1 tm325(Build_SBC_cert_v1 C B[1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [1;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm328 := Eval compute in (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RD1RD").

Theorem nonhalt328: ~halts tm328 c0.
Proof.
  solve_SBCv1 tm328(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.






Definition tm331 := Eval compute in (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF1LB_0RA0LA").

Theorem nonhalt331: ~halts tm331 c0.
Proof.
  solve_SBCv1 tm331(Build_SBC_cert_v1 B A[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 1).
Qed.




Definition tm333 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0RF").

Theorem nonhalt333: ~halts tm333 c0.
Proof.
  solve_SBCv1 tm333(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 4).
Qed.












Definition tm339 := Eval compute in (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RB_0LB---_0RD1RE").

Theorem nonhalt339: ~halts tm339 c0.
Proof.
  solve_SBCv1 tm339(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.








Definition tm343 := Eval compute in (TM_from_str "1LB0LA_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RC").

Theorem nonhalt343: ~halts tm343 c0.
Proof.
  solve_SBCv1 tm343(Build_SBC_cert_v1 B F[0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;1;1;0] [0] [1] [1;0;0] [1;0;0] 3 0).
Qed.
















Definition tm351 := Eval compute in (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RC_0RA1LE_1RC---").

Theorem nonhalt351: ~halts tm351 c0.
Proof.
  solve_SBCv1 tm351(Build_SBC_cert_v1 D C[1;1;1;0] [0;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.










Definition tm356 := Eval compute in (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RB_0RA0LD").

Theorem nonhalt356: ~halts tm356 c0.
Proof.
  solve_SBCv1 tm356(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.


Definition tm357 := Eval compute in (TM_from_str "1RB0LB_0RC0LC_1LD1RE_0LA0RB_0RF---_1RA0RB").

Theorem nonhalt357: ~halts tm357 c0.
Proof.
  solve_SBCv1 tm357(Build_SBC_cert_v1 A B[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 0).
Qed.






Definition tm360 := Eval compute in (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA1LB_0RA1RB_---0RE").

Theorem nonhalt360: ~halts tm360 c0.
Proof.
  solve_SBCv1 tm360(Build_SBC_cert_v1 C A[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.












Definition tm366 := Eval compute in (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RD").

Theorem nonhalt366: ~halts tm366 c0.
Proof.
  solve_SBCv1 tm366(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.


Definition tm367 := Eval compute in (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RF_1LD---").

Theorem nonhalt367: ~halts tm367 c0.
Proof.
  solve_SBCv1 tm367(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.










Definition tm372 := Eval compute in (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LA_0RA1LE_1RC---").

Theorem nonhalt372: ~halts tm372 c0.
Proof.
  solve_SBCv1 tm372(Build_SBC_cert_v1 D C[1;0;1;0] [0;1;1;0] [1;0;1;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;0] [0] [1] [1;0] [1;0] 3 1).
Qed.




Definition tm374 := Eval compute in (TM_from_str "1RB1RE_0RC0LD_1LD1RA_0LA0RF_1LD---_0RB0LE").

Theorem nonhalt374: ~halts tm374 c0.
Proof.
  solve_SBCv1 tm374(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.
















Definition tm382 := Eval compute in (TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD0LF").

Theorem nonhalt382: ~halts tm382 c0.
Proof.
  solve_SBCv1 tm382(Build_SBC_cert_v1 D C[0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;0;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0;0] [0;1;1;0] [0] [1] [1;0;0] [1;0;0] 7 4).
Qed.






Definition tm385 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LC").

Theorem nonhalt385: ~halts tm385 c0.
Proof.
  solve_SBCv1 tm385(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 0).
Qed.


Definition tm386 := Eval compute in (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RF_0LA0RB").

Theorem nonhalt386: ~halts tm386 c0.
Proof.
  solve_SBCv1 tm386(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.




Definition tm388 := Eval compute in (TM_from_str "1RB1LC_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA---").

Theorem nonhalt388: ~halts tm388 c0.
Proof.
  solve_SBCv1 tm388(Build_SBC_cert_v1 E C[0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;1;0;1] [0;0;0] [0;1;0] [0;1] [0;1] 7 4).
Qed.


Definition tm389 := Eval compute in (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF---_1RA0RB").

Theorem nonhalt389: ~halts tm389 c0.
Proof.
  solve_SBCv1 tm389(Build_SBC_cert_v1 A B[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 0).
Qed.






















Definition tm400 := Eval compute in (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA0LA_0RF---_1RC0RD").

Theorem nonhalt400: ~halts tm400 c0.
Proof.
  solve_SBCv1 tm400(Build_SBC_cert_v1 C D[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 3 1).
Qed.




Definition tm402 := Eval compute in (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0RD").

Theorem nonhalt402: ~halts tm402 c0.
Proof.
  solve_SBCv1 tm402(Build_SBC_cert_v1 B C[0;0;1;0] [1;0;1;0] [0;1;0;1] [1;0;0;0;0;0;0;0;0;0;0;0] [] [] [0;1;0;0;0] [1;1;0;1;0] [0;0;0] [0;1;0] [0;1] [0;1] 7 1).
Qed.




Definition tm404 := Eval compute in (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LE---_0RF1LF_0LA0RB").

Theorem nonhalt404: ~halts tm404 c0.
Proof.
  solve_SBCv1 tm404(Build_SBC_cert_v1 D C[0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;0;0;0;0;0;0;0;0;0;0] [] [] [1;0;0] [0;1;1] [0] [1] [1;0] [1;0] 3 0).
Qed.














Definition tm411 := Eval compute in (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD1RD_0LC---").

Theorem nonhalt411: ~halts tm411 c0.
Proof.
  solve_SBCv1 tm411(Build_SBC_cert_v1 A C[0;0;1;0] [1;0;1;0] [1;0;1;0] [1;0;0;0;0;0;0;0;0;0;0;0] [0] [0] [1;0;0] [1;1;0] [0] [1] [1;0] [1;0] 3 0).
Qed.










