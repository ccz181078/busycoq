
From BusyCoq Require Import Individual62.
From BusyCoq Require Import BECv1.
Require Import ZArith.
Require Import String.


Definition tm0 := Eval compute in (TM_from_str "1RB0RF_0LC0RB_1RA1LD_0LC0LE_1LA0LF_---1LE").

Theorem nonhalt0: ~halts tm0 c0.
Proof.
  solve_BECv1 tm0(Build_BEC_cert_v1 E B A B [0] [1] [1] [0] [1] [0;1] [1;1] [0] [1] [0] [1;1;0] [1;0;1] [1;0;1;0;1;0;1] [1;1;1;1;0] 1 0 0).
Qed.




Definition tm2 := Eval compute in (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LA---").

Theorem nonhalt2: ~halts tm2 c0.
Proof.
  solve_BECv1 tm2(Build_BEC_cert_v1 E C A B [0] [1] [1] [] [] [1] [1] [0] [] [] [0;0] [1;0] [1;0;1;1;1] [1;1;0;0] 2 1 2).
Qed.


Definition tm3 := Eval compute in (TM_from_str "1LB---_1LC0LA_1RD1LA_1RE0RD_0LE1LF_0LB0RF").

Theorem nonhalt3: ~halts tm3 c0.
Proof.
  solve_BECv1 tm3(Build_BEC_cert_v1 A F A D [0;0;0] [0;0;1] [1;1;1] [] [] [0;1] [0;1] [0] [0;1] [0;0] [0;1] [0;1;0;1] [1;1;1;0;0;1;0;1;0;1] [0;1;0;1;0;1] 2 0 1).
Qed.






Definition tm6 := Eval compute in (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LF0LE_1LB---").

Theorem nonhalt6: ~halts tm6 c0.
Proof.
  solve_BECv1 tm6(Build_BEC_cert_v1 E B C D [0;0] [1;1] [1;1] [] [] [1;1;1;0] [1;0;0;1] [0;0] [] [] [1;0;0;0;0;0] [1;1;1;1;1;0] [1;1;1;1;1;0;1;1;1;0;1;1;1;0] [1;0;0;1;1;0;0;0;0;0] 1 0 0).
Qed.


Definition tm7 := Eval compute in (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LC0LA").

Theorem nonhalt7: ~halts tm7 c0.
Proof.
  solve_BECv1 tm7(Build_BEC_cert_v1 F B D B [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0;0] [1;1;1;0;1] [1;1;1;0;1;0;1;0;1] [1;1;1;1;0;0] 1 0 0).
Qed.


Definition tm8 := Eval compute in (TM_from_str "1LB0RD_1LC1RE_0LD1LF_0RE0LC_1RA0RA_0LB---").

Theorem nonhalt8: ~halts tm8 c0.
Proof.
  solve_BECv1 tm8(Build_BEC_cert_v1 D A B D [0;0;0] [0;1;0] [0;1;1] [] [] [1;0;1;1;1] [1;0;0;0;0] [0;0] [0] [0] [1;0;0] [0;1;1;1] [0;1;1;1;1;0;1;1;1;1;0;1;1;1] [1;0;0;0;0;1;0;0] 1 0 0).
Qed.






Definition tm11 := Eval compute in (TM_from_str "1RB1LA_0RC1LF_1LD0RB_1LE---_0LF1LB_0LA1RC").

Theorem nonhalt11: ~halts tm11 c0.
Proof.
  solve_BECv1 tm11(Build_BEC_cert_v1 A B A B [0;0] [0;1] [0;1] [0;0] [1;1] [1;1] [1;1] [0;0] [1;1] [0;0] [1;1;1;1] [1;1;1;1] [0;1;0;0;1;1;1;1;1;1] [1;1;1;1;1;1;1;1] 2 0 1).
Qed.




Definition tm13 := Eval compute in (TM_from_str "1LB0LE_1RC1LB_0LE0RD_1RC0RD_1LA1LF_0LA---").

Theorem nonhalt13: ~halts tm13 c0.
Proof.
  solve_BECv1 tm13(Build_BEC_cert_v1 E D B D [0] [1] [1] [0] [1] [0;1] [0;1] [0] [] [] [0;1;0;0] [1;0;1] [1;0;1;0;1;0;1] [0;1;0;1;0;0] 1 0 0).
Qed.


Definition tm14 := Eval compute in (TM_from_str "1RB0RA_1LC0LF_0LF1LD_0LE---_0RB1LE_1RA1LF").

Theorem nonhalt14: ~halts tm14 c0.
Proof.
  solve_BECv1 tm14(Build_BEC_cert_v1 E B F A [0] [1] [1] [] [] [1;1] [1;1] [0] [1;1] [1;0] [0] [1;1;0] [1;1;0;1;1;1;1] [1;1;0] 1 0 0).
Qed.


Definition tm15 := Eval compute in (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LB1LF").

Theorem nonhalt15: ~halts tm15 c0.
Proof.
  solve_BECv1 tm15(Build_BEC_cert_v1 F A F A [0;0] [1;1] [1;1] [] [] [1;1;0;1] [0;1;1;0] [0;0] [] [] [] [] [1;1;0;1;1;1;0;1] [0;1;1;0] 1 0 0).
Qed.




Definition tm17 := Eval compute in (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LB0RE").

Theorem nonhalt17: ~halts tm17 c0.
Proof.
  solve_BECv1 tm17(Build_BEC_cert_v1 B A E A [0] [1] [1] [] [] [0;1;1] [0;1;0] [0;0] [] [] [0;0] [1;1] [1;1;0;1;1;0;1;1] [0;1;0;0;0] 1 0 0).
Qed.


Definition tm18 := Eval compute in (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1RA0LA_---1LA").

Theorem nonhalt18: ~halts tm18 c0.
Proof.
  solve_BECv1 tm18(Build_BEC_cert_v1 A D C D [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0;0] [1;1;1;0;1] [1;1;1;0;1;0;1;0;1] [1;1;1;1;0;0] 1 0 0).
Qed.


Definition tm19 := Eval compute in (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LE---_0RB1LE_1RA1LF").

Theorem nonhalt19: ~halts tm19 c0.
Proof.
  solve_BECv1 tm19(Build_BEC_cert_v1 E B F A [0] [1] [1] [] [] [1;1] [1;1] [0] [1;1] [1;0] [0] [1;1;0] [1;1;0;1;1;1;1] [1;1;0] 1 0 0).
Qed.


Definition tm20 := Eval compute in (TM_from_str "1LB0RA_1LC0LE_1RD0LF_1LA0RE_0RD1RA_0LC---").

Theorem nonhalt20: ~halts tm20 c0.
Proof.
  solve_BECv1 tm20(Build_BEC_cert_v1 F A E A [0;0;0] [1;0;1] [1;1;1] [0] [0] [0;1;1;1;1;1;1] [0;0;0;0;1;0;1] [0;0;0;0] [0;0] [0;0] [0;0] [1;1;1] [1;1;1;0;1;1;1;1;1;1;0;1;1;1;1;1;1] [0;0;0;0;1;0;1;0;0] 1 0 0).
Qed.




Definition tm22 := Eval compute in (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1LB_1LA0LF_---0LB").

Theorem nonhalt22: ~halts tm22 c0.
Proof.
  solve_BECv1 tm22(Build_BEC_cert_v1 D D B C [0;0] [1;0] [0;0] [] [] [1;1;1;1] [1;1;1;1] [0;0] [1] [0] [1] [1;1] [1;1;1;1;1;1;1;1;1;1] [1;1;1;1;1] 1 0 0).
Qed.


Definition tm23 := Eval compute in (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1RD_0LE---").

Theorem nonhalt23: ~halts tm23 c0.
Proof.
  solve_BECv1 tm23(Build_BEC_cert_v1 F B E B [0] [1] [1] [0] [1] [0;1] [0;1] [0] [1] [0] [0;1;0;0] [1;1;0;1] [1;1;0;1;0;1;0;1] [0;1;0;1;0;0] 1 0 0).
Qed.


Definition tm24 := Eval compute in (TM_from_str "1LB---_1LC0LF_1RD0LC_0RD0RE_1LA1LC_1RE1LF").

Theorem nonhalt24: ~halts tm24 c0.
Proof.
  solve_BECv1 tm24(Build_BEC_cert_v1 F E C D [0] [1] [0] [] [] [1;1] [1;1] [0] [1] [0] [1;1;0] [0;1;1;1] [0;1;1;1;1;1;1;1] [1;1;1;1;0] 1 0 0).
Qed.




Definition tm26 := Eval compute in (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB0LF_---0LA").

Theorem nonhalt26: ~halts tm26 c0.
Proof.
  solve_BECv1 tm26(Build_BEC_cert_v1 B A B A [0;0] [1;1] [1;1] [] [] [1;1;0;1] [0;1;1;0] [0;0] [1] [0] [] [1] [1;1;1;0;1;1;1;0;1] [0;1;1;0] 1 0 0).
Qed.






Definition tm29 := Eval compute in (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LC0RE").

Theorem nonhalt29: ~halts tm29 c0.
Proof.
  solve_BECv1 tm29(Build_BEC_cert_v1 C A E A [0] [1] [1] [] [] [0;1] [1;0] [0] [] [] [0;0] [1;1] [1;1;0;1;0;1] [1;0;0;0] 1 0 0).
Qed.


Definition tm30 := Eval compute in (TM_from_str "1RB1LF_1LC0RB_0RC1RD_0LD1LE_0LF1LA_0LA---").

Theorem nonhalt30: ~halts tm30 c0.
Proof.
  solve_BECv1 tm30(Build_BEC_cert_v1 F B F B [0;0;0] [0;0;1] [1;1;1] [] [] [0;1] [0;1] [0] [1] [0] [0;1;0;1] [1;0;1;0;1] [1;1;1;1;0;0;1;0;1;0;1] [0;1;0;1;0;1;0;1] 2 1 2).
Qed.




Definition tm32 := Eval compute in (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RC0LA_---1LA").

Theorem nonhalt32: ~halts tm32 c0.
Proof.
  solve_BECv1 tm32(Build_BEC_cert_v1 A D C D [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0;0] [1;1;1;0;1] [1;1;1;0;1;0;1;0;1] [1;1;1;1;0;0] 1 0 0).
Qed.




Definition tm34 := Eval compute in (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RF---_1RA1LF").

Theorem nonhalt34: ~halts tm34 c0.
Proof.
  solve_BECv1 tm34(Build_BEC_cert_v1 B A F A [0] [1] [1] [] [] [0;1;1] [0;1;0] [0;0] [] [] [0;0;0] [1;1;1] [1;1;1;0;1;1;0;1;1] [0;1;0;0;0;0] 1 0 0).
Qed.


Definition tm35 := Eval compute in (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA1LD_1RF1LE_0RA0RF").

Theorem nonhalt35: ~halts tm35 c0.
Proof.
  solve_BECv1 tm35(Build_BEC_cert_v1 D A E F [0] [1] [1] [] [] [1;1] [1;1] [0] [1] [0] [0] [1;0] [1;0;1;1;1;1] [1;1;0] 1 0 0).
Qed.








Definition tm39 := Eval compute in (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_0RE---").

Theorem nonhalt39: ~halts tm39 c0.
Proof.
  solve_BECv1 tm39(Build_BEC_cert_v1 B A E A [0] [1] [1] [] [] [0;1;1] [0;1;0] [0;0] [] [] [0;0] [1;1] [1;1;0;1;1;0;1;1] [0;1;0;0;0] 1 0 0).
Qed.


Definition tm40 := Eval compute in (TM_from_str "1LB0LD_1RC1LB_1RD0RC_0RE0LF_1LF---_0LA0RB").

Theorem nonhalt40: ~halts tm40 c0.
Proof.
  solve_BECv1 tm40(Build_BEC_cert_v1 A C B C [0] [1] [1] [] [] [0;1] [1;0] [0;0;0] [] [] [0] [1] [1;0;1;0;1;0;1] [1;0;1;0;0] 2 1 2).
Qed.


Definition tm41 := Eval compute in (TM_from_str "1LB1LE_1RC0LB_0LC1RD_0LA0RA_0RD1LF_1LA---").

Theorem nonhalt41: ~halts tm41 c0.
Proof.
  solve_BECv1 tm41(Build_BEC_cert_v1 A A A A [0;0;0] [1;1;0] [1;1;1] [0] [1] [0;1;1;1;1] [0;1;1;0;0] [0;0] [1;1;1] [0;0;0] [] [1;1] [1;1;0;1;1;1;1;0;1;1;1;1] [0;1;1;0;0] 1 0 0).
Qed.






Definition tm44 := Eval compute in (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RF0LD").

Theorem nonhalt44: ~halts tm44 c0.
Proof.
  solve_BECv1 tm44(Build_BEC_cert_v1 B A B A [0;0] [1;1] [1;1] [] [] [1;1;0;1] [0;1;1;0] [0;0] [1] [0] [] [1] [1;1;1;0;1;1;1;0;1] [0;1;1;0] 1 0 0).
Qed.




Definition tm46 := Eval compute in (TM_from_str "1LB0LE_1LC---_1RD0LD_0RF0LA_0RC0LC_1LB0RF").

Theorem nonhalt46: ~halts tm46 c0.
Proof.
  solve_BECv1 tm46(Build_BEC_cert_v1 C F C F [0;0] [1;0] [1;1] [0] [1] [1;1;0;1] [0;1;0;0] [0;0] [1;1] [0;0] [] [1] [1;1;1;0;1;1;1;0;1] [0;1;0;0] 1 0 0).
Qed.




Definition tm48 := Eval compute in (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LD1LA").

Theorem nonhalt48: ~halts tm48 c0.
Proof.
  solve_BECv1 tm48(Build_BEC_cert_v1 A C B C [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0] [1;1;0;1] [1;1;0;1;0;1;0;1] [1;1;1;1;0] 1 0 0).
Qed.


Definition tm49 := Eval compute in (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---1LE").

Theorem nonhalt49: ~halts tm49 c0.
Proof.
  solve_BECv1 tm49(Build_BEC_cert_v1 E C B C [0] [1] [1] [] [] [1;0;1] [0;1;1] [0;0] [] [] [0;0] [1;1] [1;1;1;0;1;1;0;1] [0;1;1;0;0] 1 0 0).
Qed.




Definition tm51 := Eval compute in (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LA0LF_---1LD").

Theorem nonhalt51: ~halts tm51 c0.
Proof.
  solve_BECv1 tm51(Build_BEC_cert_v1 D C B C [0] [1] [1] [] [] [1;0;1] [0;1;1] [0;0] [] [] [0;0;0] [1;1;1] [1;1;1;1;0;1;1;0;1] [0;1;1;0;0;0] 1 0 0).
Qed.








Definition tm55 := Eval compute in (TM_from_str "1LB---_0LC0LF_1RD1LC_0RE0RD_1LA0LC_1RE1LF").

Theorem nonhalt55: ~halts tm55 c0.
Proof.
  solve_BECv1 tm55(Build_BEC_cert_v1 F E C D [0] [1] [1] [] [] [1;1] [1;1] [0] [1] [0] [1;1;0] [1;0;1;1] [1;0;1;1;1;1;1;1] [1;1;1;1;0] 1 0 0).
Qed.


Definition tm56 := Eval compute in (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_1RF1LE_---0RA").

Theorem nonhalt56: ~halts tm56 c0.
Proof.
  solve_BECv1 tm56(Build_BEC_cert_v1 B A E A [0] [1] [1] [0] [1] [0;1;1] [0;1;0] [0;0] [] [] [0;0] [1] [1;0;1;1;0;1;1] [0;1;0;0;0] 1 0 0).
Qed.


Definition tm57 := Eval compute in (TM_from_str "1LB0LE_1LC---_1LD1LA_0RE1LE_0LA1RF_0RE0RF").

Theorem nonhalt57: ~halts tm57 c0.
Proof.
  solve_BECv1 tm57(Build_BEC_cert_v1 A F B F [0;0;0] [0;1;0] [1;1;1] [] [] [0;1;1;1;1] [0;0;0;1;0] [0;0] [] [] [0] [1] [1;0;1;1;1;1;0;1;1;1;1] [0;0;0;1;0;0] 1 0 0).
Qed.












Definition tm63 := Eval compute in (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LD_1RF0LE_0RF0RA").

Theorem nonhalt63: ~halts tm63 c0.
Proof.
  solve_BECv1 tm63(Build_BEC_cert_v1 D A E F [0] [1] [0] [] [] [1;1] [1;1] [0] [1] [0] [0] [0;1] [0;1;1;1;1;1] [1;1;0] 1 0 0).
Qed.


Definition tm64 := Eval compute in (TM_from_str "1RB1RD_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1RA---").

Theorem nonhalt64: ~halts tm64 c0.
Proof.
  solve_BECv1 tm64(Build_BEC_cert_v1 D B A B [0] [1] [1] [0] [1] [0;1] [0;1] [0] [1] [0] [0;1;0;0;0] [1;1;1;0;1] [1;1;1;0;1;0;1;0;1] [0;1;0;1;0;0;0] 1 0 0).
Qed.




Definition tm66 := Eval compute in (TM_from_str "1LB0LF_1RC1LB_0LC1LD_0LA1RE_1RC0RE_1LA---").

Theorem nonhalt66: ~halts tm66 c0.
Proof.
  solve_BECv1 tm66(Build_BEC_cert_v1 F E B E [0] [1] [1] [0] [1] [0;1] [0;1] [0] [] [] [0;1;0;0] [1;0;1] [1;0;1;0;1;0;1] [0;1;0;1;0;0] 1 0 0).
Qed.


Definition tm67 := Eval compute in (TM_from_str "1LB0RA_0LC0LF_1LD0RA_1RE1LB_---1RF_0RA0LD").

Theorem nonhalt67: ~halts tm67 c0.
Proof.
  solve_BECv1 tm67(Build_BEC_cert_v1 C A C A [0;0] [1;1] [1;1] [0] [0] [1;1;0;1] [0;1;1;0] [0;0] [0;1] [0;0] [] [1] [1;1;1;0;1;1;1;0;1] [0;1;1;0] 1 0 0).
Qed.


Definition tm68 := Eval compute in (TM_from_str "1RB0RD_0LC1LE_0RD0LB_1RA1LA_1LF0RA_1LB---").

Theorem nonhalt68: ~halts tm68 c0.
Proof.
  solve_BECv1 tm68(Build_BEC_cert_v1 F D F D [0;0;0] [0;1;0] [1;1;1] [0] [1] [0;0;1;1;1] [0;0;1;0;0] [0;0] [1;1] [0;0] [] [1] [1;0;0;1;1;1;0;0;1;1;1] [0;0;1;0;0] 1 0 0).
Qed.






Definition tm71 := Eval compute in (TM_from_str "1LB0LC_1LC1RA_1RD1LA_0LE0RD_1RC1LF_---0LA").

Theorem nonhalt71: ~halts tm71 c0.
Proof.
  solve_BECv1 tm71(Build_BEC_cert_v1 A D A D [0;0;0] [0;0;1] [1;1;1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;1;1] [1;0;1;0;1] [1;1;1;1;0;0;1;0;1;0;1] [1;1;1;1;1;1;0;1] 2 1 2).
Qed.






Definition tm74 := Eval compute in (TM_from_str "1RB0RA_1RC1LE_0LD1LB_0RA0LC_1LF1RA_1LC---").

Theorem nonhalt74: ~halts tm74 c0.
Proof.
  solve_BECv1 tm74(Build_BEC_cert_v1 E A E A [0;0;0;0] [0;0;1;0] [1;1;1;1] [] [] [0;0;1;1;1;1] [0;0;0;1;0;0] [0;0] [1;1] [0;0] [] [1;1] [1;1;0;0;1;1;1;1;0;0;1;1;1;1] [0;0;0;1;0;0] 1 0 0).
Qed.






Definition tm77 := Eval compute in (TM_from_str "1RB0LE_0RC1LA_1RD1LF_0LB0RD_1LC0LF_1LE---").

Theorem nonhalt77: ~halts tm77 c0.
Proof.
  solve_BECv1 tm77(Build_BEC_cert_v1 E D E D [0;0;0] [0;1;0] [1;1;1] [] [] [0;1] [1;0] [0] [1] [0] [1;0;1;0] [1;0;1;0;1] [1;1;1;1;0;0;1;0;1;0;1] [1;0;1;0;1;0;1;0] 2 1 2).
Qed.


Definition tm78 := Eval compute in (TM_from_str "1LB1RA_1LC1LF_1LD0LE_1RE0LD_0RE0RA_---0LC").

Theorem nonhalt78: ~halts tm78 c0.
Proof.
  solve_BECv1 tm78(Build_BEC_cert_v1 C A D E [0] [1] [0] [] [] [1;1] [1;1] [0] [] [] [0] [1] [1;1;1;1;1] [1;1;0] 1 0 0).
Qed.


Definition tm79 := Eval compute in (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1LE_---0RE").

Theorem nonhalt79: ~halts tm79 c0.
Proof.
  solve_BECv1 tm79(Build_BEC_cert_v1 C A E A [0] [1] [1] [] [] [0;1] [1;0] [0] [] [] [0] [1] [1;0;1;0;1] [1;0;0] 1 0 0).
Qed.










Definition tm84 := Eval compute in (TM_from_str "1RB0LA_0LC1RC_0LD0RD_1LA1LE_0RC1LF_1LD---").

Theorem nonhalt84: ~halts tm84 c0.
Proof.
  solve_BECv1 tm84(Build_BEC_cert_v1 F D F D [0;0;0] [0;1;1] [1;1;1] [0] [1] [0;1;1;1;1] [0;0;1;1;0] [0;0] [1;1] [0;0] [] [1] [1;0;1;1;1;1;0;1;1;1;1] [0;0;1;1;0] 1 0 0).
Qed.


Definition tm85 := Eval compute in (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_---1LE").

Theorem nonhalt85: ~halts tm85 c0.
Proof.
  solve_BECv1 tm85(Build_BEC_cert_v1 E B D B [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0;0] [1;1;1;0;1] [1;1;1;0;1;0;1;0;1] [1;1;1;1;0;0] 1 0 0).
Qed.














Definition tm92 := Eval compute in (TM_from_str "1LB1RA_1RC1LF_0LD1LC_1RE1LD_0RA0RE_---0LC").

Theorem nonhalt92: ~halts tm92 c0.
Proof.
  solve_BECv1 tm92(Build_BEC_cert_v1 C A D E [0] [1] [1] [] [] [1;1] [1;1] [0] [] [] [0] [0] [0;1;1;1;1] [1;1;0] 1 0 0).
Qed.


Definition tm93 := Eval compute in (TM_from_str "1RB0LA_1RC---_1LD0RF_0LA1LE_1LA1LC_0LC1RE").

Theorem nonhalt93: ~halts tm93 c0.
Proof.
  solve_BECv1 tm93(Build_BEC_cert_v1 A E C E [0;0;0] [0;1;1] [1;1;1] [1] [1] [0;1;1;1;1] [0;0;0;1;1] [0;0] [0;0] [1;0] [0] [1;1] [1;1;0;1;1;1;1;0;1;1;1;1] [0;0;0;1;1;0] 1 0 0).
Qed.


Definition tm94 := Eval compute in (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LF_0LC0RD_1LC---").

Theorem nonhalt94: ~halts tm94 c0.
Proof.
  solve_BECv1 tm94(Build_BEC_cert_v1 C A C A [0;0;0] [0;1;0] [1;1;1] [] [] [0;1] [1;0] [0] [] [] [1;0] [0;1] [0;1;0;1;0;1;0;1] [1;0;1;0;1;0] 2 2 3).
Qed.




Definition tm96 := Eval compute in (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RF_---0LF_1RC1LF").

Theorem nonhalt96: ~halts tm96 c0.
Proof.
  solve_BECv1 tm96(Build_BEC_cert_v1 F C A B [0] [1] [1] [] [] [1;1] [1;1] [0] [1] [0] [1;0] [1;0;1] [1;0;1;1;1;1;1] [1;1;1;0] 1 0 0).
Qed.










Definition tm101 := Eval compute in (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RE_1RF1LE_0RA0RF").

Theorem nonhalt101: ~halts tm101 c0.
Proof.
  solve_BECv1 tm101(Build_BEC_cert_v1 C F E F [0] [1] [1] [] [] [0;0;1] [1;0;0] [0;0] [] [] [0] [1] [1;0;0;1;0;0;1] [1;0;0;0] 1 0 0).
Qed.








Definition tm105 := Eval compute in (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LD").

Theorem nonhalt105: ~halts tm105 c0.
Proof.
  solve_BECv1 tm105(Build_BEC_cert_v1 D C A B [0] [1] [1] [] [] [1;1] [1;1] [0] [1] [0] [1;0] [1;0;1] [1;0;1;1;1;1;1] [1;1;1;0] 1 0 0).
Qed.






Definition tm108 := Eval compute in (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LB0RC").

Theorem nonhalt108: ~halts tm108 c0.
Proof.
  solve_BECv1 tm108(Build_BEC_cert_v1 B A E A [0] [1] [1] [] [] [1;0;1] [0;1;0] [0;0] [] [] [0;0] [1;1] [1;1;1;0;1;1;0;1] [0;1;0;0;0] 1 0 0).
Qed.


Definition tm109 := Eval compute in (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RD0LA_---1LA").

Theorem nonhalt109: ~halts tm109 c0.
Proof.
  solve_BECv1 tm109(Build_BEC_cert_v1 A D C D [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0;0] [1;1;1;0;1] [1;1;1;0;1;0;1;0;1] [1;1;1;1;0;0] 1 0 0).
Qed.






Definition tm112 := Eval compute in (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LD0LA").

Theorem nonhalt112: ~halts tm112 c0.
Proof.
  solve_BECv1 tm112(Build_BEC_cert_v1 F B D B [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0] [1;1;0;1] [1;1;0;1;0;1;0;1] [1;1;1;1;0] 1 0 0).
Qed.




Definition tm114 := Eval compute in (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LD---").

Theorem nonhalt114: ~halts tm114 c0.
Proof.
  solve_BECv1 tm114(Build_BEC_cert_v1 A C A B [0;0] [1;0] [1;1] [] [] [1;1;1] [1;1;1] [0] [1;0] [0;0] [1;1;1] [1;0;1;1;1] [1;0;1;1;1;1;1;1;1;1;1] [1;1;1;1;1;1] 1 0 0).
Qed.


Definition tm115 := Eval compute in (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RE_1RF0LE_0RF0RA").

Theorem nonhalt115: ~halts tm115 c0.
Proof.
  solve_BECv1 tm115(Build_BEC_cert_v1 B A E F [0] [1] [0] [] [] [0;1;1] [0;1;0] [0;0] [] [] [0;0] [0;1] [0;1;0;1;1;0;1;1] [0;1;0;0;0] 1 0 0).
Qed.








Definition tm119 := Eval compute in (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1LB---").

Theorem nonhalt119: ~halts tm119 c0.
Proof.
  solve_BECv1 tm119(Build_BEC_cert_v1 A C A B [0;0] [1;0] [1;1] [] [] [1;1;1] [1;1;1] [0] [1;0] [0;0] [1;1;1] [1;0;1;1;1] [1;0;1;1;1;1;1;1;1;1;1] [1;1;1;1;1;1] 1 0 0).
Qed.




Definition tm121 := Eval compute in (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RA0LF_---1LE").

Theorem nonhalt121: ~halts tm121 c0.
Proof.
  solve_BECv1 tm121(Build_BEC_cert_v1 E B A B [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;1;1;0] [1;1;0;1;0;1] [1;1;1;0;0;1;0;1;0;1] [1;1;1;1;1;1;0] 1 0 0).
Qed.


Definition tm122 := Eval compute in (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1RC0LA").

Theorem nonhalt122: ~halts tm122 c0.
Proof.
  solve_BECv1 tm122(Build_BEC_cert_v1 F D C D [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;1;1;0] [1;1;0;1;0;1] [1;1;1;0;0;1;0;1;0;1] [1;1;1;1;1;1;0] 1 0 0).
Qed.


Definition tm123 := Eval compute in (TM_from_str "1LB1RA_1RC1LF_1LD1LC_1RE0LD_0RE0RA_---0LC").

Theorem nonhalt123: ~halts tm123 c0.
Proof.
  solve_BECv1 tm123(Build_BEC_cert_v1 C A D E [0] [1] [0] [] [] [1;1] [1;1] [0] [] [] [0] [1] [1;1;1;1;1] [1;1;0] 1 0 0).
Qed.




Definition tm125 := Eval compute in (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LA1RF_1RC0LF").

Theorem nonhalt125: ~halts tm125 c0.
Proof.
  solve_BECv1 tm125(Build_BEC_cert_v1 A D F C [0] [1] [0] [] [] [1;1] [0;1] [0] [1;1] [1;0] [0;1;0;0] [0;0;0;1;1;1] [0;0;0;1;1;1;1;1;1;1] [0;1;0;1;0;0] 1 0 0).
Qed.






Definition tm128 := Eval compute in (TM_from_str "1RB1LF_1RC0RB_0LC1LD_0LF1LE_0RE1LA_0LA---").

Theorem nonhalt128: ~halts tm128 c0.
Proof.
  solve_BECv1 tm128(Build_BEC_cert_v1 F B F B [0;0;0] [0;0;1] [1;1;1] [0] [1] [0;1] [0;1] [0] [1] [0] [0;1;0;1] [0;1;0;1] [1;1;1;0;0;1;0;1;0;1] [0;1;0;1;0;1;0;1] 2 2 3).
Qed.


Definition tm129 := Eval compute in (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA---").

Theorem nonhalt129: ~halts tm129 c0.
Proof.
  solve_BECv1 tm129(Build_BEC_cert_v1 F C B C [0] [1] [1] [] [] [0;1] [0;1] [0] [] [] [0;1;0;0] [1;1;0;1] [1;1;0;1;0;1;0;1] [0;1;0;1;0;0] 1 0 0).
Qed.


Definition tm130 := Eval compute in (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LB0LA").

Theorem nonhalt130: ~halts tm130 c0.
Proof.
  solve_BECv1 tm130(Build_BEC_cert_v1 F D C D [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0;0] [1;1;1;0;1] [1;1;1;0;1;0;1;0;1] [1;1;1;1;0;0] 1 0 0).
Qed.


Definition tm131 := Eval compute in (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LC0LF_---1LE").

Theorem nonhalt131: ~halts tm131 c0.
Proof.
  solve_BECv1 tm131(Build_BEC_cert_v1 E B A B [0] [1] [1] [] [] [0;1] [1;1] [0] [1] [0] [1;1;0;0] [1;1;1;0;1] [1;1;1;0;1;0;1;0;1] [1;1;1;1;0;0] 1 0 0).
Qed.
