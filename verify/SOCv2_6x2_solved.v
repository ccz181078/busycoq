
From BusyCoq Require Import Individual62.
From BusyCoq Require Import SOCv2.
Require Import ZArith.
Require Import String.

Open Scope list.

Definition tm0 := Eval compute in (TM_from_str "1RB1LA_1LC1RF_0RD0LD_1LE0LC_1RA---_1RE0RB").

Theorem nonhalt0: ~halts tm0 c0.
Proof.
  solve_SOCv2 tm0 (Build_SOC_cert_v2 A F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 127 23).
Qed.




Definition tm2 := Eval compute in (TM_from_str "1RB---_1RC1LB_1LD1RF_0LF0LE_1LC0LE_1RA0RC").

Theorem nonhalt2: ~halts tm2 c0.
Proof.
  solve_SOCv2 tm2 (Build_SOC_cert_v2 B F [1;1;1;1;1] [1;0;1;0;1] 1%nat []%nat [0;0]%nat [1;0]%nat 7 1).
Qed.




















Definition tm12 := Eval compute in (TM_from_str "1RB1LA_1LC1RF_1RA1RD_---1LE_0RB0LE_1RC0RB").

Theorem nonhalt12: ~halts tm12 c0.
Proof.
  solve_SOCv2 tm12 (Build_SOC_cert_v2 A F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 15 1).
Qed.


Definition tm13 := Eval compute in (TM_from_str "1LB1LC_0RA0LB_1RD---_1RE1LD_1LB1RF_1RC0RE").

Theorem nonhalt13: ~halts tm13 c0.
Proof.
  solve_SOCv2 tm13 (Build_SOC_cert_v2 D F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 3 1).
Qed.


Definition tm14 := Eval compute in (TM_from_str "1RB0LD_1RC1LB_1LA1RF_---0LE_0RC0LD_1RA0RC").

Theorem nonhalt14: ~halts tm14 c0.
Proof.
  solve_SOCv2 tm14 (Build_SOC_cert_v2 B F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 127 23).
Qed.


Definition tm15 := Eval compute in (TM_from_str "1RB1LA_1LC1RE_0RC1LD_1RA1RF_1RD0RB_---0LC").

Theorem nonhalt15: ~halts tm15 c0.
Proof.
  solve_SOCv2 tm15 (Build_SOC_cert_v2 A E [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 15 1).
Qed.




Definition tm17 := Eval compute in (TM_from_str "1LB0LF_1RC1LB_1LA1RD_1RE0RC_1RB---_1LC0LF").

Theorem nonhalt17: ~halts tm17 c0.
Proof.
  solve_SOCv2 tm17 (Build_SOC_cert_v2 B D [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 31 1).
Qed.




Definition tm19 := Eval compute in (TM_from_str "1LB1RE_0RB1LC_1RD1RF_1RA1LD_1RC0RA_---0LB").

Theorem nonhalt19: ~halts tm19 c0.
Proof.
  solve_SOCv2 tm19 (Build_SOC_cert_v2 D E [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 3 1).
Qed.












Definition tm25 := Eval compute in (TM_from_str "1LB1RC_0LC0LF_1RD0RA_1RE---_1RA1LA_1RB0LF").

Theorem nonhalt25: ~halts tm25 c0.
Proof.
  solve_SOCv2 tm25 (Build_SOC_cert_v2 C C [0;1;1] [1;0;1] 1%nat [1]%nat [1;1]%nat [0]%nat 3 1).
Qed.








Definition tm29 := Eval compute in (TM_from_str "1LB0LF_1LC1RE_1RD0LF_1RB1LD_1RC0RB_---0LA").

Theorem nonhalt29: ~halts tm29 c0.
Proof.
  solve_SOCv2 tm29 (Build_SOC_cert_v2 D E [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 15 1).
Qed.
















Definition tm37 := Eval compute in (TM_from_str "1LB0LA_1RC1RF_1RD1LC_1LA1RE_1RB0RD_---0RA").

Theorem nonhalt37: ~halts tm37 c0.
Proof.
  solve_SOCv2 tm37 (Build_SOC_cert_v2 C E [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 3 1).
Qed.












Definition tm43 := Eval compute in (TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1RE0LF").

Theorem nonhalt43: ~halts tm43 c0.
Proof.
  solve_SOCv2 tm43 (Build_SOC_cert_v2 A A [0;1;1] [1;0;1] 1%nat [1]%nat [1;1]%nat [0]%nat 7 1).
Qed.










Definition tm48 := Eval compute in (TM_from_str "1RB1RE_1RC1LB_1LD1RF_0RD1LA_---0LD_1RA0RC").

Theorem nonhalt48: ~halts tm48 c0.
Proof.
  solve_SOCv2 tm48 (Build_SOC_cert_v2 B F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 127 23).
Qed.






Definition tm51 := Eval compute in (TM_from_str "1LB1RE_1LC0LB_1RD1RF_1RA1LD_1RC0RA_---0RB").

Theorem nonhalt51: ~halts tm51 c0.
Proof.
  solve_SOCv2 tm51 (Build_SOC_cert_v2 D E [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 15 1).
Qed.








Definition tm55 := Eval compute in (TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RD0LE_1RA0RC").

Theorem nonhalt55: ~halts tm55 c0.
Proof.
  solve_SOCv2 tm55 (Build_SOC_cert_v2 F F [0;1;1] [1;0;1] 1%nat [1]%nat [1;1]%nat [0]%nat 127 24).
Qed.


Definition tm56 := Eval compute in (TM_from_str "1RB1RD_1RC1LB_1LA1RF_---1LE_0RC0LE_1RA0RC").

Theorem nonhalt56: ~halts tm56 c0.
Proof.
  solve_SOCv2 tm56 (Build_SOC_cert_v2 B F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 127 23).
Qed.


Definition tm57 := Eval compute in (TM_from_str "1RB0LD_1RC1LB_1LA1RF_---0LE_1LC0LD_1RA0RC").

Theorem nonhalt57: ~halts tm57 c0.
Proof.
  solve_SOCv2 tm57 (Build_SOC_cert_v2 B F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 7 1).
Qed.




Definition tm59 := Eval compute in (TM_from_str "1RB1LA_1LC1RE_0LE0LD_1LB0LD_1RF0RB_1RA---").

Theorem nonhalt59: ~halts tm59 c0.
Proof.
  solve_SOCv2 tm59 (Build_SOC_cert_v2 A E [1;1;1;1;1] [1;0;1;0;1] 1%nat []%nat [0;0]%nat [1;0]%nat 127 27).
Qed.




















Definition tm69 := Eval compute in (TM_from_str "1LB1RD_1RC1RE_1RA1LC_1RB0RA_---1LF_1LA0LF").

Theorem nonhalt69: ~halts tm69 c0.
Proof.
  solve_SOCv2 tm69 (Build_SOC_cert_v2 C D [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 3 1).
Qed.










Definition tm74 := Eval compute in (TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA1RF_1RD0RB_---0RC").

Theorem nonhalt74: ~halts tm74 c0.
Proof.
  solve_SOCv2 tm74 (Build_SOC_cert_v2 A E [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 127 23).
Qed.


Definition tm75 := Eval compute in (TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1LC0LE_1RA0RC").

Theorem nonhalt75: ~halts tm75 c0.
Proof.
  solve_SOCv2 tm75 (Build_SOC_cert_v2 F F [0;1;1] [1;0;1] 1%nat [1]%nat [1;1]%nat [0]%nat 7 2).
Qed.




















Definition tm85 := Eval compute in (TM_from_str "1LB1LB_1RC1LB_1LF1RD_1RE0RC_1RB---_1RA0LF").

Theorem nonhalt85: ~halts tm85 c0.
Proof.
  solve_SOCv2 tm85 (Build_SOC_cert_v2 B D [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 15 1).
Qed.




Definition tm87 := Eval compute in (TM_from_str "1RB1LA_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---").

Theorem nonhalt87: ~halts tm87 c0.
Proof.
  solve_SOCv2 tm87 (Build_SOC_cert_v2 A E [1;1;1;1;1] [1;0;1;0;1] 1%nat []%nat [0;0]%nat [1;0]%nat 3 1).
Qed.


Definition tm88 := Eval compute in (TM_from_str "1RB0RD_1RC1RF_1RD1LC_1LE1RA_0RE1LB_---0LE").

Theorem nonhalt88: ~halts tm88 c0.
Proof.
  solve_SOCv2 tm88 (Build_SOC_cert_v2 C A [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 7 1).
Qed.








Definition tm92 := Eval compute in (TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_0LA0LF_1RE0LF").

Theorem nonhalt92: ~halts tm92 c0.
Proof.
  solve_SOCv2 tm92 (Build_SOC_cert_v2 C A [1;1;1;1;1] [1;0;1;0;1] 1%nat []%nat [0;0]%nat [1;0]%nat 7 3).
Qed.


Definition tm93 := Eval compute in (TM_from_str "1RB0RD_1RC1RE_1RD1LC_1LB1RA_---1LF_0RD0LF").

Theorem nonhalt93: ~halts tm93 c0.
Proof.
  solve_SOCv2 tm93 (Build_SOC_cert_v2 C A [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 7 1).
Qed.


Definition tm94 := Eval compute in (TM_from_str "1LB1RF_0RC0LC_---1LD_1RE1RB_1RA1LE_1RD0RA").

Theorem nonhalt94: ~halts tm94 c0.
Proof.
  solve_SOCv2 tm94 (Build_SOC_cert_v2 E F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 3 1).
Qed.


Definition tm95 := Eval compute in (TM_from_str "1RB1RF_1RC1LB_1LD1RE_1LA0LD_1RA0RC_---0RD").

Theorem nonhalt95: ~halts tm95 c0.
Proof.
  solve_SOCv2 tm95 (Build_SOC_cert_v2 B E [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 7 1).
Qed.
















Definition tm103 := Eval compute in (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RB0RA_---0LF_1LA0LE").

Theorem nonhalt103: ~halts tm103 c0.
Proof.
  solve_SOCv2 tm103 (Build_SOC_cert_v2 C D [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 3 1).
Qed.






Definition tm106 := Eval compute in (TM_from_str "1RB1RD_1RC1LB_1LD1RF_0RE0LE_---1LA_1RA0RC").

Theorem nonhalt106: ~halts tm106 c0.
Proof.
  solve_SOCv2 tm106 (Build_SOC_cert_v2 B F [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 127 23).
Qed.




Definition tm108 := Eval compute in (TM_from_str "1RB0RD_1RC1RE_1RD1LC_1LE1RA_0RF0LF_---1LB").

Theorem nonhalt108: ~halts tm108 c0.
Proof.
  solve_SOCv2 tm108 (Build_SOC_cert_v2 C A [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 7 1).
Qed.






Definition tm111 := Eval compute in (TM_from_str "1RB1LB_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---").

Theorem nonhalt111: ~halts tm111 c0.
Proof.
  solve_SOCv2 tm111 (Build_SOC_cert_v2 E E [0;1;1] [1;0;1] 1%nat [1]%nat [1;1]%nat [0]%nat 15 2).
Qed.


Definition tm112 := Eval compute in (TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LC0LF_1RE0LF").

Theorem nonhalt112: ~halts tm112 c0.
Proof.
  solve_SOCv2 tm112 (Build_SOC_cert_v2 C A [1;1;1] [1;0;1] 1%nat [0]%nat [0;0]%nat [1]%nat 7 1).
Qed.


