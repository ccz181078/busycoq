
From BusyCoq Require Import Individual62.
From BusyCoq Require Import SOCv1.
Require Import ZArith.
Require Import String.

Open Scope list.

Module SOC5x2.








End SOC5x2.






Definition tm2 := Eval compute in (TM_from_str "1RB0LF_1RC0RE_1RD---_1RE1LE_1LF1RB_0LB0LA").

Theorem nonhalt2: ~halts tm2 c0.
Proof.
  solve_SOCv1 tm2 (Build_SOC_cert_v1 B E [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 2047 545).
Qed.








Definition tm6 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_0RB---").

Theorem nonhalt6: ~halts tm6 c0.
Proof.
  solve_SOCv1 tm6 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 255 72).
Qed.










Definition tm11 := Eval compute in (TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_1RC0LF_1RA0RC").

Theorem nonhalt11: ~halts tm11 c0.
Proof.
  solve_SOCv1 tm11 (Build_SOC_cert_v1 F C [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 255 74).
Qed.


Definition tm12 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_1RB---").

Theorem nonhalt12: ~halts tm12 c0.
Proof.
  solve_SOCv1 tm12 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 7 2).
Qed.








Definition tm16 := Eval compute in (TM_from_str "1LB1RD_1RC1RE_1RA1LC_1RB0RA_---1LF_0LD0LF").

Theorem nonhalt16: ~halts tm16 c0.
Proof.
  solve_SOCv1 tm16 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.






Definition tm19 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1LD1RE_---1RF_1RA0RA").

Theorem nonhalt19: ~halts tm19 c0.
Proof.
  solve_SOCv1 tm19 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.












Definition tm25 := Eval compute in (TM_from_str "1RB1RF_1RC1LB_1LD1RE_1LB0LD_0LA0RC_1RA---").

Theorem nonhalt25: ~halts tm25 c0.
Proof.
  solve_SOCv1 tm25 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.


Definition tm26 := Eval compute in (TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1LB0LE").

Theorem nonhalt26: ~halts tm26 c0.
Proof.
  solve_SOCv1 tm26 (Build_SOC_cert_v1 A D [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 7 3).
Qed.


Definition tm27 := Eval compute in (TM_from_str "1LB1LB_1RC1LB_1LF1RD_1RE0RC_1RB---_1LA0LF").

Theorem nonhalt27: ~halts tm27 c0.
Proof.
  solve_SOCv1 tm27 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.








Definition tm31 := Eval compute in (TM_from_str "1LB1RD_1LC0LB_1RA1LC_1RE0RA_0LE1RF_1RC---").

Theorem nonhalt31: ~halts tm31 c0.
Proof.
  solve_SOCv1 tm31 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.


Definition tm32 := Eval compute in (TM_from_str "1LB1RD_1LC0LB_1RA1LC_0LE0RA_1RC1RF_1RE---").

Theorem nonhalt32: ~halts tm32 c0.
Proof.
  solve_SOCv1 tm32 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.


Definition tm33 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0LF_---0LE").

Theorem nonhalt33: ~halts tm33 c0.
Proof.
  solve_SOCv1 tm33 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.








Definition tm37 := Eval compute in (TM_from_str "1RB1RF_1RC1LB_1LD1RE_1LB0LD_1RA0LA_0RC---").

Theorem nonhalt37: ~halts tm37 c0.
Proof.
  solve_SOCv1 tm37 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.














Definition tm44 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE1RF_1LD1LA_---1RA").

Theorem nonhalt44: ~halts tm44 c0.
Proof.
  solve_SOCv1 tm44 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.




Definition tm46 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE1RF_1RA0LD_0RA---").

Theorem nonhalt46: ~halts tm46 c0.
Proof.
  solve_SOCv1 tm46 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.














Definition tm53 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_1LB---").

Theorem nonhalt53: ~halts tm53 c0.
Proof.
  solve_SOCv1 tm53 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 2047 545).
Qed.
























Definition tm65 := Eval compute in (TM_from_str "1RB1LA_1LC1RE_1LA0LD_0LB0LC_1RF0RB_1RA---").

Theorem nonhalt65: ~halts tm65 c0.
Proof.
  solve_SOCv1 tm65 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 7 2).
Qed.






Definition tm68 := Eval compute in (TM_from_str "1RB1LB_1LC1RE_0LE0LD_0LB0LC_1RF0RB_1RA---").

Theorem nonhalt68: ~halts tm68 c0.
Proof.
  solve_SOCv1 tm68 (Build_SOC_cert_v1 E B [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 7 2).
Qed.






Definition tm71 := Eval compute in (TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_0LD0LE").

Theorem nonhalt71: ~halts tm71 c0.
Proof.
  solve_SOCv1 tm71 (Build_SOC_cert_v1 A D [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 15 3).
Qed.














Definition tm78 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE1RF_0LD1LA_1RA---").

Theorem nonhalt78: ~halts tm78 c0.
Proof.
  solve_SOCv1 tm78 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.








Definition tm82 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_0RD---").

Theorem nonhalt82: ~halts tm82 c0.
Proof.
  solve_SOCv1 tm82 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 127 8).
Qed.








Definition tm86 := Eval compute in (TM_from_str "1LB1RF_0LC0LB_1LD0RC_1RE---_1RA1LE_1RD0RA").

Theorem nonhalt86: ~halts tm86 c0.
Proof.
  solve_SOCv1 tm86 (Build_SOC_cert_v1 E A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.








Definition tm90 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_1LB---").

Theorem nonhalt90: ~halts tm90 c0.
Proof.
  solve_SOCv1 tm90 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 255 73).
Qed.




Definition tm92 := Eval compute in (TM_from_str "1LB---_1RC0RD_1RE1RA_1LF1RB_1RD1LD_0LB0LF").

Theorem nonhalt92: ~halts tm92 c0.
Proof.
  solve_SOCv1 tm92 (Build_SOC_cert_v1 B D [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 15 3).
Qed.


Definition tm93 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0LF_---1LE").

Theorem nonhalt93: ~halts tm93 c0.
Proof.
  solve_SOCv1 tm93 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.








Definition tm97 := Eval compute in (TM_from_str "1LB0LF_1RC1LB_1LA1RD_1RE0RC_1RB---_0LC0LA").

Theorem nonhalt97: ~halts tm97 c0.
Proof.
  solve_SOCv1 tm97 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 63 20).
Qed.






















Definition tm108 := Eval compute in (TM_from_str "1RB1RD_1RC1LB_1LA1RF_---1LE_1LB0LE_1RA0RC").

Theorem nonhalt108: ~halts tm108 c0.
Proof.
  solve_SOCv1 tm108 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.










Definition tm113 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE1RF_1RA1LD_---0RA").

Theorem nonhalt113: ~halts tm113 c0.
Proof.
  solve_SOCv1 tm113 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.


Definition tm114 := Eval compute in (TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LF0LE_1RF0RD").

Theorem nonhalt114: ~halts tm114 c0.
Proof.
  solve_SOCv1 tm114 (Build_SOC_cert_v1 F D [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 255 73).
Qed.












Definition tm120 := Eval compute in (TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA1RF_1RD0RB_---1LA").

Theorem nonhalt120: ~halts tm120 c0.
Proof.
  solve_SOCv1 tm120 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.


Definition tm121 := Eval compute in (TM_from_str "1RB---_1RC1LB_1LD1RE_1LB0LD_1RF0RC_0LF1RA").

Theorem nonhalt121: ~halts tm121 c0.
Proof.
  solve_SOCv1 tm121 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.




Definition tm123 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_1LD---").

Theorem nonhalt123: ~halts tm123 c0.
Proof.
  solve_SOCv1 tm123 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.












Definition tm129 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE1RF_1RA1LD_---1LA").

Theorem nonhalt129: ~halts tm129 c0.
Proof.
  solve_SOCv1 tm129 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.




Definition tm131 := Eval compute in (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RB0RA_---0LF_1LC0LE").

Theorem nonhalt131: ~halts tm131 c0.
Proof.
  solve_SOCv1 tm131 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.








Definition tm135 := Eval compute in (TM_from_str "1LB0LA_1RC1RF_1RD1LC_1LA1RE_1RB0RD_---1LC").

Theorem nonhalt135: ~halts tm135 c0.
Proof.
  solve_SOCv1 tm135 (Build_SOC_cert_v1 C D [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.




















Definition tm145 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LD1RE_1RF---_1RA1LA").

Theorem nonhalt145: ~halts tm145 c0.
Proof.
  solve_SOCv1 tm145 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.










Definition tm150 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1LF_---1LE").

Theorem nonhalt150: ~halts tm150 c0.
Proof.
  solve_SOCv1 tm150 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.


Definition tm151 := Eval compute in (TM_from_str "1RB1RF_1RC1LB_1LD1RE_1LB0LD_1RA1LA_---0RC").

Theorem nonhalt151: ~halts tm151 c0.
Proof.
  solve_SOCv1 tm151 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.




Definition tm153 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_0RA---").

Theorem nonhalt153: ~halts tm153 c0.
Proof.
  solve_SOCv1 tm153 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.


Definition tm154 := Eval compute in (TM_from_str "1LB0RD_1RC1RF_1RD1LC_1LE1RA_1LC0LE_---1RB").

Theorem nonhalt154: ~halts tm154 c0.
Proof.
  solve_SOCv1 tm154 (Build_SOC_cert_v1 C D [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.


Definition tm155 := Eval compute in (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RB0RA_---0LF_0LD0LE").

Theorem nonhalt155: ~halts tm155 c0.
Proof.
  solve_SOCv1 tm155 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.




Definition tm157 := Eval compute in (TM_from_str "1LB0LF_1RC1LB_1LA1RD_1RE0RC_1RB---_1RB0LA").

Theorem nonhalt157: ~halts tm157 c0.
Proof.
  solve_SOCv1 tm157 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 127 8).
Qed.










Definition tm162 := Eval compute in (TM_from_str "1RB1RC_1LA0LB_1RD1LC_1LB1RE_1RF0RD_1RC---").

Theorem nonhalt162: ~halts tm162 c0.
Proof.
  solve_SOCv1 tm162 (Build_SOC_cert_v1 C D [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.








Definition tm166 := Eval compute in (TM_from_str "1LB0RD_1RC1RB_1RD1LC_1LE1RA_1LC0LF_---0LE").

Theorem nonhalt166: ~halts tm166 c0.
Proof.
  solve_SOCv1 tm166 (Build_SOC_cert_v1 C D [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.


Definition tm167 := Eval compute in (TM_from_str "1RB1RF_1RC1LB_1LD1RE_1LA0LD_1RA0RC_---1LB").

Theorem nonhalt167: ~halts tm167 c0.
Proof.
  solve_SOCv1 tm167 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 7 2).
Qed.


Definition tm168 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_0RE---").

Theorem nonhalt168: ~halts tm168 c0.
Proof.
  solve_SOCv1 tm168 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 15 6).
Qed.




Definition tm170 := Eval compute in (TM_from_str "1RB1LA_1LC1RE_1LA0LD_1RA0LC_1RF0RB_1RA---").

Theorem nonhalt170: ~halts tm170 c0.
Proof.
  solve_SOCv1 tm170 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 63 24).
Qed.


Definition tm171 := Eval compute in (TM_from_str "1LB0LA_1RC0RF_1RD1LC_1LA1RE_1RB0RD_---1LB").

Theorem nonhalt171: ~halts tm171 c0.
Proof.
  solve_SOCv1 tm171 (Build_SOC_cert_v1 C D [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.


















Definition tm180 := Eval compute in (TM_from_str "1LB1RD_1LC0LB_1RA1LC_1RE1LE_1RC1RF_---0RA").

Theorem nonhalt180: ~halts tm180 c0.
Proof.
  solve_SOCv1 tm180 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.








Definition tm184 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_0RE---").

Theorem nonhalt184: ~halts tm184 c0.
Proof.
  solve_SOCv1 tm184 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 2047 545).
Qed.




Definition tm186 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_1RC---").

Theorem nonhalt186: ~halts tm186 c0.
Proof.
  solve_SOCv1 tm186 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 255 72).
Qed.












Definition tm192 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_0RC---").

Theorem nonhalt192: ~halts tm192 c0.
Proof.
  solve_SOCv1 tm192 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 63 20).
Qed.






Definition tm195 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE1RF_1RA0LD_1LA---").

Theorem nonhalt195: ~halts tm195 c0.
Proof.
  solve_SOCv1 tm195 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.


Definition tm196 := Eval compute in (TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_0LC0LD_1RA0RC").

Theorem nonhalt196: ~halts tm196 c0.
Proof.
  solve_SOCv1 tm196 (Build_SOC_cert_v1 F C [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 15 4).
Qed.








Definition tm200 := Eval compute in (TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1LC0LD_1RA0RC").

Theorem nonhalt200: ~halts tm200 c0.
Proof.
  solve_SOCv1 tm200 (Build_SOC_cert_v1 F C [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 15 5).
Qed.


Definition tm201 := Eval compute in (TM_from_str "1RB1RA_1RC1LB_1LD1RF_1LB0LE_---0LD_1LA0RC").

Theorem nonhalt201: ~halts tm201 c0.
Proof.
  solve_SOCv1 tm201 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.






Definition tm204 := Eval compute in (TM_from_str "1RB1LD_1LC1RE_0LD0LC_1RE0RA_1RF0LD_1RA---").

Theorem nonhalt204: ~halts tm204 c0.
Proof.
  solve_SOCv1 tm204 (Build_SOC_cert_v1 D B [0;0;1] [1;0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.


Definition tm205 := Eval compute in (TM_from_str "1RB1RF_1RC1LB_1LD1RE_1LB0LD_1LA0RC_---1RA").

Theorem nonhalt205: ~halts tm205 c0.
Proof.
  solve_SOCv1 tm205 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.




Definition tm207 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_1RC---").

Theorem nonhalt207: ~halts tm207 c0.
Proof.
  solve_SOCv1 tm207 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 255 73).
Qed.














Definition tm214 := Eval compute in (TM_from_str "1RB0LD_1RC1LB_1LA1RF_---0LE_1LB0LD_1RA0RC").

Theorem nonhalt214: ~halts tm214 c0.
Proof.
  solve_SOCv1 tm214 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.














Definition tm221 := Eval compute in (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1LD1RE_---1RF_1RA1LA").

Theorem nonhalt221: ~halts tm221 c0.
Proof.
  solve_SOCv1 tm221 (Build_SOC_cert_v1 C A [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.




Definition tm223 := Eval compute in (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RC_1RF---_1RD1LD").

Theorem nonhalt223: ~halts tm223 c0.
Proof.
  solve_SOCv1 tm223 (Build_SOC_cert_v1 C D [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 12).
Qed.


Definition tm224 := Eval compute in (TM_from_str "1LB1RD_1LC0LB_1RA1LC_1RE0LE_1RC1RF_0RA---").

Theorem nonhalt224: ~halts tm224 c0.
Proof.
  solve_SOCv1 tm224 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.






Definition tm227 := Eval compute in (TM_from_str "1LB0LF_1RC1LB_1LA1RD_1RE0RC_1RB---_0RE0LA").

Theorem nonhalt227: ~halts tm227 c0.
Proof.
  solve_SOCv1 tm227 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 15 6).
Qed.






Definition tm230 := Eval compute in (TM_from_str "1LB0LF_1RC1LB_1LA1RD_1RE0RC_1RB---_0RC0LA").

Theorem nonhalt230: ~halts tm230 c0.
Proof.
  solve_SOCv1 tm230 (Build_SOC_cert_v1 B C [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 15 2).
Qed.


Definition tm231 := Eval compute in (TM_from_str "1RB0RD_1RC---_1RD0LF_1LE1RA_0LF0LE_1RF0RD").

Theorem nonhalt231: ~halts tm231 c0.
Proof.
  solve_SOCv1 tm231 (Build_SOC_cert_v1 F D [0;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 255 72).
Qed.


Definition tm232 := Eval compute in (TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1LB0LD_1RA0RC").

Theorem nonhalt232: ~halts tm232 c0.
Proof.
  solve_SOCv1 tm232 (Build_SOC_cert_v1 F C [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 2047 546).
Qed.




Definition tm234 := Eval compute in (TM_from_str "1RB1LA_1LC1RF_1LA0LD_0LE0LC_1RA---_1RE0RB").

Theorem nonhalt234: ~halts tm234 c0.
Proof.
  solve_SOCv1 tm234 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 255 73).
Qed.














Definition tm241 := Eval compute in (TM_from_str "1LB---_1RC0RA_1RD1LC_1LF1RE_1RB0RD_0LB0LF").

Theorem nonhalt241: ~halts tm241 c0.
Proof.
  solve_SOCv1 tm241 (Build_SOC_cert_v1 C D [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.




Definition tm243 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_0LA---").

Theorem nonhalt243: ~halts tm243 c0.
Proof.
  solve_SOCv1 tm243 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.












Definition tm249 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_0LD---").

Theorem nonhalt249: ~halts tm249 c0.
Proof.
  solve_SOCv1 tm249 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 10).
Qed.














Definition tm256 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_1RE---").

Theorem nonhalt256: ~halts tm256 c0.
Proof.
  solve_SOCv1 tm256 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 15 2).
Qed.








Definition tm260 := Eval compute in (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_1RA---").

Theorem nonhalt260: ~halts tm260 c0.
Proof.
  solve_SOCv1 tm260 (Build_SOC_cert_v1 A B [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 2).
Qed.




Definition tm262 := Eval compute in (TM_from_str "1LB1RD_1LC0LB_1RA1LC_1RE0RA_1LE1RF_---1RC").

Theorem nonhalt262: ~halts tm262 c0.
Proof.
  solve_SOCv1 tm262 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.


















Definition tm271 := Eval compute in (TM_from_str "1LB1RD_1RC1RE_1RA1LC_1RB0RA_---1LF_1LC0LF").

Theorem nonhalt271: ~halts tm271 c0.
Proof.
  solve_SOCv1 tm271 (Build_SOC_cert_v1 C A [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.








Definition tm275 := Eval compute in (TM_from_str "1LB---_1RC0RD_1RE1RA_1LF1RB_1RD1LE_1LE0LF").

Theorem nonhalt275: ~halts tm275 c0.
Proof.
  solve_SOCv1 tm275 (Build_SOC_cert_v1 E D [1;1] [0;1] 0%nat [0]%nat [0;0]%nat [1]%nat []%nat [1;1]%nat [0]%nat 15 2).
Qed.












Definition tm281 := Eval compute in (TM_from_str "1RB1LB_1LC1RE_0LE0LD_1LC0LC_1RF0RB_1RA---").

Theorem nonhalt281: ~halts tm281 c0.
Proof.
  solve_SOCv1 tm281 (Build_SOC_cert_v1 E B [0;1] [0;1] 0%nat [1]%nat [1;1]%nat [0]%nat []%nat [1;1]%nat [0]%nat 31 11).
Qed.




