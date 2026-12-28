From BusyCoq Require Import RWLAcc62.

Ltac native_check_eq :=
match goal with
| |- _ = ?a => native_cast_no_check (eq_refl a)
end.

Ltac solve_halt' bsz bmaxT use_acc mnc T :=
  eapply (decide_halt_spec _ bsz bmaxT use_acc mnc T);
  native_check_eq.

Ltac solve_halt'' bsz use_acc :=
  match goal with
  | |- halts_at_trans (TM_from_str ?x) c0 _ =>
    idtac x;
    solve_halt' bsz 3200 use_acc 2%N 100000000%N
  end.

Fixpoint get_len(ls:RWL):N :=
match ls with
| (w,_,n)::t => (N.of_nat (List.length w) * n + get_len t)%N
| _ => N0
end.

Definition chk tm bsz use_acc T :=
  match RWL_steps tm bsz 3200 use_acc 2%N T with
  | inr x => inr x
  | inl (c1,c2,l,r) =>
    let '(l0,r0,_,_):=c2 in
    inl (get_len l0 + get_len r0)%N
  end.

Ltac test_bsz bsz use_acc T :=
  match goal with
  | |- halts_at_trans (?x) c0 _ =>
    pose (chk x bsz use_acc T) as v;
    time native_compute in v;
    match goal with
    | _ := ?x : _ |- _ => idtac x
    end;
    clear v
  end.

Ltac test_bszs use_acc T :=
  test_bsz 1%nat use_acc T;
  test_bsz 2 use_acc T;
  test_bsz 3 use_acc T;
  test_bsz 4 use_acc T;
  test_bsz 5 use_acc T;
  test_bsz 6 use_acc T;
  test_bsz 7 use_acc T;
  test_bsz 8 use_acc T.

Fixpoint sel_bsz_0 tm bsz n T cur_bsz cur_sz :=
  match (chk tm bsz true T) with
  | inl x =>
    let (nxt_bsz,nxt_sz) := (if cur_sz <? x then (bsz,x) else (cur_bsz,cur_sz))%N in
    match n with
    | S n0 => sel_bsz_0 tm (S bsz) n0 T nxt_bsz nxt_sz
    | O => cur_bsz
    end
  | inr Unknown =>
    match n with
    | S n0 => sel_bsz_0 tm (S bsz) n0 T cur_bsz cur_sz
    | O => cur_bsz
    end
  | inr _ => bsz
  end.

Definition sel_bsz tm := sel_bsz_0 tm 1%nat 12 (10^4)%N 1 N0.

Ltac solve_halt :=
  match goal with
  | |- halts_at_trans (?tm) c0 _ =>
    solve_halt'' (sel_bsz tm) true
  end.




Lemma tm4: halts_at_trans (TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE---_1LF1RE_1RB0LB") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm6: halts_at_trans (TM_from_str "1RB0RE_1LC1RA_0RF0LD_0RE1LE_1LA0LC_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm9: halts_at_trans (TM_from_str "1RB1RD_1LC1RE_1LD0LB_1RA0LA_0LF0RA_---0LE") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm12: halts_at_trans (TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA1LD_1LD1LF_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm14: halts_at_trans (TM_from_str "1RB0LF_0RC0LD_1LA1RA_1RA1LE_0LA1LD_---0LD") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm16: halts_at_trans (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1LD1LF_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm17: halts_at_trans (TM_from_str "1RB0LF_1RC---_1LD0RC_1LE1LC_0LA1LF_0RB1LC") c0 (B,1).
Proof. solve_halt. Time Qed.




Lemma tm21: halts_at_trans (TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE1LF_0LA1LE_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm22: halts_at_trans (TM_from_str "1RB0RF_1RC1LF_0RD0LC_1LE1RD_1LC0RF_---1RA") c0 (F,0).
Proof. solve_halt. Time Qed.



Lemma tm25: halts_at_trans (TM_from_str "1RB0LC_1RC1RE_1LD1LF_1LA1LD_0RA1RA_---0RB") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm26: halts_at_trans (TM_from_str "1RB0RE_0RC0LC_1RD0RF_0LA0LF_1LF---_0LD0RA") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm27: halts_at_trans (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_0RD1RF") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm28: halts_at_trans (TM_from_str "1RB0RF_0LC---_0RE1LD_1LC0LC_1RD1LF_1RA0RE") c0 (B,1).
Proof. solve_halt. Time Qed.







Lemma tm35: halts_at_trans (TM_from_str "1RB0LA_0RC---_1RD1RC_0RE1LF_1RF1RC_1LD1RA") c0 (B,1).
Proof. solve_halt. Time Qed.



Lemma tm38: halts_at_trans (TM_from_str "1RB1RA_0LC0RC_1LD1RC_1LF1LE_1LA0LD_---0LA") c0 (F,0).
Proof. solve_halt. Time Qed.



Lemma tm41: halts_at_trans (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0RF_1RB0RE_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm47: halts_at_trans (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm48: halts_at_trans (TM_from_str "1RB1RF_0LC0RE_1LD1LC_1LE0LC_0RA1RE_---1RB") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm49: halts_at_trans (TM_from_str "1RB0LB_1RC0RE_1RD0RC_0RE0RF_1LF0LF_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm53: halts_at_trans (TM_from_str "1RB0RF_1RC1LB_1LB1RD_1LE0RC_1RF0LE_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.






Lemma tm59: halts_at_trans (TM_from_str "1RB1RD_1LC1RE_1LD0LB_1RA1RA_0LF0RA_---0LE") c0 (F,0).
Proof. solve_halt. Time Qed.





Lemma tm64: halts_at_trans (TM_from_str "1RB0LF_0LC1RE_1LD1RC_0RB0LD_0RA0RF_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm65: halts_at_trans (TM_from_str "1RB1LA_0RC1RD_0RD0RF_1LE0RB_0LE1LA_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm67: halts_at_trans (TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm68: halts_at_trans (TM_from_str "1RB0RA_1RC1RA_1LD0RF_1RA0LE_1LD0LC_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm71: halts_at_trans (TM_from_str "1RB0RA_1LC1RE_1RA0LD_1LC0LD_0RB0RF_0RD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm73: halts_at_trans (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm75: halts_at_trans (TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0LF1LA_1RA0RC") c0 (A,1).
Proof. solve_halt. Time Qed.





Lemma tm80: halts_at_trans (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE---_0LB0LE_1LA0RD") c0 (D,1).
Proof. solve_halt. Time Qed.












Lemma tm94: halts_at_trans (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA0LE") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm95: halts_at_trans (TM_from_str "1RB1LA_0RC1RD_0RD0RF_1LE0RB_0LE1LA_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm99: halts_at_trans (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm101: halts_at_trans (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0LD_1RB1RF_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm103: halts_at_trans (TM_from_str "1RB1RF_0LC0RE_1LD1LC_1LE0LF_0RA1RE_---1RB") c0 (F,0).
Proof. solve_halt. Time Qed.








Lemma tm112: halts_at_trans (TM_from_str "1RB0RA_0LC0RA_1LA1LD_1LE0LF_0RD1LB_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm114: halts_at_trans (TM_from_str "1RB1LE_1RC1RB_1LD0LF_---0RA_1LF0LC_0LA0RA") c0 (D,0).
Proof. solve_halt. Time Qed.




Lemma tm118: halts_at_trans (TM_from_str "1RB0RB_0RC0LA_1LD1LF_1LE0LB_0LA0LC_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm120: halts_at_trans (TM_from_str "1RB---_0RC0RB_1RD0LF_0RE0RA_1RF1RA_1LC0LF") c0 (A,1).
Proof. solve_halt. Time Qed.




Lemma tm124: halts_at_trans (TM_from_str "1RB1LF_1LC0RD_1LA1LD_1LE0RA_0LB---_1LA0LC") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm125: halts_at_trans (TM_from_str "1RB0RB_1LC0RE_0LA0LD_1LA0LE_0RB1LF_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm129: halts_at_trans (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1RC1LE_0LF0LC_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm130: halts_at_trans (TM_from_str "1RB1LA_0RC0RE_1LD0RA_0LE1LD_1LF0LC_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm131: halts_at_trans (TM_from_str "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm136: halts_at_trans (TM_from_str "1RB0RA_1LC0RD_0LD1LB_1RA0LE_1LC0LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm138: halts_at_trans (TM_from_str "1RB0RC_1LB1RA_1LD1LE_0LE0LF_0RA0LC_---1LA") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm140: halts_at_trans (TM_from_str "1RB0LE_1RC0RF_1RD1LC_1LA0RA_1LA0LE_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm143: halts_at_trans (TM_from_str "1RB0LC_0LC1RD_1RA1LA_1RE---_1LF0RA_1RC0LF") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm144: halts_at_trans (TM_from_str "1RB0LD_1RC1RD_1LA1RF_1RE0LC_0RA---_1RC0RB") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm145: halts_at_trans (TM_from_str "1RB---_1LC1RE_1LD0LB_1LA1LB_1LE0RF_0RD1RB") c0 (A,1).
Proof. solve_halt. Time Qed.


Lemma tm147: halts_at_trans (TM_from_str "1RB0RC_0LA1RF_0RD---_1RE1RA_1LF0LE_0RD0LE") c0 (C,1).
Proof. solve_halt. Time Qed.

Lemma tm148: halts_at_trans (TM_from_str "1RB---_0RC0RB_1RD0LF_0RE0RA_1RF1LE_1LC1LB") c0 (A,1).
Proof. solve_halt. Time Qed.



Lemma tm151: halts_at_trans (TM_from_str "1RB0LA_0RC0RE_0RD1LD_0LD1LA_1RF---_1RC1RA") c0 (E,1).
Proof. solve_halt. Time Qed.


Lemma tm153: halts_at_trans (TM_from_str "1RB---_1LC1RD_0LB0LD_0LE1RE_0RF0LF_1RA0RB") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm154: halts_at_trans (TM_from_str "1RB---_1RC1RB_1LD0RB_1LE0LE_1RD1LF_0LA0LD") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm155: halts_at_trans (TM_from_str "1RB0RF_1RC1LB_1LD0RE_1LE0LD_1RA0LD_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm156: halts_at_trans (TM_from_str "1RB0RE_0RC0LC_1LD1RA_1LE1LD_1RF0RB_---0LC") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm157: halts_at_trans (TM_from_str "1RB1RF_0RC0LC_1LD1RA_0LE0LD_0LF1LD_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm158: halts_at_trans (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RC_0LF0LD_1LB1LA") c0 (A,1).
Proof. solve_halt. Time Qed.


Lemma tm160: halts_at_trans (TM_from_str "1RB1LE_0LC0RD_1LA1LC_1RA1LA_---0LF_1RF0LC") c0 (E,0).
Proof. solve_halt. Time Qed.




Lemma tm165: halts_at_trans (TM_from_str "1RB0RB_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm167: halts_at_trans (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE---_1LA0LF_1LE1LB") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm169: halts_at_trans (TM_from_str "1RB---_1RC0LD_0RD0RF_1LE1LB_0LB0LE_1RC0RA") c0 (A,1).
Proof. solve_halt. Time Qed.


Lemma tm171: halts_at_trans (TM_from_str "1RB1LF_1LC0RE_0LC1LD_1LA0RB_0RB0RD_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm172: halts_at_trans (TM_from_str "1RB0LD_1LC1RD_1LA0LC_1RE1LA_1RB0RF_1RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm173: halts_at_trans (TM_from_str "1RB0RE_1RC0RA_1RD0LF_1RE---_1LF1RB_0LC1LF") c0 (D,1).
Proof. solve_halt. Time Qed.








Lemma tm184: halts_at_trans (TM_from_str "1RB0LD_0RC0RE_1RD1RE_1LA0LD_1RF---_0RA0RF") c0 (E,1).
Proof. solve_halt. Time Qed.





Lemma tm190: halts_at_trans (TM_from_str "1RB1LF_1LC0RB_0RE1LD_0RE---_1LA1RE_1LE0LA") c0 (D,1).
Proof. solve_halt. Time Qed.





Lemma tm195: halts_at_trans (TM_from_str "1RB1RF_1LB1RC_1LD0RB_1RE0LC_---0RF_1RA1RD") c0 (E,0).
Proof. solve_halt. Time Qed.








Lemma tm206: halts_at_trans (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE---_1LF1LE_1RA0LE") c0 (D,1).
Proof. solve_halt. Time Qed.






Lemma tm212: halts_at_trans (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm214: halts_at_trans (TM_from_str "1RB1LE_1RC1RB_1RD0RB_0LA1LD_---1LF_0RB0LD") c0 (E,0).
Proof. solve_halt. Time Qed.

Lemma tm215: halts_at_trans (TM_from_str "1RB---_1LC0RE_0LD1LC_1LA0LB_1RF1LE_0RB0RD") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm216: halts_at_trans (TM_from_str "1RB0RC_1LA0LD_0RB1RD_1LE1RA_---0LF_0LC0LF") c0 (E,0).
Proof. solve_halt. Time Qed.

Lemma tm217: halts_at_trans (TM_from_str "1RB1LF_1RC0RD_1LD1LC_1LA0RE_0RB1RD_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm221: halts_at_trans (TM_from_str "1RB1RB_0LC---_0LE0RD_1RC0RA_0LF1LE_1LD0LD") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm222: halts_at_trans (TM_from_str "1RB0RE_0RC0RD_1RD0LD_1LC0LE_1LB1RF_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm223: halts_at_trans (TM_from_str "1RB0RB_0LC1RA_1LA1RD_1LE0LC_1LF0LD_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm227: halts_at_trans (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LF_1LA---_1RB1RC") c0 (E,1).
Proof. solve_halt. Time Qed.









Lemma tm237: halts_at_trans (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0RC_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm239: halts_at_trans (TM_from_str "1RB0LF_1LC0RC_1RD1LC_---1RE_0RA1RA_0RE1LF") c0 (D,0).
Proof. solve_halt. Time Qed.

Lemma tm240: halts_at_trans (TM_from_str "1RB0RB_1LC1RA_1LE0RD_1LF0LC_1LD1LB_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm245: halts_at_trans (TM_from_str "1RB0LB_1LC0RF_0LC0LD_0LE1LC_1RF---_1RA1RE") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm246: halts_at_trans (TM_from_str "1RB0LD_1LC1RD_1LA0LC_1RE0RF_1RB0RA_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm247: halts_at_trans (TM_from_str "1RB---_0RC1RF_1LD1LD_0LE1LE_1RF0LD_0RB0RA") c0 (A,1).
Proof. solve_halt. Time Qed.




Lemma tm252: halts_at_trans (TM_from_str "1RB0RB_0LC1RF_1RD0LB_0RE---_1LA1RC_1LC0RA") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm255: halts_at_trans (TM_from_str "1RB---_1RC0LF_1RD0RB_0RE0LE_1RF0RA_1LB0LF") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm256: halts_at_trans (TM_from_str "1RB1LE_0LC1RF_1LA0RD_1RC0RD_1RA0LE_---1RE") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm257: halts_at_trans (TM_from_str "1RB0RA_1LC0LE_1RA1LD_1LE1LF_0LC0RC_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm258: halts_at_trans (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA---_1RA1RD") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm259: halts_at_trans (TM_from_str "1RB0LD_1LC0RA_---1LA_1RA1LE_1RF0LF_1RF1LB") c0 (C,0).
Proof. solve_halt'' 14 false. Time Qed.






Lemma tm265: halts_at_trans (TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm270: halts_at_trans (TM_from_str "1RB1RA_0LC0LE_---1RD_1LE0LB_0LF0RF_1RA1LD") c0 (C,0).
Proof. solve_halt. Time Qed.

Lemma tm271: halts_at_trans (TM_from_str "1RB0LC_0RC1RA_1LD0RA_0LE0RB_---1LF_0LA1LF") c0 (E,0).
Proof. solve_halt. Time Qed.


Lemma tm273: halts_at_trans (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE0RB_0LE0LF_0LA1LE") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm274: halts_at_trans (TM_from_str "1RB0RA_1LC0RE_1LA1LD_0LB---_1LD1RF_0RE0RA") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm276: halts_at_trans (TM_from_str "1RB0LE_0RC---_1RD0LA_1RE1RA_1LC1RF_1RE0RD") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm277: halts_at_trans (TM_from_str "1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD") c0 (C,1).
Proof. solve_halt. Time Qed.



Lemma tm281: halts_at_trans (TM_from_str "1RB0LA_1RC1LA_0LD1RF_1RE0RD_1LB0RD_---1RA") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm282: halts_at_trans (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RF_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm283: halts_at_trans (TM_from_str "1RB---_0LC1LB_1LE1LD_1LB1LA_1RF0RF_0LD0RE") c0 (A,1).
Proof. solve_halt. Time Qed.



Lemma tm286: halts_at_trans (TM_from_str "1RB0LE_0RC0RB_0LD1RB_1LA1LF_0LD0RF_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm291: halts_at_trans (TM_from_str "1RB0RD_1LC0LF_0RE0LD_1LC1LA_0RA1RE_---0LB") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm292: halts_at_trans (TM_from_str "1RB0LE_0RC1RF_0LD0RA_1LA1LC_0LC---_1RF0LC") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm293: halts_at_trans (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_0LF---_0LA1LA") c0 (E,1).
Proof. solve_halt. Time Qed.


Lemma tm295: halts_at_trans (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE") c0 (A,1).
Proof. solve_halt. Time Qed.




Lemma tm301: halts_at_trans (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1LE1LF_1RA0LC_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm303: halts_at_trans (TM_from_str "1RB1LB_1LC0RF_1RE0LD_1LE---_1LA0LE_0RA0RB") c0 (D,1).
Proof. solve_halt. Time Qed.





Lemma tm308: halts_at_trans (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA---_1RA1RC") c0 (E,1).
Proof. solve_halt. Time Qed.


Lemma tm311: halts_at_trans (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1RF1RC_1RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm312: halts_at_trans (TM_from_str "1RB0RC_1RC1RF_0LD0RE_1LB1LD_0LA1RA_---0LA") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm315: halts_at_trans (TM_from_str "1RB0RA_1LC0LC_0LD0RD_1RA1LE_1LC1LF_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm317: halts_at_trans (TM_from_str "1RB0LE_1LC1RF_0RA0LD_1LC0LD_1RF---_0RA0RE") c0 (E,1).
Proof. solve_halt. Time Qed.



Lemma tm320: halts_at_trans (TM_from_str "1RB0RF_1LC0RC_1RA1LD_1RB1LE_1LD0LE_---0RE") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm322: halts_at_trans (TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RA0RE_1RF---_0RC0RF") c0 (E,1).
Proof. solve_halt. Time Qed.


Lemma tm324: halts_at_trans (TM_from_str "1RB0RB_1LC0LE_0RD0LB_0RA1RD_1LF1LF_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm328: halts_at_trans (TM_from_str "1RB0LE_1RC0RE_0RD0RA_1LE1RE_0LA0RF_1LE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm330: halts_at_trans (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA---_1LB1RA") c0 (E,1).
Proof. solve_halt. Time Qed.




Lemma tm334: halts_at_trans (TM_from_str "1RB0LD_0RC0LC_1LD0RA_1LE1LF_0LA1LC_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm335: halts_at_trans (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RA1LF_1LB0LA_1LE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm337: halts_at_trans (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA0LA_0RC---_1LA1RE") c0 (E,1).
Proof. solve_halt. Time Qed.



Lemma tm340: halts_at_trans (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1RE0RB_1RF---_0RD0RA") c0 (E,1).
Proof. solve_halt. Time Qed.





































































































































































































































































































































































































































