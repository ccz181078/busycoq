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



























































































































































































































































































































































































































































































































































































































































































Lemma tm706: halts_at_trans (TM_from_str "1RB0LF_1RC0RD_1LD0RA_0LE0LC_0RB0LA_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm707: halts_at_trans (TM_from_str "1RB1LB_1RC0RD_0LD1RB_0RA1RE_1LF---_1LC0LF") c0 (E,1).
Proof. solve_halt. Time Qed.


Lemma tm709: halts_at_trans (TM_from_str "1RB0LB_1RC0LA_0LD0RE_1RF1LB_1RD---_1LB0RA") c0 (E,1).
Proof. solve_halt. Time Qed.




Lemma tm713: halts_at_trans (TM_from_str "1RB1RF_1LC0LA_---1LD_1LE0LB_1RF1RC_0RA1RA") c0 (C,0).
Proof. solve_halt. Time Qed.


Lemma tm715: halts_at_trans (TM_from_str "1RB---_1RC1LD_1LD0RE_1RF0LE_1RD0LD_0LB0RA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm716: halts_at_trans (TM_from_str "1RB1LA_1RC0RF_0RD---_1LE1RE_0LA0LE_0RE1RE") c0 (C,1).
Proof. solve_halt. Time Qed.

Lemma tm717: halts_at_trans (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1RF1RC_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm718: halts_at_trans (TM_from_str "1RB0LA_0LC1RD_1LB1LA_0RE---_1RF1RE_0RC0LC") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm719: halts_at_trans (TM_from_str "1RB0RF_1LC0RF_0RE0LD_0LC0LB_1RA0LF_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm721: halts_at_trans (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RA1RD_0RF---_0RD1RC") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm722: halts_at_trans (TM_from_str "1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RF_0RC1RA") c0 (E,0).
Proof. solve_halt. Time Qed.

Lemma tm723: halts_at_trans (TM_from_str "1RB1LF_0LC1LE_1LD1LC_1LA0RE_1RC1RD_0LB---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm727: halts_at_trans (TM_from_str "1RB0RE_1LC0LF_---1LD_1RA1LF_1RA1RE_0LA1LB") c0 (C,0).
Proof. solve_halt'' 12 false. Time Qed.

Lemma tm728: halts_at_trans (TM_from_str "1RB0LF_1LC0RF_0RE0LD_1LE---_1LA1RB_1LB0RB") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm729: halts_at_trans (TM_from_str "1RB1LE_1LC1RE_1LD0LC_0RA0LB_0RF---_1RD1LA") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm730: halts_at_trans (TM_from_str "1RB1RF_1LC0LA_---1LD_1LE0LB_1LF1RC_0RA1RA") c0 (C,0).
Proof. solve_halt. Time Qed.

Lemma tm731: halts_at_trans (TM_from_str "1RB0RB_1LC0RC_1LE0RD_0RB1LA_0LA0LF_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm733: halts_at_trans (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LF0RE_1LF0RC_1LA---") c0 (F,1).
Proof. solve_halt' 228 1000000 false 0%N (10^9)%N. Time Qed.

Lemma tm734: halts_at_trans (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA---") c0 (F,1).
Proof. solve_halt' 228 1000000 false 0%N (10^9)%N. Time Qed.

Lemma tm735: halts_at_trans (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LA---") c0 (F,1).
Proof. solve_halt' 228 1000000 false 0%N (10^9)%N. Time Qed.

Lemma tm736: halts_at_trans (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RF0RE_1LF0RC_1LA---") c0 (F,1).
Proof. solve_halt' 228 1000000 false 0%N (10^9)%N. Time Qed.

Lemma tm737: halts_at_trans (TM_from_str "1RB0LB_1LC0RA_---1LD_1RE1RF_1RA0RE_0LA0LF") c0 (C,0).
Proof. solve_halt. Time Qed.

Lemma tm738: halts_at_trans (TM_from_str "1RB0RA_1RC0LC_1LD0RB_---1LE_1RA1RF_0LB0LF") c0 (D,0).
Proof. solve_halt. Time Qed.

Lemma tm739: halts_at_trans (TM_from_str "1RB0RB_1LC1RA_1LA1RD_1LE0LC_0LF0LD_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm741: halts_at_trans (TM_from_str "1RB0RF_1LC---_1RE1LD_1LC0LC_1RD1LF_1RA0RE") c0 (B,1).
Proof. solve_halt. Time Qed.































