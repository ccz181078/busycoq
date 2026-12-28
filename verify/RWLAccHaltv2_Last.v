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
  | inr x => bsz
  end.

Definition sel_bsz tm := sel_bsz_0 tm 1%nat 6 (10^4)%N 1 N0.

Ltac solve_halt :=
  match goal with
  | |- halts_at_trans (?tm) c0 _ =>
    solve_halt'' (sel_bsz tm) true
  end.

Lemma tm182: halts_at_trans (TM_from_str "1RB0RD_0LC1LB_1RF1LD_0RE0RB_1LF1RA_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm183: halts_at_trans (TM_from_str "1RB1RF_1LC1LF_1RD1LC_---0RE_1RD1LA_1RA0LB") c0 (D,0).
Proof. solve_halt. Time Qed.

Lemma tm184: halts_at_trans (TM_from_str "1RB1RF_1LC1LF_1RD1LC_---0RE_0RC1LA_1RA0LB") c0 (D,0).
Proof. solve_halt. Time Qed.

Lemma tm185: halts_at_trans (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LC0LB_1LF0LC_1RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm186: halts_at_trans (TM_from_str "1RB0LE_1LC1RB_---1LD_1RE0LF_0RD1LB_0LD1LA") c0 (C,0).
Proof. solve_halt'' 8 false. Time Qed.

Lemma tm187: halts_at_trans (TM_from_str "1RB1LD_1LC0RE_---0LD_1LA0LE_0RF1RE_1LB1RF") c0 (C,0).
Proof. solve_halt. Time Qed.

Lemma tm188: halts_at_trans (TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0LA_1RC1LF_0LC0LB") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm189: halts_at_trans (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LA0RE_1LD---_0RA0RD") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm190: halts_at_trans (TM_from_str "1RB0RD_1LC1LF_1RD1RA_1LE0RA_1LB---_0LD1LD") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm191: halts_at_trans (TM_from_str "1RB1RF_0LC0RA_1LD1LB_1LE1LB_1RA---_0RB1RE") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm193: halts_at_trans (TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LF1LE_0LA1RB_---1LE") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm194: halts_at_trans (TM_from_str "1RB0LD_1RC0RF_1LD0RB_1RE0LC_1RA0LE_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm196: halts_at_trans (TM_from_str "1RB1RD_1LC0RA_1RD0LB_1RE0LD_1RA0RF_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm199: halts_at_trans (TM_from_str "1RB---_1RC0LF_0RD0RB_0RE0RF_1LF0RA_1LB0LE") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm200: halts_at_trans (TM_from_str "1RB0LE_1RC0LB_1RD1RC_1RE0RF_1LA0RD_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm201: halts_at_trans (TM_from_str "1RB0RF_1RC0RB_1LD0RA_0LE0LC_1LB0RC_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm203: halts_at_trans (TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE0LA_1RA0LF_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm204: halts_at_trans (TM_from_str "1RB0LA_1RC0RF_1RD1RA_1LE0RC_1LC0LD_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm216: halts_at_trans (TM_from_str "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm217: halts_at_trans (TM_from_str "1RB0RA_1LC0RE_0LD0LB_1LA0RB_1RA0RF_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm218: halts_at_trans (TM_from_str "1RB0LE_1RC0LA_1RD1RA_1LB1RF_0RD1LB_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm220: halts_at_trans (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE---_1LA0LD_1LA1LD") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm223: halts_at_trans (TM_from_str "1RB---_1RC0RA_1LD0RB_1LE0LC_0RE1RF_1RA0LF") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm224: halts_at_trans (TM_from_str "1RB0LE_0RC0RA_1RD0LA_1LA0LD_1LD0LF_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm225: halts_at_trans (TM_from_str "1RB1RF_1RC0LD_1LB0RE_1LB0LC_1RF---_0RA1RE") c0 (E,1).
Proof. solve_halt'' 2 true. Time Qed.
