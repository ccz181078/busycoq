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































































































































































































































































































































































































































































































































































































































































































































Lemma tm743: halts_at_trans (TM_from_str "1RB1RF_1RC0RB_1RD0LD_1LE0RC_---1LA_0LC0LF") c0 (E,0).
Proof. solve_halt. Time Qed.

Lemma tm744: halts_at_trans (TM_from_str "1RB0RA_0LC1RE_1LD1RC_---1LE_0LF0LA_1RF1LC") c0 (D,0).
Proof. solve_halt. Time Qed.


Lemma tm746: halts_at_trans (TM_from_str "1RB1RF_1RC0LE_0RD0RB_1RE1RA_1LB0LC_0RB---") c0 (F,1).
Proof. solve_halt'' 24 false. Time Qed.


Lemma tm750: halts_at_trans (TM_from_str "1RB0LC_1RC0LD_1LD1RB_---0RE_1RA1LF_0LE0LA") c0 (D,0).
Proof. solve_halt'' 12 false. Time Qed.

Lemma tm754: halts_at_trans (TM_from_str "1RB0RE_1LC1RC_0RE0LD_1LC0LD_1RA1RF_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm756: halts_at_trans (TM_from_str "1RB1LD_1RC0LE_1LC0LA_0LB1RE_1LF0RA_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm761: halts_at_trans (TM_from_str "1RB0LE_1LB0LC_1RA1LD_0LA1RE_1LF0RC_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm765: halts_at_trans (TM_from_str "1RB---_0RC1LF_1LD0RF_1RD0RE_1LC1RB_1RA0LE") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm770: halts_at_trans (TM_from_str "1RB0RC_1LC0RE_1RE0LD_0LB---_0RA1LF_0LF1LA") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm771: halts_at_trans (TM_from_str "1RB0LE_0RC0RA_0LD0RE_1LA0LB_1LD0RF_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

















