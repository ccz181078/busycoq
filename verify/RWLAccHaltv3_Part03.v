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




















































































































































































































































































































































































































































































































































































































































Lemma tm663: halts_at_trans (TM_from_str "1RB1LE_1RC0RF_1LD0LE_---1LA_0LB1LC_1RB1RF") c0 (D,0).
Proof. solve_halt' 6 3200 false 0%N (10^9)%N. Time Qed.

Lemma tm664: halts_at_trans (TM_from_str "1RB0LE_0LC0RE_1LA0RD_1LB0RB_0RD1LF_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm665: halts_at_trans (TM_from_str "1RB0LE_1RC0RE_0LD1LB_1LA1RD_1RF0LC_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm666: halts_at_trans (TM_from_str "1RB1LC_1RC1RE_1LA0LD_0RD0LA_0RF0RE_1RA---") c0 (F,1).
Proof. solve_halt' 40 10000 true 0%N (10^8)%N. Time Qed.

Lemma tm667: halts_at_trans (TM_from_str "1RB1RA_1LC0RA_0LE1LD_0LB1LC_1LF0LD_1LA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm670: halts_at_trans (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1RD_0LC0LA_0RA1RF") c0 (B,1).
Proof. solve_halt. Time Qed.


Lemma tm672: halts_at_trans (TM_from_str "1RB0LE_0RC1RB_1RD0RA_1LA---_1LF1RE_0LA0LC") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm673: halts_at_trans (TM_from_str "1RB1RC_1LA1RF_---0RD_1LE0RB_1LE0LF_1RA0LF") c0 (C,0).
Proof. solve_halt' 228 1000000 false 0%N (10^9)%N. Time Qed.

Lemma tm674: halts_at_trans (TM_from_str "1RB---_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm675: halts_at_trans (TM_from_str "1RB0LD_1RC0RE_1RD---_1LE1RF_1LC0LF_1LA0RA") c0 (C,1).
Proof. solve_halt. Time Qed.

Lemma tm676: halts_at_trans (TM_from_str "1RB1LE_0RC1RB_1RD1RF_0LA0LB_1LA0LD_---1RA") c0 (F,0).
Proof. solve_halt'' 7 false. Time Qed.



Lemma tm679: halts_at_trans (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_1LC0LF_1LA0LA") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm681: halts_at_trans (TM_from_str "1RB0LA_0RC0RD_1LC1LA_---1RE_0RB1RF_1RA1RE") c0 (D,0).
Proof. solve_halt. Time Qed.

Lemma tm682: halts_at_trans (TM_from_str "1RB0LD_0LC0RF_1LE0RD_1LB---_1LA0LD_0RB0RA") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm683: halts_at_trans (TM_from_str "1RB1LE_1RC0RF_1LD1RD_1RC1RA_0LB0LA_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm684: halts_at_trans (TM_from_str "1RB0LE_0RC0RD_1LD0RF_0LA---_1LA0RC_1RA1RB") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm685: halts_at_trans (TM_from_str "1RB0RF_1LC1RC_1RB1RD_1RA1LE_0LA0LD_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm686: halts_at_trans (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1RE---_1LA1LE_0RA1RB") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm687: halts_at_trans (TM_from_str "1RB0LA_1RC1RD_1LB1RA_---0RE_1LF0RC_1LA---") c0 (D,0).
Proof. solve_halt' 228 1000000 false 0%N (10^9)%N. Time Qed.

Lemma tm689: halts_at_trans (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm690: halts_at_trans (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm691: halts_at_trans (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE---_0RA1RF_1RE0RF") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm692: halts_at_trans (TM_from_str "1RB0LF_1RC0RF_1LD0RF_0RA0LE_0LD0LC_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm693: halts_at_trans (TM_from_str "1RB0LC_1LC1LF_0RD0LB_1LB1RE_0RD1RD_---1LA") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm694: halts_at_trans (TM_from_str "1RB1LF_1LC0RE_1RC0LD_1LA1LD_1RA1LA_---0LC") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm695: halts_at_trans (TM_from_str "1RB---_1LB1RC_1RD0LC_0RE0RF_1RF1RA_0RB0LF") c0 (A,1).
Proof. solve_halt. Time Qed.



Lemma tm699: halts_at_trans (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm700: halts_at_trans (TM_from_str "1RB0LC_1LA1RE_0LD0LB_1LB1LE_1LF0RB_---1LB") c0 (F,0).
Proof. solve_halt'' 14 false. Time Qed.

Lemma tm701: halts_at_trans (TM_from_str "1RB1LC_1RC---_1LD0RC_1LE1LD_0LF1LA_1RB0LA") c0 (B,1).
Proof. solve_halt'' 23 false. Time Qed.

Lemma tm702: halts_at_trans (TM_from_str "1RB1RF_1LC0RD_0LD0LC_1RE1LC_0RB1RA_0LB---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm705: halts_at_trans (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA0LE_0LF1LA_0RA0LB") c0 (C,0).
Proof. solve_halt. Time Qed.


































































