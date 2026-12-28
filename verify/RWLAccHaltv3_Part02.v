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




























































































































































































































































































































Lemma tm345: halts_at_trans (TM_from_str "1RB1LB_1LC0RD_0LE1LA_1RF1RA_1LE0LA_---0RB") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm346: halts_at_trans (TM_from_str "1RB0LF_0RC1RB_1LD1RE_0LC1LA_1LC0RE_---1LA") c0 (F,0).
Proof. solve_halt'' 8 false. Time Qed.

Lemma tm347: halts_at_trans (TM_from_str "1RB0RC_1RC1LB_1LD1RA_1RE0LD_1RF1RD_0LB---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm351: halts_at_trans (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1RE1LC_1RA1RF_1RE---") c0 (F,1).
Proof. solve_halt. Time Qed.






Lemma tm357: halts_at_trans (TM_from_str "1RB0LF_1LB0RC_1RA1RD_1LE0RA_---1LC_1LE1LA") c0 (E,0).
Proof. solve_halt. Time Qed.


Lemma tm359: halts_at_trans (TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA0RF_1RB0RE_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm361: halts_at_trans (TM_from_str "1RB1LF_1LC0RB_1RE0LD_0LB0LA_0RA0RE_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm362: halts_at_trans (TM_from_str "1RB0RD_1RC0RF_1RD---_1LE1RD_0RA0LF_1LA0LE") c0 (C,1).
Proof. solve_halt. Time Qed.

Lemma tm363: halts_at_trans (TM_from_str "1RB0LB_0RC0RB_1LD0LF_1LE---_1LA1RF_1RB1LC") c0 (D,1).
Proof. solve_halt. Time Qed.



Lemma tm366: halts_at_trans (TM_from_str "1RB1LE_1RC1RB_1RD0RE_0LA1LD_---1LF_0RB0LD") c0 (E,0).
Proof. solve_halt. Time Qed.




Lemma tm371: halts_at_trans (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1LC0LD_1RA0RF_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm372: halts_at_trans (TM_from_str "1RB1LE_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm374: halts_at_trans (TM_from_str "1RB0RC_1RC1RA_1RD0LF_1RE1RA_1RF---_1LC1LF") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm375: halts_at_trans (TM_from_str "1RB0RF_0LC---_1LD0LD_0RE1LC_1RC1LF_1RA0RE") c0 (B,1).
Proof. solve_halt. Time Qed.








Lemma tm383: halts_at_trans (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_0RF---_0RB1RE") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm384: halts_at_trans (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LE") c0 (D,1).
Proof. solve_halt. Time Qed.







Lemma tm391: halts_at_trans (TM_from_str "1RB0RB_0LC0RA_1LA1LD_1LE0LF_0RD1LB_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm394: halts_at_trans (TM_from_str "1RB0LC_1LC1RE_1RA1LD_1LA0LC_1RF0RA_---0RD") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm395: halts_at_trans (TM_from_str "1RB0LD_1RC1RF_0RD1RA_1LE0RB_0LA0RA_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm396: halts_at_trans (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RE1RF_0RB0LB_0RD---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm401: halts_at_trans (TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF") c0 (C,0).
Proof. solve_halt. Time Qed.

Lemma tm402: halts_at_trans (TM_from_str "1RB0RE_1RC1RA_1LD0RC_0RB0LC_1LF0RF_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm404: halts_at_trans (TM_from_str "1RB1RF_0RC0LE_1LD1RA_1RB0RD_0LD1LE_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm407: halts_at_trans (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE0RF_1RB0LF_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm409: halts_at_trans (TM_from_str "1RB0LB_1LA0LC_1LF1RD_0RE---_1RF0RC_0RA0RB") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm411: halts_at_trans (TM_from_str "1RB0RD_1RC0LF_1LD0RF_0LE0RE_0RB1LC_---1RA") c0 (F,0).
Proof. solve_halt. Time Qed.



Lemma tm414: halts_at_trans (TM_from_str "1RB0LB_1LC0RF_0LC1LD_0LE0RA_1RF---_1RA1RE") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm415: halts_at_trans (TM_from_str "1RB1RF_1LC1RA_1LF0LD_0LE0LF_1RA---_1LD0RB") c0 (E,1).
Proof. solve_halt. Time Qed.



Lemma tm418: halts_at_trans (TM_from_str "1RB0LC_1RC0RB_1LD0RA_0LE0LC_0LA1LF_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm421: halts_at_trans (TM_from_str "1RB0RA_1LC0RD_0LD1LB_1RA0LE_1LC1LF_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm427: halts_at_trans (TM_from_str "1RB0RE_0RC1RB_1LD1RC_1RA1LF_1LC---_0LB0LD") c0 (E,1).
Proof. solve_halt'' 8 false. Time Qed.



Lemma tm430: halts_at_trans (TM_from_str "1RB0LD_1LC1RA_---1LD_1LE0RA_1LA0LF_1RA1LB") c0 (C,0).
Proof. solve_halt. Time Qed.


Lemma tm433: halts_at_trans (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA1RF_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm435: halts_at_trans (TM_from_str "1RB1LB_0RC0RD_1LD0RA_0LA1LE_0LF---_0LD1LC") c0 (E,1).
Proof. solve_halt. Time Qed.


Lemma tm437: halts_at_trans (TM_from_str "1RB---_1RC0RC_1RD0LE_1RE1RA_1LF1LC_0LC1LB") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm438: halts_at_trans (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm439: halts_at_trans (TM_from_str "1RB0RF_1LC1RA_1RF0LD_1RE0LB_0RC---_1RB1RD") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm440: halts_at_trans (TM_from_str "1RB1RD_0LC0RA_0LD1LC_1LE0LA_1RB0RF_---0RE") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm441: halts_at_trans (TM_from_str "1RB0LD_1LC1RD_1LA0LC_1RE0RF_1RB0RE_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm443: halts_at_trans (TM_from_str "1RB1RF_1LC0RE_1LD0LB_1RE0LC_0RA0RD_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm444: halts_at_trans (TM_from_str "1RB1RF_0RC1RE_1LD0RA_0LE0RE_1RA0LC_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm447: halts_at_trans (TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_0LB0RC_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm450: halts_at_trans (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm451: halts_at_trans (TM_from_str "1RB0RE_0LC0LE_1RF0RD_1LE---_0LB0RC_0RA0LA") c0 (D,1).
Proof. solve_halt. Time Qed.



Lemma tm454: halts_at_trans (TM_from_str "1RB0LD_0LC1RE_1RA1LC_---1LE_0RF0LA_0LC0RB") c0 (D,0).
Proof. solve_halt. Time Qed.



Lemma tm457: halts_at_trans (TM_from_str "1RB1LD_0RC0RB_1LD1RB_1LE1LF_0LA1LE_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm458: halts_at_trans (TM_from_str "1RB0LA_1LC0RE_0LD0LC_1LA1RF_0RA0RD_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm459: halts_at_trans (TM_from_str "1RB0LA_0RC1RC_0RD1RF_0LE1RA_1LA1LE_1RD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm460: halts_at_trans (TM_from_str "1RB0LB_1LC0RC_1RA1RD_1RF1LE_0LE0LD_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm463: halts_at_trans (TM_from_str "1RB1RC_1LC1RB_1RE0LD_1LB1RF_---0RA_0RF0RB") c0 (E,0).
Proof. solve_halt. Time Qed.

Lemma tm464: halts_at_trans (TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LE0LC_1RA1RE_---1RA") c0 (F,0).
Proof. solve_halt. Time Qed.






Lemma tm471: halts_at_trans (TM_from_str "1RB0RF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.






Lemma tm477: halts_at_trans (TM_from_str "1RB0LB_0RC0RB_0LD0RA_1LE---_0LF0LC_1RA1LA") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm479: halts_at_trans (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm482: halts_at_trans (TM_from_str "1RB---_1RC0LB_1LD0RF_0LE0LD_1LB1RA_0RB0RE") c0 (A,1).
Proof. solve_halt. Time Qed.



Lemma tm485: halts_at_trans (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_---0RC") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm486: halts_at_trans (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE---_1LF1LD_0LA1LF") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm487: halts_at_trans (TM_from_str "1RB1RE_0LC0RC_1RE1LD_1LB1LF_0RA0RE_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm490: halts_at_trans (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE1LD_0RC1RF_0LB0RE") c0 (A,1).
Proof. solve_halt. Time Qed.



Lemma tm493: halts_at_trans (TM_from_str "1RB1LA_1LB1RC_0LD0RD_0RE0LF_1LC---_1RA0LA") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm494: halts_at_trans (TM_from_str "1RB0LD_0RC1LC_1RD0RE_1LA1RF_1RA1RA_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm495: halts_at_trans (TM_from_str "1RB0RA_0RC1RA_0LD1LC_1LE1LF_0RB0LC_---1LB") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm497: halts_at_trans (TM_from_str "1RB---_0LC0LE_0LD1LC_1RA0LF_1LD0RF_0RC1LB") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm498: halts_at_trans (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm499: halts_at_trans (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE1LA_0RB1RA_---1LB") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm501: halts_at_trans (TM_from_str "1RB0RC_1LC0RE_0LD1LB_1RA---_1RF0LB_1RA0RF") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm502: halts_at_trans (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm503: halts_at_trans (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LC0RD_1LA0LE_---1RD") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm504: halts_at_trans (TM_from_str "1RB---_1LC1LB_1RD0LB_1RF1RE_1RD0RC_0RA0LE") c0 (A,1).
Proof. solve_halt. Time Qed.


Lemma tm506: halts_at_trans (TM_from_str "1RB1LA_1LC0LC_1RE0LD_1LC0LA_1RB0RF_0RC---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm510: halts_at_trans (TM_from_str "1RB0RD_1LC1RB_1RD0LB_1RF1RE_1RE0RA_---1LC") c0 (F,0).
Proof. solve_halt. Time Qed.



Lemma tm513: halts_at_trans (TM_from_str "1RB---_1LC0RB_1LD1RD_0LF1LE_0RA1LB_1RA0LE") c0 (A,1).
Proof. solve_halt'' 23 false. Time Qed.


Lemma tm515: halts_at_trans (TM_from_str "1RB1RA_0RC0LC_1LD1LE_0LC1RF_1RD0LE_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.




Lemma tm519: halts_at_trans (TM_from_str "1RB0RF_1LC1RB_0RD0LB_---0LE_1RE0RA_1RC1RE") c0 (D,0).
Proof. solve_halt. Time Qed.

Lemma tm520: halts_at_trans (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm521: halts_at_trans (TM_from_str "1RB1RF_1LC0LB_1LD0LB_1RE0RD_0RA1RD_1LD---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm522: halts_at_trans (TM_from_str "1RB1LE_0LC0RD_0RD0LB_1LE1RC_1LA1LF_---0RC") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm524: halts_at_trans (TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm525: halts_at_trans (TM_from_str "1RB---_1LC1LD_1RC0LB_0LE0RD_1RA1LF_0LC1LA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm526: halts_at_trans (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA---_1LA1LE_0RA1RB") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm528: halts_at_trans (TM_from_str "1RB---_1LC1LE_1LD1LC_0RB0LD_1RF0RC_1RA0RE") c0 (A,1).
Proof. solve_halt. Time Qed.


Lemma tm530: halts_at_trans (TM_from_str "1RB0LA_0RC1RC_1LD0RE_0RD0LE_1LA1RF_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm532: halts_at_trans (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA---_1RF0RE_1LA0RB") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm533: halts_at_trans (TM_from_str "1RB1LF_1RC---_0RD0LA_1RE0RB_1LF0RC_0LC0LF") c0 (B,1).
Proof. solve_halt. Time Qed.


Lemma tm535: halts_at_trans (TM_from_str "1RB0LE_1LC0RD_1LA1LC_---1RE_1LF0RE_0RD0LB") c0 (D,0).
Proof. solve_halt. Time Qed.


Lemma tm537: halts_at_trans (TM_from_str "1RB---_0LC1RA_1LF1RD_0RE0RD_1RC0LA_0RB0LF") c0 (A,1).
Proof. solve_halt. Time Qed.



Lemma tm540: halts_at_trans (TM_from_str "1RB0LF_1LC1RD_1LA0LC_0RE1LF_1RB0RB_---1RB") c0 (F,0).
Proof. solve_halt'' 36 false. Time Qed.




Lemma tm544: halts_at_trans (TM_from_str "1RB1RE_0RC1RF_1LD0RF_1LE---_1RA0LE_0LD1RE") c0 (D,1).
Proof. solve_halt'' 23 false. Time Qed.




Lemma tm548: halts_at_trans (TM_from_str "1RB0LC_0RC1RE_1LD1RD_0LA0LB_0RF---_0RB1RA") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm549: halts_at_trans (TM_from_str "1RB---_0RC1LF_1RD0RA_0RE0LE_1LF1RC_0LB0LF") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm550: halts_at_trans (TM_from_str "1RB1LF_0LC---_0RE1LD_1LE1RF_1RF0LA_1LB0RF") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm551: halts_at_trans (TM_from_str "1RB1RC_1LC1LE_0RF1LD_1RA0LD_---0RA_1RD0RE") c0 (E,0).
Proof. solve_halt. Time Qed.



Lemma tm554: halts_at_trans (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm557: halts_at_trans (TM_from_str "1RB---_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE") c0 (A,1).
Proof. solve_halt. Time Qed.





Lemma tm562: halts_at_trans (TM_from_str "1RB0LA_1RC0LF_0RD1RF_1LE0RF_1LA---_1LE1RA") c0 (E,1).
Proof. solve_halt'' 23 false. Time Qed.

Lemma tm563: halts_at_trans (TM_from_str "1RB1RA_0LC0RB_1RA1RD_1LE0LA_1LF0LD_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm564: halts_at_trans (TM_from_str "1RB1RC_1LB0RA_0RD0LC_1LE1RF_1LA---_0RB1RE") c0 (E,1).
Proof. solve_halt. Time Qed.


Lemma tm566: halts_at_trans (TM_from_str "1RB1LB_1LC0RE_0LD1RD_1LE0LA_1RB1LF_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm568: halts_at_trans (TM_from_str "1RB1LF_1RC---_1LD1LE_1RD0LC_0LA0RE_0LD1LB") c0 (B,1).
Proof. solve_halt. Time Qed.


Lemma tm570: halts_at_trans (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF---_1RF0RA") c0 (E,1).
Proof. solve_halt. Time Qed.



Lemma tm573: halts_at_trans (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_---0RE") c0 (F,0).
Proof. solve_halt. Time Qed.


Lemma tm576: halts_at_trans (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm578: halts_at_trans (TM_from_str "1RB0LD_1RC0RB_1LA1RB_1LE1RC_0LA1LF_---0LB") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm579: halts_at_trans (TM_from_str "1RB1LF_1LC0RA_0LD1LC_1LE1RD_1LA0LA_0RB---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm580: halts_at_trans (TM_from_str "1RB0RF_1RC1RA_0RD0LA_1RE---_1LF1LE_1RB0LE") c0 (D,1).
Proof. solve_halt. Time Qed.




Lemma tm584: halts_at_trans (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE1LD_1RE1LF_1LB0LA") c0 (C,0).
Proof. solve_halt. Time Qed.



Lemma tm587: halts_at_trans (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LF_0RA1RE_1LF0LA") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm588: halts_at_trans (TM_from_str "1RB0LF_0RC0RB_1LD1RB_1LE0LB_0LA1LC_0LA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm589: halts_at_trans (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm590: halts_at_trans (TM_from_str "1RB---_1LC0RC_1RE0LD_1LB0LA_0RE0RF_1RB1RE") c0 (A,1).
Proof. solve_halt. Time Qed.






Lemma tm596: halts_at_trans (TM_from_str "1RB0LD_0RC---_0RD1RC_1LE1RF_1LF0LE_1RC0RA") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm597: halts_at_trans (TM_from_str "1RB1RD_1RC---_0LA0RC_1LE1LC_1LB0LF_0LD1LF") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm598: halts_at_trans (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LE_0RC1RF_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm603: halts_at_trans (TM_from_str "1RB1RD_0RC0RB_1LD1LE_0LC0LF_1LA0RF_---0LA") c0 (F,0).
Proof. solve_halt. Time Qed.



Lemma tm606: halts_at_trans (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE0LA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm607: halts_at_trans (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA1LA_1RC1RC_0LC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm608: halts_at_trans (TM_from_str "1RB0LF_1LC1RD_---1LD_1RE1LF_1LA0RA_1LB0LE") c0 (C,0).
Proof. solve_halt'' 28 false. Time Qed.




Lemma tm612: halts_at_trans (TM_from_str "1RB0RD_0LC1RE_1LA1RC_---1LB_1RD0RF_1RC0RB") c0 (D,0).
Proof. solve_halt. Time Qed.

Lemma tm613: halts_at_trans (TM_from_str "1RB1RF_1LB1RC_1RA1LD_1RE0LD_0RB---_0RC0RA") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm614: halts_at_trans (TM_from_str "1RB1LB_0RC---_1RD0RF_1LE0LE_0LA0LD_1RC0RF") c0 (B,1).
Proof. solve_halt. Time Qed.

Lemma tm615: halts_at_trans (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RF") c0 (C,0).
Proof. solve_halt. Time Qed.

Lemma tm616: halts_at_trans (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm617: halts_at_trans (TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LB_1LC---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm622: halts_at_trans (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm624: halts_at_trans (TM_from_str "1RB0RA_0RC1RA_1RD1RE_1LE1RF_1LA0LD_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.


Lemma tm626: halts_at_trans (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF---_1RF0RA") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm627: halts_at_trans (TM_from_str "1RB1LD_1RC0RB_1LA0RB_1RE0LD_0RF1LE_---0LC") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm628: halts_at_trans (TM_from_str "1RB0LA_0RC---_0LD1RE_1LA0RF_1RD1LA_1RE1RA") c0 (B,1).
Proof. solve_halt. Time Qed.


Lemma tm630: halts_at_trans (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA1RF_0RE---") c0 (F,1).
Proof. solve_halt. Time Qed.





Lemma tm635: halts_at_trans (TM_from_str "1RB0RD_1LC0RA_1RF0LD_0RE1RB_0LB0RC_---1RA") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm636: halts_at_trans (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD---_0RA1RF") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm637: halts_at_trans (TM_from_str "1RB0RF_1LC0LE_0LD1LD_1RE0LC_0RE1RA_1LE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm638: halts_at_trans (TM_from_str "1RB1LD_1RC0RB_1LA0LF_0LF0LE_0LD---_1LC0RF") c0 (E,1).
Proof. solve_halt. Time Qed.








Lemma tm646: halts_at_trans (TM_from_str "1RB1RD_1RC0LE_1LD0RB_1LE0RA_1LB1LF_0LD---") c0 (F,1).
Proof. solve_halt. Time Qed.



Lemma tm649: halts_at_trans (TM_from_str "1RB1RF_0RC0LF_1RD---_1LE1LD_1RA0LD_1RA0RE") c0 (C,1).
Proof. solve_halt. Time Qed.

Lemma tm650: halts_at_trans (TM_from_str "1RB1RC_1LC0LB_1LE1RD_---1LB_1RF0RE_0RA1RE") c0 (D,0).
Proof. solve_halt. Time Qed.


Lemma tm652: halts_at_trans (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE---") c0 (F,1).
Proof. solve_halt. Time Qed.

Lemma tm653: halts_at_trans (TM_from_str "1RB1LA_1RC0RD_1LA1RD_0RA1LE_0LF---_1LB0LF") c0 (E,1).
Proof. solve_halt. Time Qed.

Lemma tm654: halts_at_trans (TM_from_str "1RB1LF_1LC1RC_1LD0LC_0LE1LA_1RA0RE_---1RE") c0 (F,0).
Proof. solve_halt. Time Qed.

Lemma tm655: halts_at_trans (TM_from_str "1RB1RF_1RC0LE_1RD1RF_1RE---_1LB1LE_1RA0RB") c0 (D,1).
Proof. solve_halt. Time Qed.

Lemma tm656: halts_at_trans (TM_from_str "1RB---_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA") c0 (A,1).
Proof. solve_halt. Time Qed.

Lemma tm657: halts_at_trans (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE---_1RF0LD_0LA1LF") c0 (D,1).
Proof. solve_halt. Time Qed.


Lemma tm659: halts_at_trans (TM_from_str "1RB---_0LC0LF_1RF1LD_0LE0RA_1LC0LF_0LD0RC") c0 (A,1).
Proof. solve_halt' 72 10000 false 0%N (10^8)%N. Time Qed.


Lemma tm661: halts_at_trans (TM_from_str "1RB1LA_0RC1LE_0RD1RF_1RE0LB_0LA1RD_0RA---") c0 (F,1).
Proof. solve_halt. Time Qed.










































































































