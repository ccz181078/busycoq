From BusyCoq Require Import RWLAcc62.

Ltac native_check_eq :=
match goal with
| |- _ = ?a => native_cast_no_check (eq_refl a)
end.

Ltac solve_halt' bsz bmaxT mnc T :=
  eapply (decide_halt_spec _ bsz bmaxT true mnc T);
  native_check_eq.

Ltac solve_halt bsz :=
  match goal with
  | |- halts_at_trans (TM_from_str ?x) c0 _ =>
    idtac x;
    solve_halt' bsz 3200 2%N 100000000%N
  end.

Lemma tm11: halts_at_trans (TM_from_str "1RB1RF_1LC1RE_0RD0LC_0LB1RD_1RF---_0RA0RC") c0 (E,1).
Proof. solve_halt 18. Time Qed.





Lemma tm52: halts_at_trans (TM_from_str "1RB0LE_1RC0RB_1RD1RA_1LA1RF_0RD0LD_1LE---") c0 (F,1).
Proof. solve_halt 16. Time Qed.

Lemma tm58: halts_at_trans (TM_from_str "1RB0LE_0RC0RF_1RD0LA_1LA1RB_1LC0LE_1RB---") c0 (F,1).
Proof. solve_halt 3. Time Qed.


Lemma tm69: halts_at_trans (TM_from_str "1RB---_1LC0RD_1LE1LD_0LC0LE_1RF1LB_0RB0RA") c0 (A,1).
Proof. solve_halt 18. Time Qed.


Lemma tm77: halts_at_trans (TM_from_str "1RB---_1RC1RF_0LD1RF_0LE1LD_1RA0RC_0RB0RE") c0 (A,1).
Proof. solve_halt 15. Time Qed.

Lemma tm112: halts_at_trans (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1RD0LA_1LD1RE_---1RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm114: halts_at_trans (TM_from_str "1RB0LD_1LC1RE_1LA1RC_1LB1LD_---1RF_0LC0RC") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm116: halts_at_trans (TM_from_str "1RB0LC_1LC0RE_1RD1LC_0LF0RB_1LE1LA_---0LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm122: halts_at_trans (TM_from_str "1RB1RE_0LC1LD_0LD1LB_1LE1LC_1RF0RA_---1RA") c0 (F,0).
Proof. solve_halt 5. Time Qed.

Lemma tm137: halts_at_trans (TM_from_str "1RB0LE_1RC0RE_1RD1RF_1LA0RB_0LA1RD_---1RB") c0 (F,0).
Proof. solve_halt 17. Time Qed.

Lemma tm142: halts_at_trans (TM_from_str "1RB0LE_0RC0RA_0LD1RA_1LA0LB_1LD0LF_1RC---") c0 (F,1).
Proof. solve_halt 18. Time Qed.


Lemma tm156: halts_at_trans (TM_from_str "1RB1LA_1LC0RC_1LD1RC_0RC1LE_1LF0LA_---1LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm173: halts_at_trans (TM_from_str "1RB0RE_1LC1RB_0LF0LD_1RE1LD_1RA0RB_---1LB") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm187: halts_at_trans (TM_from_str "1RB0LD_0RC1RA_1RD1RF_1LA1LE_0LA1RE_0RB---") c0 (F,1).
Proof. solve_halt 15. Time Qed.

Lemma tm190: halts_at_trans (TM_from_str "1RB0LA_0LC0RD_1LA1LB_0RE1RF_---0RF_1RC0RA") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm193: halts_at_trans (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RF_1RA1LE_---0RC") c0 (F,0).
Proof. solve_halt 15. Time Qed.

Lemma tm195: halts_at_trans (TM_from_str "1RB0RE_0RC1RB_1LD1RA_0LE0LD_1RF1LD_0RB---") c0 (F,1).
Proof. solve_halt 3. Time Qed.

Lemma tm218: halts_at_trans (TM_from_str "1RB1LC_0LC1RE_1LA0RD_1LB1RC_1RD0RF_---1RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.




Lemma tm236: halts_at_trans (TM_from_str "1RB1LF_1LC1LE_0RD1RC_1LA1RD_---0LB_0RD0LA") c0 (E,0).
Proof. solve_halt 8. Time Qed.

Lemma tm241: halts_at_trans (TM_from_str "1RB0LC_0RC0RF_1RD1LE_1LC---_1LA1RA_1RA0RE") c0 (D,1).
Proof. solve_halt 18. Time Qed.



Lemma tm258: halts_at_trans (TM_from_str "1RB---_0LC0RC_1RE1LD_1LB0LA_0RF0RE_0LD1RE") c0 (A,1).
Proof. solve_halt 9. Time Qed.



Lemma tm267: halts_at_trans (TM_from_str "1RB1LA_1RC0RE_1RD1RF_0LA0LA_1LD1RE_---1RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm272: halts_at_trans (TM_from_str "1RB0LF_1LC1RB_1LA0LD_1RE1LD_1RE0RB_---1LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm291: halts_at_trans (TM_from_str "1RB1RE_1RC1LB_1LD1LE_1RF1RB_1RA0LC_---0RD") c0 (F,0).
Proof. solve_halt 18. Time Qed.







Lemma tm337: halts_at_trans (TM_from_str "1RB1LA_1RC0RF_1RD1RE_1LE1RF_---0LA_0RA1RD") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm339: halts_at_trans (TM_from_str "1RB0RF_0RC1RA_1LD0RD_0LE0LD_1RA1LD_0RA---") c0 (F,1).
Proof. solve_halt 15. Time Qed.

Lemma tm343: halts_at_trans (TM_from_str "1RB0LC_1LA0RE_1LD0LF_0RD0LB_1RB1RE_0LB---") c0 (F,1).
Proof. solve_halt 18. Time Qed.




Lemma tm361: halts_at_trans (TM_from_str "1RB1LA_1LA1RC_0RC0RD_1LE1RE_1LF1RE_---0LA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm362: halts_at_trans (TM_from_str "1RB1LA_0RC0RC_1LD1RC_1LE0LA_---0LF_1RC1LC") c0 (E,0).
Proof. solve_halt 18. Time Qed.


Lemma tm389: halts_at_trans (TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_0LF0LA_---0LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm395: halts_at_trans (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB---") c0 (F,1).
Proof. solve_halt 18. Time Qed.


Lemma tm400: halts_at_trans (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0LE0LC_0RB1LC_1RD---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm407: halts_at_trans (TM_from_str "1RB0RA_1LC0LB_1RD0LB_1RE0LE_0RA0RF_1RC---") c0 (F,1).
Proof. solve_halt 18. Time Qed.


Lemma tm417: halts_at_trans (TM_from_str "1RB1RA_1RC1LD_1LB0RA_---1LE_1LB0LF_0RE1LF") c0 (D,0).
Proof. solve_halt 18. Time Qed.


Lemma tm433: halts_at_trans (TM_from_str "1RB0LF_1RC1LC_1LD0RD_1RE1LD_---1RA_0RB1LA") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm441: halts_at_trans (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LD0LA_1RF0RC_---0RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm442: halts_at_trans (TM_from_str "1RB0LF_1RC1LF_1RD0RC_1LE0LF_---1LD_1RA1LB") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm467: halts_at_trans (TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LA0LD_0RA0RF_1RE---") c0 (F,1).
Proof. solve_halt 3. Time Qed.

Lemma tm472: halts_at_trans (TM_from_str "1RB---_0RC1RA_0LD0RE_1RE0LE_0RF0LC_1LC1RB") c0 (A,1).
Proof. solve_halt 18. Time Qed.

Lemma tm477: halts_at_trans (TM_from_str "1RB1RE_1LC0RA_0RD1LD_1LA0LC_0RF0LD_1LB---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm478: halts_at_trans (TM_from_str "1RB0LB_1RC0RE_1LD1RB_1LA0LD_1RF---_0RF0RB") c0 (E,1).
Proof. solve_halt 18. Time Qed.



Lemma tm491: halts_at_trans (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LC0LE_1LF0RB_0LC---") c0 (F,1).
Proof. solve_halt 3. Time Qed.

Lemma tm494: halts_at_trans (TM_from_str "1RB0LF_1LC1RA_---1LD_1RE0LA_0RC1RF_0RE1LA") c0 (C,0).
Proof. solve_halt 18. Time Qed.

Lemma tm504: halts_at_trans (TM_from_str "1RB0RA_1LC0RA_1LD0RD_0LF0LE_1LB---_1LA0LF") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm507: halts_at_trans (TM_from_str "1RB---_1RC0RD_1LD1RE_0LF0LC_0LE0RA_0RB1LC") c0 (A,1).
Proof. solve_halt 16. Time Qed.

Lemma tm509: halts_at_trans (TM_from_str "1RB0RD_0LC1RA_0RA1LB_1RE1LB_1LF0RD_---1LE") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm517: halts_at_trans (TM_from_str "1RB0LA_0RC---_1RD1LC_0RE1RF_1LE0LC_0RA0LF") c0 (B,1).
Proof. solve_halt 18. Time Qed.

Lemma tm530: halts_at_trans (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE---_0LB0LE_1LA1LD") c0 (D,1).
Proof. solve_halt 10. Time Qed.


Lemma tm546: halts_at_trans (TM_from_str "1RB0RE_1LC0RD_---1RD_0RC1LE_1RA1LF_0LE0LA") c0 (C,0).
Proof. solve_halt 18. Time Qed.

Lemma tm549: halts_at_trans (TM_from_str "1RB1RA_1RC1LE_1LD1LA_---0LC_1LB0RF_1LC1RE") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm556: halts_at_trans (TM_from_str "1RB0LB_1LC1LB_1RE0RD_1LA1RD_---1RF_0LB0RC") c0 (E,0).
Proof. solve_halt 6. Time Qed.

Lemma tm562: halts_at_trans (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1LA0RF_0LC1RE_---0RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm584: halts_at_trans (TM_from_str "1RB1RF_1LC1LF_1RD0LB_---1RE_1LA1RD_1LB0RA") c0 (D,0).
Proof. solve_halt 18. Time Qed.



Lemma tm593: halts_at_trans (TM_from_str "1RB1RE_1LC0RA_---1LD_1LE1LC_1RA0LF_0RA1LE") c0 (C,0).
Proof. solve_halt 18. Time Qed.


Lemma tm598: halts_at_trans (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_---0LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm611: halts_at_trans (TM_from_str "1RB1LD_1LC0RE_1RA1LD_1LB1LA_1LF1RE_---0LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm635: halts_at_trans (TM_from_str "1RB0RE_0LC1RF_0LE0LD_1RA1LD_1LC1RE_---1RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm642: halts_at_trans (TM_from_str "1RB0LC_1LC1RE_1RF0LD_1LA0LD_0RA0RC_0LB---") c0 (F,1).
Proof. solve_halt 6. Time Qed.


Lemma tm647: halts_at_trans (TM_from_str "1RB0LD_1LC1RE_1LA1RC_1RB1LD_1RF0RC_---1RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm648: halts_at_trans (TM_from_str "1RB0LB_1RC1LB_0RD0RD_1LE1RD_0LF1LA_---1LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm659: halts_at_trans (TM_from_str "1RB0RD_1LB1RC_0LD1LC_1RE0LC_0RF---_0RA1RF") c0 (E,1).
Proof. solve_halt 16. Time Qed.




Lemma tm672: halts_at_trans (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_0LA1LE_1RE0LC") c0 (D,1).
Proof. solve_halt 15. Time Qed.

Lemma tm681: halts_at_trans (TM_from_str "1RB1LF_1LC1RB_1RE1LD_1LB0LC_1LA0RE_0LB---") c0 (F,1).
Proof. solve_halt 14. Time Qed.

Lemma tm683: halts_at_trans (TM_from_str "1RB0LB_1LC0RE_0LA1LD_1LA1LF_0RB1RB_0RB---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm690: halts_at_trans (TM_from_str "1RB0RC_1LC1RF_1LD1RC_1LD0LE_1RA1LE_---1RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.







Lemma tm737: halts_at_trans (TM_from_str "1RB1LA_1LB0RC_1LD1RC_1LE0LA_---0LF_1RC1LC") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm741: halts_at_trans (TM_from_str "1RB1RE_1LC1LE_1RF1RD_1RB1LD_1RA0LB_---0RC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm745: halts_at_trans (TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_1LF0LA_---1LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm765: halts_at_trans (TM_from_str "1RB1RA_1LC1RD_0LE1RD_1LF0RB_---0LD_1RA1LD") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm771: halts_at_trans (TM_from_str "1RB0LD_1LC0LE_1LA1RC_1RE0RC_1RF1LE_---1RD") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm779: halts_at_trans (TM_from_str "1RB0LC_1RC1RD_1LA0LC_0RE1RF_0RF---_0RA1LC") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm785: halts_at_trans (TM_from_str "1RB0LA_1RC1RE_0RD---_1LE1RF_1LA1RB_1RD0RF") c0 (C,1).
Proof. solve_halt 6. Time Qed.



Lemma tm793: halts_at_trans (TM_from_str "1RB1LF_1LC0RB_1RE0LD_1LE---_1LA1RE_1LE0LA") c0 (D,1).
Proof. solve_halt 14. Time Qed.

Lemma tm797: halts_at_trans (TM_from_str "1RB1RC_0LC0RF_1LE0RD_0LC---_1RA0LE_0RA1RF") c0 (D,1).
Proof. solve_halt 18. Time Qed.

Lemma tm806: halts_at_trans (TM_from_str "1RB1RC_1LC0LB_1RD0LB_1RE0RC_0RA0RF_0RA---") c0 (F,1).
Proof. solve_halt 16. Time Qed.

Lemma tm808: halts_at_trans (TM_from_str "1RB1LC_1LC1RF_1LA0RD_0LD1LE_0LB---_0RB0RC") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm811: halts_at_trans (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---0LA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm813: halts_at_trans (TM_from_str "1RB0LB_1RC1LB_0RD0RD_1RE1RD_1LF0LA_---1LE") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm852: halts_at_trans (TM_from_str "1RB0RA_1LC1LB_1RD0LB_0RF1RE_1RA0RD_---0LB") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm855: halts_at_trans (TM_from_str "1RB0LE_1LC1RF_1RA0RD_1LA1RD_1RC1LE_---0RE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm862: halts_at_trans (TM_from_str "1RB0LF_1LC0RE_---0LD_1RA0LA_0LD1RD_0LB0RD") c0 (C,0).
Proof. solve_halt 18. Time Qed.

Lemma tm865: halts_at_trans (TM_from_str "1RB1LA_1LC1LD_1RE1LA_1RF0LB_---0RC_1RA1RD") c0 (E,0).
Proof. solve_halt 18. Time Qed.



Lemma tm890: halts_at_trans (TM_from_str "1RB1RE_1LC1RB_1RF0LD_1RA1LD_1RA0RB_---1RC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm893: halts_at_trans (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA1LF_0RC---") c0 (F,1).
Proof. solve_halt 4. Time Qed.


Lemma tm904: halts_at_trans (TM_from_str "1RB0LB_1RC0LC_1RD1RC_0LE0RD_1RA1LF_---1LA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm910: halts_at_trans (TM_from_str "1RB1LF_1RC1RF_1LD1RE_---0LC_0RB1RE_1LA0LE") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm915: halts_at_trans (TM_from_str "1RB1LE_1RC1RA_1LD1LC_0RA0LC_1RF1RE_---0RD") c0 (F,0).
Proof. solve_halt 8. Time Qed.

Lemma tm920: halts_at_trans (TM_from_str "1RB1RA_1RC1RE_1LD---_1LA1LD_0LF0RB_0LA1LF") c0 (C,1).
Proof. solve_halt 8. Time Qed.





Lemma tm946: halts_at_trans (TM_from_str "1RB1RE_1LC1LE_1RF1LD_0RA1LC_1RA0LB_---0RC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm948: halts_at_trans (TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_0LB---_0RA1RF") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm949: halts_at_trans (TM_from_str "1RB0RF_1LC0RD_0LA1LD_1RE1LC_---1RA_0LB1RA") c0 (E,0).
Proof. solve_halt 8. Time Qed.


Lemma tm956: halts_at_trans (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RF0RE_0LC0RC_---1RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm966: halts_at_trans (TM_from_str "1RB0RF_0RC1RE_1LC0LD_1RA1LD_1LC1RE_---0RC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm967: halts_at_trans (TM_from_str "1RB0RB_0LC0RA_1LE1LD_0LE---_0LF0RF_1LA1LC") c0 (D,1).
Proof. solve_halt 18. Time Qed.

Lemma tm976: halts_at_trans (TM_from_str "1RB0LD_1RC1RB_1LA1LE_---1LA_1LC0RF_0LF1RE") c0 (D,0).
Proof. solve_halt 16. Time Qed.





Lemma tm1008: halts_at_trans (TM_from_str "1RB0RB_1LC1RF_1RD0LB_0RE1RD_1RA1LE_0LC---") c0 (F,1).
Proof. solve_halt 16. Time Qed.


Lemma tm1015: halts_at_trans (TM_from_str "1RB0LD_0RC1RA_1LC0RA_1LE1LF_0LA0LE_---1LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm1022: halts_at_trans (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE0LF_1LA1LB_0LE---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1023: halts_at_trans (TM_from_str "1RB1LF_1LC1LE_0RD1RC_1LA1RD_---1LB_0RD0LA") c0 (E,0).
Proof. solve_halt 8. Time Qed.

Lemma tm1027: halts_at_trans (TM_from_str "1RB1LA_1LB0RC_1LD1RC_1LE0LA_---0LF_1RF1LC") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1029: halts_at_trans (TM_from_str "1RB---_1RC0RB_1RD1RF_0LE1LD_0RB0LD_0RA1RE") c0 (A,1).
Proof. solve_halt 18. Time Qed.


Lemma tm1041: halts_at_trans (TM_from_str "1RB0RA_1LC1RC_1RE0LD_0LB0LC_1LA0RF_1RA---") c0 (F,1).
Proof. solve_halt 10. Time Qed.

Lemma tm1046: halts_at_trans (TM_from_str "1RB1RA_1RC1LD_1LD0LE_---1LC_1RF1LE_1LF0RA") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1050: halts_at_trans (TM_from_str "1RB0LB_1RC1LB_1LD0RF_---0LE_0RC1LA_1LE1RF") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1052: halts_at_trans (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE1RB_---0LF_1LE0LA") c0 (E,0).
Proof. solve_halt 18. Time Qed.



Lemma tm1069: halts_at_trans (TM_from_str "1RB---_1RC0RA_0RD1RF_1RE0RF_1LF0LE_0LB0LE") c0 (A,1).
Proof. solve_halt 10. Time Qed.


Lemma tm1086: halts_at_trans (TM_from_str "1RB---_0RC0LC_1RD0LF_1RE0LE_1LC1RA_1RC1LC") c0 (A,1).
Proof. solve_halt 16. Time Qed.

Lemma tm1090: halts_at_trans (TM_from_str "1RB0RF_0LC1RD_0LD1LC_1RA0RE_1LA1RE_---1LB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1091: halts_at_trans (TM_from_str "1RB---_1RC1RF_1LD1RF_0LE0LD_1RE0RC_1RA0RC") c0 (A,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1111: halts_at_trans (TM_from_str "1RB0RA_0LC0RA_1LE1LD_0LE---_1LF0LC_1RB1LB") c0 (D,1).
Proof. solve_halt 10. Time Qed.



Lemma tm1135: halts_at_trans (TM_from_str "1RB1LA_0RC1LF_0RD1LE_1LD0RC_0LA1LB_---0LE") c0 (F,0).
Proof. solve_halt 5. Time Qed.

Lemma tm1146: halts_at_trans (TM_from_str "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC1LF_0LE---") c0 (F,1).
Proof. solve_halt 14. Time Qed.

Lemma tm1157: halts_at_trans (TM_from_str "1RB0RA_1LC1LB_1RD0LB_---1RE_1RA0RF_0RC1RE") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1163: halts_at_trans (TM_from_str "1RB1LF_1RC1LC_1RD0RB_1LE0RC_0LA0LD_1LE---") c0 (F,1).
Proof. solve_halt 8. Time Qed.

Lemma tm1175: halts_at_trans (TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_1RF---_0RA1RF") c0 (E,1).
Proof. solve_halt 18. Time Qed.


Lemma tm1179: halts_at_trans (TM_from_str "1RB1LA_1RC0RE_1RD0RF_0LA1RB_1LC1RE_---1LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.




Lemma tm1215: halts_at_trans (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RB_---0RD") c0 (F,0).
Proof. solve_halt 16. Time Qed.

Lemma tm1216: halts_at_trans (TM_from_str "1RB0LD_0LC0RB_1RA1LC_---1LE_1LF0LD_1LB1RD") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1238: halts_at_trans (TM_from_str "1RB1RA_1RC0RD_1LD0LE_---1LC_1RF1LE_1LF0RA") c0 (D,0).
Proof. solve_halt 18. Time Qed.


Lemma tm1247: halts_at_trans (TM_from_str "1RB---_0RC0RA_1RD0LF_1RE0LB_1LC0LC_1RA0LE") c0 (A,1).
Proof. solve_halt 18. Time Qed.







Lemma tm1337: halts_at_trans (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0LF_---1LB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1365: halts_at_trans (TM_from_str "1RB0RD_1LC0RA_---0LD_1RE0LF_1RA1RB_1LB1LF") c0 (C,0).
Proof. solve_halt 15. Time Qed.



Lemma tm1390: halts_at_trans (TM_from_str "1RB0LB_1LC1RD_1RE1RD_0RC1LA_1LF1RC_---1LE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1398: halts_at_trans (TM_from_str "1RB0RF_1LC1RB_1RA0LD_1RA1LE_1LC1LE_---0RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1410: halts_at_trans (TM_from_str "1RB1LA_1RC0LD_0LA0RC_---1LE_1LF0LD_1LC1RD") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1412: halts_at_trans (TM_from_str "1RB0RA_1LC1RC_1LA1LD_0LE1LF_0LF---_0LB1RA") c0 (E,1).
Proof. solve_halt 18. Time Qed.


Lemma tm1429: halts_at_trans (TM_from_str "1RB1RE_1LB0LC_1RD1LC_1RA0RF_1RC0RB_---0RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm1441: halts_at_trans (TM_from_str "1RB0RC_1LA0RA_1RF1LD_0LE---_1LF0LC_0LB0LA") c0 (D,1).
Proof. solve_halt 18. Time Qed.




Lemma tm1452: halts_at_trans (TM_from_str "1RB0LD_1RC1RA_1RD1LC_1LE1LA_0RF0LC_---1RE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1467: halts_at_trans (TM_from_str "1RB1LE_1LC1RF_1LD1LC_1RA1RD_---1LA_0LE0RB") c0 (E,0).
Proof. solve_halt 8. Time Qed.

Lemma tm1473: halts_at_trans (TM_from_str "1RB1LA_0LC0RE_0LF0LD_1LE1LC_1RA1RE_---0LE") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm1487: halts_at_trans (TM_from_str "1RB0LC_1RC0RE_1LD1RB_1LA0LD_1RA0RF_0RB---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1495: halts_at_trans (TM_from_str "1RB1RA_0RC1LE_1LD1RC_0LA0LF_---1LF_0LE0LA") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1497: halts_at_trans (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LA0LE_0LF1LD_---0RC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1498: halts_at_trans (TM_from_str "1RB1LD_1RC1LB_1LA0RF_---1LE_0RF0LB_1RA1RF") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1499: halts_at_trans (TM_from_str "1RB0RE_1RC0RB_1LD1LC_1RE0LC_0RF1RA_---0LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1502: halts_at_trans (TM_from_str "1RB1LA_1RC0RE_1RD1RE_1LD0LA_1LF0RD_---0LE") c0 (F,0).
Proof. solve_halt 8. Time Qed.

Lemma tm1505: halts_at_trans (TM_from_str "1RB0RD_0RC0RE_1LD1RD_0LE0RF_1RA0LD_1LD---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1512: halts_at_trans (TM_from_str "1RB0RE_1RC0RF_1LD0LD_1RA0LA_1LC1RE_---1RD") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1516: halts_at_trans (TM_from_str "1RB0LE_1LC0RC_0RF0RD_1LA1RD_1LA1LE_---1LB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1521: halts_at_trans (TM_from_str "1RB0LE_0RC0RB_1RD1LF_1LA0RD_0LD0LC_1LD---") c0 (F,1).
Proof. solve_halt 15. Time Qed.

Lemma tm1535: halts_at_trans (TM_from_str "1RB1LF_0RC0RB_0LD1LE_1LC1RF_1LA---_1LD0RF") c0 (E,1).
Proof. solve_halt 8. Time Qed.


Lemma tm1544: halts_at_trans (TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LB0LF_1LD0RA_1LD---") c0 (F,1).
Proof. solve_halt 3. Time Qed.



Lemma tm1559: halts_at_trans (TM_from_str "1RB0RF_0LC1RA_1RD1LC_1RD0RE_1LA1RE_---1LB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1567: halts_at_trans (TM_from_str "1RB1LD_1LC1RE_0RA0LB_1LA0LF_0RB0RC_---0RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1573: halts_at_trans (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RF0RE_1LC1RE_---0RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.




Lemma tm1588: halts_at_trans (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1RC1RF_0LA1LA_0LA---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1601: halts_at_trans (TM_from_str "1RB---_0LC0RB_1RF0LD_1LE1LB_1LF0LD_1RD0LA") c0 (A,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1613: halts_at_trans (TM_from_str "1RB1LA_1RC0RE_0RD0RF_0LE0LA_1LD1RE_---1RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1616: halts_at_trans (TM_from_str "1RB0LD_1LB1LC_1RD0LC_0RF1RE_---1RF_0RB0RA") c0 (E,0).
Proof. solve_halt 10. Time Qed.


Lemma tm1622: halts_at_trans (TM_from_str "1RB0LC_1LA1RB_1RD1LC_0LC1RE_1RF0RB_---1RD") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1626: halts_at_trans (TM_from_str "1RB---_1RC0RA_0RD0RA_1RE0RF_1LF0LE_0LB0LE") c0 (A,1).
Proof. solve_halt 10. Time Qed.

Lemma tm1641: halts_at_trans (TM_from_str "1RB1LD_1LC0LC_1RA1LB_1RE0RA_0RF0RD_1RA---") c0 (F,1).
Proof. solve_halt 17. Time Qed.



Lemma tm1663: halts_at_trans (TM_from_str "1RB1LE_0RC0LB_1LD1RC_1LB0RE_---1RF_1RA0RE") c0 (E,0).
Proof. solve_halt 18. Time Qed.




Lemma tm1684: halts_at_trans (TM_from_str "1RB0RD_1RC0RF_0LA1LF_0LE1RA_1LC---_1RD1LC") c0 (E,1).
Proof. solve_halt 8. Time Qed.

Lemma tm1687: halts_at_trans (TM_from_str "1RB---_0LC0LD_1RF1LA_1LB0RE_1RD0RF_1RE0LC") c0 (A,1).
Proof. solve_halt 16. Time Qed.

Lemma tm1692: halts_at_trans (TM_from_str "1RB0RB_1LC1RA_1LA1RD_1LE0LC_0LF0LD_1LC---") c0 (F,1).
Proof. solve_halt 17. Time Qed.

Lemma tm1697: halts_at_trans (TM_from_str "1RB1RF_1LC0RE_1RE0LD_0LC1RB_1RA0RD_---1RE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1700: halts_at_trans (TM_from_str "1RB1RA_1RC0RF_1LD0LC_0RA1LE_1RF1LC_---0RD") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm1705: halts_at_trans (TM_from_str "1RB0RE_0RC0RF_1RD1RE_1LE0LD_1RA0LD_0RC---") c0 (F,1).
Proof. solve_halt 18. Time Qed.


Lemma tm1707: halts_at_trans (TM_from_str "1RB0LC_1RC1RD_1LA0LC_0RE---_0RF0LB_0RA1RF") c0 (D,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1708: halts_at_trans (TM_from_str "1RB1LC_0LA1RB_1LA0RD_1LE1RC_1LF1LB_---0LE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1743: halts_at_trans (TM_from_str "1RB0LE_0RC0RA_0LD1RA_1LA0LB_1LD1LF_1LB---") c0 (F,1).
Proof. solve_halt 18. Time Qed.


Lemma tm1754: halts_at_trans (TM_from_str "1RB0RF_0LC1RE_1LD1RC_0LE1LA_1RA0RC_---0LD") c0 (F,0).
Proof. solve_halt 8. Time Qed.

Lemma tm1759: halts_at_trans (TM_from_str "1RB1LE_1RC1LB_0RD0RD_1LA1RD_1LF0LB_---0LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.






Lemma tm1783: halts_at_trans (TM_from_str "1RB0LE_1RC0RA_0RD0RF_1RE1RA_1LA0LE_0RD---") c0 (F,1).
Proof. solve_halt 18. Time Qed.


Lemma tm1790: halts_at_trans (TM_from_str "1RB0RB_1LC---_0LD1LC_1LE1RF_1RA0LE_1RD0RD") c0 (B,1).
Proof. solve_halt 18. Time Qed.



Lemma tm1797: halts_at_trans (TM_from_str "1RB1LE_1LC1LE_1RD1LB_1RC1RA_1RF0LE_0RC---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1801: halts_at_trans (TM_from_str "1RB1RD_1LC0LC_1RA1LC_1RF0RE_1LB1RE_---0RC") c0 (F,0).
Proof. solve_halt 18. Time Qed.







Lemma tm1843: halts_at_trans (TM_from_str "1RB0LF_1LC0RE_1RD1LC_---0RB_1LE1LA_0LD1LC") c0 (D,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1846: halts_at_trans (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0LB---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1847: halts_at_trans (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LA0LC_0LF---_0LB1LB") c0 (E,1).
Proof. solve_halt 4. Time Qed.

Lemma tm1850: halts_at_trans (TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_1LF0LA_---0LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm1874: halts_at_trans (TM_from_str "1RB1RD_1RC0RF_1LA1LC_1LE1RD_---0LC_1RE0RA") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1879: halts_at_trans (TM_from_str "1RB1LF_1LC0RE_1LA0LD_0RC1LD_1RA1RE_---1LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1894: halts_at_trans (TM_from_str "1RB1RA_1LC0RD_1RA1LB_1RE1RB_0LF0RD_---1LE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm1904: halts_at_trans (TM_from_str "1RB---_0RC0RE_1RD1RB_1LE1RA_0RF0LE_0LD1RF") c0 (A,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1905: halts_at_trans (TM_from_str "1RB1RF_0LC0RD_0LD1LC_1RE0LD_1RF---_1RA0RA") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1911: halts_at_trans (TM_from_str "1RB---_1RC0LD_0RD0RE_1LE0RA_0LF0LE_1RA1LE") c0 (A,1).
Proof. solve_halt 16. Time Qed.


Lemma tm1924: halts_at_trans (TM_from_str "1RB0RA_0RC1RA_0RD---_0LD1LE_1LF0RB_1RB0LF") c0 (C,1).
Proof. solve_halt 15. Time Qed.

Lemma tm1936: halts_at_trans (TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RE---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm1939: halts_at_trans (TM_from_str "1RB1LF_0RC0RF_1LD0RE_1LE0LC_0RA0LD_1RC---") c0 (F,1).
Proof. solve_halt 18. Time Qed.



Lemma tm1970: halts_at_trans (TM_from_str "1RB0LD_0RC1RA_1RD1RF_1LA1LE_0LA1RA_0RB---") c0 (F,1).
Proof. solve_halt 15. Time Qed.

Lemma tm1996: halts_at_trans (TM_from_str "1RB---_1LC0RD_1LD0LB_0RE0LC_1RF1LA_1RC0RA") c0 (A,1).
Proof. solve_halt 18. Time Qed.




Lemma tm2015: halts_at_trans (TM_from_str "1RB0RE_1LC1RB_1RA0LD_1LB1LD_---0RF_0LC0RB") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2016: halts_at_trans (TM_from_str "1RB1LE_1RC1LB_0RD0RD_1LA1RD_1LF0LB_---1LA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2020: halts_at_trans (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RF0RE_1LC1RE_---0RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2028: halts_at_trans (TM_from_str "1RB0LC_1RC1RA_1LD1LA_1RE1LD_---0RF_1RE1RA") c0 (E,0).
Proof. solve_halt 18. Time Qed.



Lemma tm2048: halts_at_trans (TM_from_str "1RB1LD_1LC1RE_0RA0LB_1LA1LF_0RB0RC_---1RC") c0 (F,0).
Proof. solve_halt 18. Time Qed.




Lemma tm2097: halts_at_trans (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RF0RE_1LC1RE_---1RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2104: halts_at_trans (TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RF0RE_0LC0RC_---1RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2110: halts_at_trans (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_---0RC_1RA0LB") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2113: halts_at_trans (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA0LB_1RD0RF_0RA---") c0 (F,1).
Proof. solve_halt 18. Time Qed.



Lemma tm2124: halts_at_trans (TM_from_str "1RB0RC_0LA1RF_0RD---_1RE1RA_1LF0LF_0RD0LE") c0 (C,1).
Proof. solve_halt 18. Time Qed.








Lemma tm2155: halts_at_trans (TM_from_str "1RB0RA_1LC0RA_1LA1LD_0LE1LF_0LF---_0LB1RA") c0 (E,1).
Proof. solve_halt 18. Time Qed.


Lemma tm2162: halts_at_trans (TM_from_str "1RB1LC_1LC0RE_---1LD_1LA0LF_1RA1RE_0RD1LF") c0 (C,0).
Proof. solve_halt 18. Time Qed.



Lemma tm2181: halts_at_trans (TM_from_str "1RB0RF_1RC1RE_1LD1LE_1RA0LE_1RD0LC_0RD---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2198: halts_at_trans (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1RB0RD_0LA0LF_0LD---") c0 (F,1).
Proof. solve_halt 16. Time Qed.


Lemma tm2206: halts_at_trans (TM_from_str "1RB1LD_1RC1RB_0LA0RB_1LF0LE_1LA0LA_---0LB") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2228: halts_at_trans (TM_from_str "1RB0LE_1RC0LC_0RD0RF_1RE0RD_1LA0LE_1RA---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2232: halts_at_trans (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LA_1RA1LF_0LE0RC") c0 (C,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2243: halts_at_trans (TM_from_str "1RB1LD_0RC1RE_1RD0RC_1LA0LD_1RF1RC_1RB---") c0 (F,1).
Proof. solve_halt 16. Time Qed.

Lemma tm2246: halts_at_trans (TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LB0LE_1LF0RA_0RC---") c0 (F,1).
Proof. solve_halt 6. Time Qed.


Lemma tm2265: halts_at_trans (TM_from_str "1RB0RF_1LC1LB_0LD0LB_0RE0LE_1RF---_0RA1RA") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2276: halts_at_trans (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE1RF_1RA0RB_0RC---") c0 (F,1).
Proof. solve_halt 18. Time Qed.



Lemma tm2300: halts_at_trans (TM_from_str "1RB1RD_1RC0RF_1LD---_0RA1LE_0LD0LC_0RA1RA") c0 (C,1).
Proof. solve_halt 18. Time Qed.


Lemma tm2309: halts_at_trans (TM_from_str "1RB0LC_1RC1RA_1LD1LA_1RE1LD_---0RF_0RD1RA") c0 (E,0).
Proof. solve_halt 18. Time Qed.





Lemma tm2335: halts_at_trans (TM_from_str "1RB1RC_1LA0LC_1RD1LC_---0RE_1LF1RE_0LB0LA") c0 (D,0).
Proof. solve_halt 18. Time Qed.




Lemma tm2350: halts_at_trans (TM_from_str "1RB1LA_0RC0RE_1LD0LA_0LA1LC_1RD0RF_---1RC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2351: halts_at_trans (TM_from_str "1RB0RE_1RC1RF_1LD0RA_1RA0LE_0LD1RC_---1RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2386: halts_at_trans (TM_from_str "1RB1RF_1RC0RE_0RD0RA_1LE0LE_0LA0RD_0LD---") c0 (F,1).
Proof. solve_halt 18. Time Qed.


Lemma tm2410: halts_at_trans (TM_from_str "1RB1RE_1LC0RD_1LA1LC_---1RA_1RA0LF_0RA1LF") c0 (D,0).
Proof. solve_halt 8. Time Qed.


Lemma tm2414: halts_at_trans (TM_from_str "1RB0LB_0RC0RF_1RD0RC_1LE0LD_1RA0LD_1RE---") c0 (F,1).
Proof. solve_halt 18. Time Qed.


Lemma tm2426: halts_at_trans (TM_from_str "1RB1LA_1RC0RE_1LD0RF_0LE0LA_1LD1RE_---1RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2428: halts_at_trans (TM_from_str "1RB---_1LC0RE_0LD1LB_1LA1LC_1RF1RB_1LD1RF") c0 (A,1).
Proof. solve_halt 18. Time Qed.


Lemma tm2439: halts_at_trans (TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_0LF0LA_---1LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm2458: halts_at_trans (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1LA1LB_0LA0RA_1RE---") c0 (F,1).
Proof. solve_halt 16. Time Qed.

Lemma tm2460: halts_at_trans (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC1LE_0LF0LB_---0LA") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2478: halts_at_trans (TM_from_str "1RB1LC_0RC0RA_0LD0LB_1LE1LC_1RF1LD_---1RE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2482: halts_at_trans (TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LE1LC_1LA1LF_1RD---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2488: halts_at_trans (TM_from_str "1RB0LC_1LA1RB_1RD1LC_1RE1RF_---1RA_1RD0RB") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2519: halts_at_trans (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_---1RD") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm2526: halts_at_trans (TM_from_str "1RB0RF_1RC0RB_1LD1LC_1RE0LC_---1RA_0RD1RA") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2528: halts_at_trans (TM_from_str "1RB1LC_0LA1RF_0RD1LE_0RB1RD_1LA0LD_---1RE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2532: halts_at_trans (TM_from_str "1RB0LE_1RC1RA_1LD0RB_---1LC_1LA1LF_0LE1RC") c0 (D,0).
Proof. solve_halt 6. Time Qed.



Lemma tm2536: halts_at_trans (TM_from_str "1RB1RA_1LC1RE_---0LD_1RE1LB_0RA0LF_0RC1LF") c0 (C,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2545: halts_at_trans (TM_from_str "1RB1RE_0LC1LB_0RD0LB_1RA0RD_0RF1RC_1RD---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2553: halts_at_trans (TM_from_str "1RB0RF_1RC0RD_1LD0RA_0LE0LC_0RB1LC_1LE---") c0 (F,1).
Proof. solve_halt 18. Time Qed.




Lemma tm2572: halts_at_trans (TM_from_str "1RB1LD_1RC0RB_1LA0RF_0LC0LE_1LD---_1LD0RB") c0 (E,1).
Proof. solve_halt 3. Time Qed.

Lemma tm2586: halts_at_trans (TM_from_str "1RB0LC_1LA1RB_1RD1LC_1RE1RF_---1RA_0RC0RB") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2594: halts_at_trans (TM_from_str "1RB1RA_1RC1LE_1RD1LC_1LE0RA_---1LF_1LD0LC") c0 (E,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2606: halts_at_trans (TM_from_str "1RB1RD_1LC0LC_1RA1LC_1RF0RE_1LB1RE_---1RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2611: halts_at_trans (TM_from_str "1RB1LA_1RC0RD_1LA1RF_1LE1RD_0LA0LA_---1RB") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2614: halts_at_trans (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LE1LA_1RF0LC_---0RE") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2623: halts_at_trans (TM_from_str "1RB0RD_1LC1RD_1RA1LC_0RC1LE_0LF---_1LA0LF") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2625: halts_at_trans (TM_from_str "1RB1RA_1RC1LD_1LB0RA_---1LE_0RA0LF_1RC1LF") c0 (D,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2630: halts_at_trans (TM_from_str "1RB0LF_0LC---_1LF1RD_0RE0RA_1RC0LA_1LE0LF") c0 (B,1).
Proof. solve_halt 6. Time Qed.

Lemma tm2637: halts_at_trans (TM_from_str "1RB1LA_1RC0RD_0LA1RB_1LE1RD_1RE0RF_---1LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.



Lemma tm2652: halts_at_trans (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC1LF_---1LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2662: halts_at_trans (TM_from_str "1RB0LF_1LC1RC_0RA0LD_0LE0RE_0RF0LC_1RC---") c0 (F,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2672: halts_at_trans (TM_from_str "1RB0RC_1LC1LE_1RA1LD_1LA---_1RF0LB_0RA1RE") c0 (D,1).
Proof. solve_halt 18. Time Qed.


Lemma tm2683: halts_at_trans (TM_from_str "1RB1LA_1LB0RC_1LD1RC_0LF1LE_1RA0LA_---1LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2686: halts_at_trans (TM_from_str "1RB0LB_1RC0RB_0LD0RF_1LE1LD_0LA0LB_---0RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2687: halts_at_trans (TM_from_str "1RB1RD_1LC0LB_1RA1LA_0RE1RF_0RF---_0RC1LB") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2688: halts_at_trans (TM_from_str "1RB1LA_1RC0LB_1LD0RE_---1LB_1RF1LB_1RA0RC") c0 (D,0).
Proof. solve_halt 15. Time Qed.


Lemma tm2709: halts_at_trans (TM_from_str "1RB0LD_0LC1RA_1LD1LC_1LE1LA_1RF1RA_---0RE") c0 (F,0).
Proof. solve_halt 18. Time Qed.





Lemma tm2730: halts_at_trans (TM_from_str "1RB1LE_0RC0RA_0LD1RA_1LA0LB_0RE0LF_1LD---") c0 (F,1).
Proof. solve_halt 16. Time Qed.

Lemma tm2733: halts_at_trans (TM_from_str "1RB---_1LC0LC_1RE0LD_0LC0RA_0RB0RF_1RB0RD") c0 (A,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2736: halts_at_trans (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA0LA_1RF---_0RF0RA") c0 (E,1).
Proof. solve_halt 15. Time Qed.


Lemma tm2741: halts_at_trans (TM_from_str "1RB0RF_1LC0RE_1LE0LD_0LC1LD_1RA0LC_0RA---") c0 (F,1).
Proof. solve_halt 16. Time Qed.

Lemma tm2745: halts_at_trans (TM_from_str "1RB1LA_0RC0RC_1LD1RC_1LE0LA_---0LF_0RB1LC") c0 (E,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2758: halts_at_trans (TM_from_str "1RB0RA_1LC1RD_0RD1LB_0RF0LE_1LD1LE_---1RA") c0 (F,0).
Proof. solve_halt 10. Time Qed.


Lemma tm2777: halts_at_trans (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA0RA_---0RF_0RC1LD") c0 (E,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2784: halts_at_trans (TM_from_str "1RB1RD_0RC0LE_1LD1RC_1LE1LB_0RF0LA_1LC---") c0 (F,1).
Proof. solve_halt 18. Time Qed.



Lemma tm2830: halts_at_trans (TM_from_str "1RB0RE_0RC0RD_1LD1RB_1LE0LC_1RF1LD_---1RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2831: halts_at_trans (TM_from_str "1RB1LF_1LC1RB_1LA0LD_1RE1LD_1RE0RB_---1LC") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2839: halts_at_trans (TM_from_str "1RB0RF_0RC0LE_1LC1RD_0RA0LE_1LB0LE_1RA---") c0 (F,1).
Proof. solve_halt 8. Time Qed.


Lemma tm2852: halts_at_trans (TM_from_str "1RB0RD_1RC1RB_1LD0RE_1RF1LC_1RC0LC_---0RA") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2858: halts_at_trans (TM_from_str "1RB1LA_1RC0LF_1RD0RA_0RE0LD_1LA---_1LA1LB") c0 (E,1).
Proof. solve_halt 18. Time Qed.

Lemma tm2864: halts_at_trans (TM_from_str "1RB1LA_1LB0RC_1LD1RC_1LE0LA_---0LF_1RA1LC") c0 (E,0).
Proof. solve_halt 18. Time Qed.


Lemma tm2871: halts_at_trans (TM_from_str "1RB1LF_1RC0LA_1RD0RB_1LE0RC_0LA0LD_1RE---") c0 (F,1).
Proof. solve_halt 16. Time Qed.



Lemma tm2886: halts_at_trans (TM_from_str "1RB1LC_1LC1RF_1LA0RD_1LD1LE_0LB---_0RB0RC") c0 (E,1).
Proof. solve_halt 18. Time Qed.



Lemma tm2896: halts_at_trans (TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LC1LF_---1RC_0LD0LB") c0 (E,0).
Proof. solve_halt 18. Time Qed.





Lemma tm2935: halts_at_trans (TM_from_str "1RB0LE_1RC0RA_1LD0RB_0LE0LC_1RA1LF_1RD---") c0 (F,1).
Proof. solve_halt 16. Time Qed.


Lemma tm2942: halts_at_trans (TM_from_str "1RB0LD_1LC0RE_1RA1LB_0LF1RC_1RD1RB_---1LD") c0 (F,0).
Proof. solve_halt 18. Time Qed.

Lemma tm2944: halts_at_trans (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA0LF_0RF0RD_1LD1RE") c0 (C,0).
Proof. solve_halt 16. Time Qed.

Lemma tm2950: halts_at_trans (TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RA_---1RE") c0 (F,0).
Proof. solve_halt 18. Time Qed.


