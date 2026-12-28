From BusyCoq Require Import Individual62 Eqv_v2 EqvBackSymbol.
Require Import String NArith List.
Local Open Scope nat_scope.
Definition propose_two (x y:TMinf.TM) t u width :=
  match TMinf.multistep_c x t TMinf.c0, TMinf.multistep_c y u TMinf.c0 with
  | Some (i,(l,_,_)),Some (j,_) =>
      (explore x y 32 O [(i,j)],rev (map (fun h => Str_nth h l) (seq O width)))
  | _,_ => ([],[])
  end.
Ltac solve_two n t u width cert :=
  match goal with
  | |- halts ?a c0 <-> halts ?b c0 =>
    let x := constr:(expand a n) in
    let y := constr:(expand b n) in
    let data := eval vm_compute in (propose_two x y t u width) in
    lazymatch data with
    | (?ps,?ls) =>
      apply (prove_pair n a b (joint x y ps false) (joint x y ps true)
         (fun q => fst (at_pair ps q)) (fun q => snd (at_pair ps q))
         (N.pred (N.of_nat (length ps))) ls cert t u);
      vm_compute; reflexivity
    end
  end.

Module TM1401.
Definition tm := TM_from_str "1RB1RD_1RC---_1RD0LE_1LC0RA_0LF1RD_0RB0LD".
Definition tm' := TM_from_str "1RB0LC_1LA0RF_0LD1RB_0RE0LB_1RA---_1RE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEABCD") 684%N 666%N. Qed.
End TM1401.

Module TM1402.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA1RF_1RA1LA_0RA0LA_1RE---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1RA0LD_1RC1LC_0RC0LC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 805%N 663%N. Qed.
End TM1402.

Module TM1403.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF0LB_---1RE".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF0LC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 397%N 1091%N. Qed.
End TM1403.

Module TM1404.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RA_---1RE".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 415%N 1109%N. Qed.
End TM1404.

Module TM1405.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RC1RF_---1LD".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RA1RF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 416%N 1110%N. Qed.
End TM1405.

Module TM1406.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0LA1RF_---0RA".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0LB1RF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 390%N 1150%N. Qed.
End TM1406.

Module TM1407.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0LB_---1LB".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0LC_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 407%N 1167%N. Qed.
End TM1407.

Module TM1408.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0LA0RF_---1LA".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0LB0RF_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 408%N 1168%N. Qed.
End TM1408.

Module TM1409.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA0RF_1RA1LA_0RA0LA_1LA---".
Definition tm' := TM_from_str "1RB1RE_1LC0RF_1RA0LD_1RC1LC_0RC0LC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 883%N 725%N. Qed.
End TM1409.

Module TM1410.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF1RA_---1LB".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF1RB_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 425%N 1185%N. Qed.
End TM1410.

Module TM1411.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0RF1RB_---1LD".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0RF1RC_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 399%N 1225%N. Qed.
End TM1411.

Module TM1412.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0RA1RF_---0RA".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0RB1RF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 400%N 1226%N. Qed.
End TM1412.

Module TM1413.
Definition tm := TM_from_str "1RB0LD_1RC0LC_1LA1RE_1RA1LA_1RF---_0RA0LA".
Definition tm' := TM_from_str "1RB0LB_1LC1RE_1RA0LD_1RC1LC_1RF---_0RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 903%N 747%N. Qed.
End TM1413.

Module TM1414.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0RA0RF_---1LA".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0RB0RF_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 418%N 1244%N. Qed.
End TM1414.

Module TM1415.
Definition tm := TM_from_str "1RB1RD_1LC0RE_1LA1RA_0RB0LD_1RD1RF_0RC---".
Definition tm' := TM_from_str "1LB1RB_1RC1RE_1LA0RD_1RE1RF_0RC0LE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCAEDF") 965%N 722%N. Qed.
End TM1415.

Module TM1416.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_1RF1RB_---1LB".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RF1RC_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 409%N 1301%N. Qed.
End TM1416.

Module TM1417.
Definition tm := TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RB1RE_0RF0LE_0LA---".
Definition tm' := TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RB1RE_0RF0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1417.

Module TM1418.
Definition tm := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---1LB".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1418.

Module TM1419.
Definition tm := TM_from_str "1RB1LC_1LA0RD_1RB1LF_0RA0LE_1RA---_1LD0LA".
Definition tm' := TM_from_str "1RB1LC_1LA0RD_1RB1LF_0RA0LE_1RC---_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1419.

Module TM1420.
Definition tm := TM_from_str "1LB1RC_1RA0LD_1LB1LE_0LA1LC_0LF0RE_0RA---".
Definition tm' := TM_from_str "1LB1RC_1RA0LD_1LB1LE_0LA1LC_0LF0RE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1420.

Module TM1421.
Definition tm := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE0LE_0RB0LA_1LB0LF".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE0LE_0RB0LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1421.

Module TM1422.
Definition tm := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RA_0RB0LA_1LB0LF".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RA_0RB0LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1422.

Module TM1423.
Definition tm := TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LA_---0RD".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1423.

Module TM1424.
Definition tm := TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_---1LD".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1424.

Module TM1425.
Definition tm := TM_from_str "1RB1LC_1LA1RB_1RD1LE_0LB0RD_1LF0LA_1LA---".
Definition tm' := TM_from_str "1RB1LC_1LA1RB_1RD1LF_0LE0RD_1LA---_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1425.

Module TM1426.
Definition tm := TM_from_str "1LB0RC_1RA1LD_1RA1LB_1LE1LF_0LA0LD_---0RE".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_1RA1LC_1LE1LF_0LA0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1426.

Module TM1427.
Definition tm := TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE0RF_0RA0RD_---1RE".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA1RC_1RE0RF_0RA0RD_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1427.

Module TM1428.
Definition tm := TM_from_str "1LB0RC_1RA0LD_1RA0RA_1LE0LD_1LA1LF_1RB---".
Definition tm' := TM_from_str "1LB0RC_1RA0LD_1RA0RA_1LE0LD_1LA1LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1428.

Module TM1429.
Definition tm := TM_from_str "1LB0RC_1RA0LD_1RA0RC_1LE0RB_1LB0LF_0LB---".
Definition tm' := TM_from_str "1LB0RC_1RA0LD_1RA0RC_1LE0RC_1LB0LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1429.

Module TM1430.
Definition tm := TM_from_str "1LB0RC_1RA0LD_1RA0RB_1LE0RB_1LB0LF_0LB---".
Definition tm' := TM_from_str "1LB0RC_1RA0LD_1RA0RB_1LE0RC_1LB0LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1430.

Module TM1431.
Definition tm := TM_from_str "1LB0RC_1RA1LD_0RB1RD_1RA1RE_0RF0LE_0LB---".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_0RB1RD_1RA1RE_0RF0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1431.

Module TM1432.
Definition tm := TM_from_str "1LB0RC_1RA1LD_1RB0RB_0RF1RE_1LB0RD_---0LA".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_1RB0RB_0RF1RE_1LB0RD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1432.

Module TM1433.
Definition tm := TM_from_str "1LB0RC_1RA0LE_1RD0RC_1RB1RF_1LB0LB_1LA---".
Definition tm' := TM_from_str "1LB0RC_1RA0LE_1RD0RC_1RB1RF_1LB0LB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1433.

Module TM1434.
Definition tm := TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RE_0LA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA0LF_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1434.

Module TM1435.
Definition tm := TM_from_str "1RB0LC_1LA0RE_1LD0LB_1LA0LF_1LB0RB_1LC---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0LB_1LA0LF_1LD0RB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1435.

Module TM1436.
Definition tm := TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA0LF_1RB0RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1436.

Module TM1437.
Definition tm := TM_from_str "1LB1RA_1RA1LC_0LC0LD_1RE1LD_1RF0RA_---0RA".
Definition tm' := TM_from_str "1LB1RA_1RA1LC_0LC0LD_1RE1LE_1RF1LE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1437.

Module TM1438.
Definition tm := TM_from_str "1LB---_0RB1RC_0RD1RB_1RE0LF_1LD0RA_1LD0LF".
Definition tm' := TM_from_str "1LB---_0RB1RC_0RD1RB_1RE0LF_1LF0RA_1LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1438.

Module TM1439.
Definition tm := TM_from_str "1LB1RC_1RB0RC_1RD1LE_1LB1LF_1LC0LD_---0RA".
Definition tm' := TM_from_str "1LB1LE_1RB0RC_1RA1LD_1LC0LA_---0RF_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1439.

Module TM1440.
Definition tm := TM_from_str "1LB1RD_0RC0LE_---1LD_1RA0RF_1LD1LE_1RA1RB".
Definition tm' := TM_from_str "1LB1RE_0RC0LF_---1LD_1RA1RB_1RA0RD_1LE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1440.

Module TM1441.
Definition tm := TM_from_str "1LB0RF_0RC---_1RA1LD_0LE0LA_1LC0RA_1RE0RF".
Definition tm' := TM_from_str "1LB0RF_0RC---_1RF1LD_0LE0LA_1LC0RA_1RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1441.

Module TM1442.
Definition tm := TM_from_str "1LB---_0RC0LE_0LA1LD_1RE0RB_1LF0RD_1LB1LA".
Definition tm' := TM_from_str "1LB---_0RC0LE_0LF1LD_1RE0RB_1LF0RD_1LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1442.

Module TM1443.
Definition tm := TM_from_str "1LB0LF_0RC0LE_---1RD_1LB0RA_1LA1RA_1RF0RB".
Definition tm' := TM_from_str "1LB0LF_0RC0LE_---1RD_1LB0RA_1LA1RD_1RF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1443.

Module TM1444.
Definition tm := TM_from_str "1LB0LA_0RC0LA_1RE1RD_0RE---_1RF0RC_1LA1RB".
Definition tm' := TM_from_str "1LB0LA_0RC0LA_1RE1RD_0RE---_1RF0RC_1LB1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1444.

Module TM1445.
Definition tm := TM_from_str "1LB0LA_0RC0RD_1LA1RD_0RE1RE_1LC1RF_---1RD".
Definition tm' := TM_from_str "1LB0LA_0RC0RD_---1RD_0RE1RE_1LF1RC_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1445.

Module TM1446.
Definition tm := TM_from_str "1RB0LF_0LC0RE_---1LD_0LE1LF_1RA---_0LA0RA".
Definition tm' := TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE---_1RB0LF_0LE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1446.

Module TM1447.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RE1RD_1RE---_0RF0LC_1RA1RC".
Definition tm' := TM_from_str "1LB0LB_0RC0LA_1RE1RD_1RE---_0RF0LF_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1447.

Module TM1448.
Definition tm := TM_from_str "1LB0RB_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD0RA".
Definition tm' := TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1448.

Module TM1449.
Definition tm := TM_from_str "1RB1LF_0LC0RB_1RD1LD_1LE---_1LA1RE_1LE0LA".
Definition tm' := TM_from_str "1RB1LF_0LC0RB_1RF1LD_1LE---_1LA1RE_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1449.

Module TM1450.
Definition tm := TM_from_str "1LB0LD_0RC0LE_---1RD_1LE0RF_1LA0LE_1RA---".
Definition tm' := TM_from_str "1LB1RC_0RA0LD_1LD0RF_1LE0LD_1LB0LC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1450.

Module TM1451.
Definition tm := TM_from_str "1RB0RF_0LC1LE_1LE1LD_1RE0LF_1RA0LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC1LE_1LF1LD_1RE0LF_1RA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1451.

Module TM1452.
Definition tm := TM_from_str "1RB0RE_0LC1LE_1LF1LD_1RE0LF_1RA0LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC1LE_1LF1LD_1RE0LF_1RA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1452.

Module TM1453.
Definition tm := TM_from_str "1RB0RE_0LC1LE_1LE1LD_1RE0LF_1RA0LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC1LE_1LF1LD_1RE0LF_1RA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1453.

Module TM1454.
Definition tm := TM_from_str "1RB1RC_0LC0LB_1RE0RD_1LB1RC_1RF---_1RD1LA".
Definition tm' := TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RC_1RF---_1RD1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1454.

Module TM1455.
Definition tm := TM_from_str "1RB0LA_0LC0RD_1LE0RD_1LB0RC_1LF---_1RB1LA".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1LE0RD_1LB0RC_1LF---_1RC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1455.

Module TM1456.
Definition tm := TM_from_str "1LB0RA_0RC0LC_1RE0LD_1RB0LF_1LB1RA_---0LC".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1RE0LD_1RB0LF_1LF1RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1456.

Module TM1457.
Definition tm := TM_from_str "1LB1RC_0RC1LE_1RA0LD_1LC1LF_---1LD_0RC0RF".
Definition tm' := TM_from_str "1LB1LF_0RC0RB_1RE0LD_1LC1LB_1LA1RC_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1457.

Module TM1458.
Definition tm := TM_from_str "1RB0RA_0LC0RA_1LF0RD_1LE---_0LC0LD_1RA1LE".
Definition tm' := TM_from_str "1RB0RA_0LC0RA_1LF0RD_1LE---_0LC0LD_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1458.

Module TM1459.
Definition tm := TM_from_str "1RB1LD_0LC1LD_1RE0LD_1LC0RB_0RF0RA_---0RE".
Definition tm' := TM_from_str "1RB1LD_0LC1LE_1RE0LD_1LC0RB_0RF0RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1459.

Module TM1460.
Definition tm := TM_from_str "1LB0RF_0RC0LE_1RD1LC_1RA0LD_1RD0LD_0RB---".
Definition tm' := TM_from_str "1LB0RF_0RC0LD_1RE1LD_1RE0LE_1RA0LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1460.

Module TM1461.
Definition tm := TM_from_str "1LB0LA_0RC0LE_1RD1RC_1LE0RF_---1LA_0RC1RC".
Definition tm' := TM_from_str "1LB0LA_0RC0LF_0RD1RD_1RE1RD_1LF0RC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1461.

Module TM1462.
Definition tm := TM_from_str "1LB0LA_0RC0LE_1RD1RC_1LE0RF_---1LA_0RC1LB".
Definition tm' := TM_from_str "1LB0LA_0RC0LE_1RD1RC_1LE0RF_---1LA_0RC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1462.

Module TM1463.
Definition tm := TM_from_str "1LB0RB_0RC---_1LD1RC_0LF0RE_0RC1RE_0LA0LE".
Definition tm' := TM_from_str "1LB0RE_0RC---_1LD1RC_0LF0RE_0RC1RE_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1463.

Module TM1464.
Definition tm := TM_from_str "1LB1RE_0RC1LF_1LD0LC_1RA0LC_1LA0RE_---1LE".
Definition tm' := TM_from_str "1LB1RE_0RC1LF_1RA0LD_1LC0LD_1LA0RE_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1464.

Module TM1465.
Definition tm := TM_from_str "1LB1RC_0RC1LE_1LD0RB_1LB0LF_1RA0LC_---0LD".
Definition tm' := TM_from_str "1LB0LF_0RC1LD_1LA0RB_1RE0LC_---1RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1465.

Module TM1466.
Definition tm := TM_from_str "1RB0LB_0LC0RC_1RD1LA_1LE0RA_---0LF_1LC---".
Definition tm' := TM_from_str "1RB0LF_0LC0RC_1RE1LD_1RB0LB_1LA0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1466.

Module TM1467.
Definition tm := TM_from_str "1RB0RF_0LC0RD_1LB1LA_1RE0RC_1LA1RA_---0RC".
Definition tm' := TM_from_str "1RB0RF_0LC0RD_1LB1LA_1RE0RC_1LB1RA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1467.

Module TM1468.
Definition tm := TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LA0RF_0RB0LA".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LF0RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1468.

Module TM1469.
Definition tm := TM_from_str "1RB0LF_0LC1RD_1RD1LA_1LE0RB_1LC1LE_---1LE".
Definition tm' := TM_from_str "1RB0LE_0LC1RD_1RD1LA_1LE0RB_---1LF_1LC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1469.

Module TM1470.
Definition tm := TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0LD_1RA0RF_1RA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1470.

Module TM1471.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0RE_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA1RF_1RA0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1471.

Module TM1472.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1472.

Module TM1473.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1473.

Module TM1474.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1LE---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1474.

Module TM1475.
Definition tm := TM_from_str "1LB0RC_0LC0LD_1LD1RE_1RA0LC_0RF---_1RA0LD".
Definition tm' := TM_from_str "1LB0RC_0LC0LD_1LD1RE_1RA0LC_0RF---_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1475.

Module TM1476.
Definition tm := TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RD_---0LB".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1476.

Module TM1477.
Definition tm := TM_from_str "1RB0RF_0RC0RA_1RD0LE_1LC1RA_1LC1RD_---1RB".
Definition tm' := TM_from_str "1RB0RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1477.

Module TM1478.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD0LA_1LE1RB_0LF0LE_1RB1RD".
Definition tm' := TM_from_str "1RB---_0RC0RA_1RD0LF_1LE1RB_0LF0LE_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1478.

Module TM1479.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD0LF_1LE1RB_1LC0LE_1RB0LE".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1RD0LA_1LA1RB_1LC0LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1479.

Module TM1480.
Definition tm := TM_from_str "1RB---_0RC1RF_1RD0LE_1LE0RA_1LC0LE_0RF1RB".
Definition tm' := TM_from_str "1RB---_0RC1RF_1RD0LE_1LC0RA_1LC0LE_0RF1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1480.

Module TM1481.
Definition tm := TM_from_str "1RB0LE_0RC---_1RD0LA_1LE1RF_1LC0LE_0RC0RA".
Definition tm' := TM_from_str "1RB0LE_0RC---_1RD0LA_1LA1RF_1LC0LE_0RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1481.

Module TM1482.
Definition tm := TM_from_str "1RB---_0RC0LC_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1482.

Module TM1483.
Definition tm := TM_from_str "1RB1RE_0RC0LD_1LD1RA_0LA0RF_1LD---_0RB0LC".
Definition tm' := TM_from_str "1RB1RE_0RC0LD_1LD1RA_0LA0RF_1LD---_0RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1483.

Module TM1484.
Definition tm := TM_from_str "1LB1LE_0LC0RC_1RD1LF_0RA0LB_1RD---_0LD1LE".
Definition tm' := TM_from_str "1LB1LE_0LC0RE_1RD1LF_0RA0LB_1RD---_0LD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1484.

Module TM1485.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA---_0RB0LC_0LC1RE".
Definition tm' := TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA---_0RF0LC_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1485.

Module TM1486.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA---_0RB0LC_0LC1LD".
Definition tm' := TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0LC_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1486.

Module TM1487.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0RA_0LB1LF_1RB---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0RF_0LB1LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1487.

Module TM1488.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RC_0LA0RF".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1488.

Module TM1489.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LF_0RB1RF_0LC---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF1RB_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1489.

Module TM1490.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LF_0RB1RB_0LC---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF1RF_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1490.

Module TM1491.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1RF_0RB0LD_0LE---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LD_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1491.

Module TM1492.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA1LF_0LB1LF_0RC---".
Definition tm' := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1LB_0RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1492.

Module TM1493.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA1LF_0LB1LE_0RC---".
Definition tm' := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1LE_0RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1493.

Module TM1494.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1RF_0RB0LD_0LC---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LD_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1494.

Module TM1495.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA1LF_0LB0RC_0RC---".
Definition tm' := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RC_0RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1495.

Module TM1496.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA1LF_0LB1LB_0RC---".
Definition tm' := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1LF_0RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1496.

Module TM1497.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RF_0LB1LF_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LD_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1497.

Module TM1498.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RF_0LB1LD_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LF_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1498.

Module TM1499.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RF_0LB0RD_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1499.

Module TM1500.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RF_0LB0RC_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RC_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1500.

Module TM1501.
Definition tm := TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA0LF_0RB1RB_0RA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RB_0RA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1501.

Module TM1502.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RF_0LB1LF_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1502.

Module TM1503.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RF_0LB1LD_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LF_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1503.

Module TM1504.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LF_0RB1RB_0RA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RB_0RA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1504.

Module TM1505.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RD_0LB1LF_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1505.

Module TM1506.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RD_0LB1LE_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LE_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1506.

Module TM1507.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RD_0LB1LD_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LF_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1507.

Module TM1508.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RD_0LB0RD_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1508.

Module TM1509.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA0RD_0LB0RC_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1509.

Module TM1510.
Definition tm := TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA0LD_0RB1RB_0RA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RB_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1510.

Module TM1511.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_0LD---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF1RB_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1511.

Module TM1512.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_0LC---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF1RB_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1512.

Module TM1513.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1513.

Module TM1514.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1RB_0LB0RD_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1514.

Module TM1515.
Definition tm := TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1LB_0RB0LC_0RA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB0LC_0RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1515.

Module TM1516.
Definition tm := TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1LB_0RB1RB_0RA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RB_0RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1516.

Module TM1517.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LB_0RB1RF_0LC---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF1RB_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1517.

Module TM1518.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1LE_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LE_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1518.

Module TM1519.
Definition tm := TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB0LD_0RA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB0LF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1519.

Module TM1520.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB0RC_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RC_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1520.

Module TM1521.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1LB_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LB_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1521.

Module TM1522.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA1LB_0LB1LF_0RC---".
Definition tm' := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LF_0LF1LB_0RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1522.

Module TM1523.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0RA_0LB1LF_1RB---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0RF_0LB1LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1523.

Module TM1524.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LA_0RB1RF_0RA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1524.

Module TM1525.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RF_0LB1LF_1RB---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0RF_0LB1LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1525.

Module TM1526.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RF_0LB1LD_1RB---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0RF_0LB1LD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1526.

Module TM1527.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_1RB---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA0RF_0LB1LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1527.

Module TM1528.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1528.

Module TM1529.
Definition tm := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RE_0LD0RA".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RE_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1529.

Module TM1530.
Definition tm := TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RE_0RC0LD_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RF_0RC0LD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1530.

Module TM1531.
Definition tm := TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RB_0RC0LD_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RF_0RC0LD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1531.

Module TM1532.
Definition tm := TM_from_str "1LB0RE_0LC0LE_1RD1LA_0RA1LF_0LC0LD_0RA---".
Definition tm' := TM_from_str "1LB0RE_0LC0LE_1RD1LA_0RA---_0LC0LF_0RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1532.

Module TM1533.
Definition tm := TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0RF_0RC0RD_0LA---".
Definition tm' := TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA---_0RC0RF_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1533.

Module TM1534.
Definition tm := TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RE_0RF0LA_0LA0RB".
Definition tm' := TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RF_0RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1534.

Module TM1535.
Definition tm := TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1LB_0RF0LA_0LA0RB".
Definition tm' := TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1LB_0RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1535.

Module TM1536.
Definition tm := TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1LD---".
Definition tm' := TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1536.

Module TM1537.
Definition tm := TM_from_str "1LB1LC_0LC0RE_1RD1LF_0RA0LB_1RD---_0LD1LE".
Definition tm' := TM_from_str "1LB1LE_0LC0RE_1RD1LF_0RA0LB_1RD---_0LD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1537.

Module TM1538.
Definition tm := TM_from_str "1LB1LC_0LC0RC_1RD1LE_0RA0LB_0LD1LF_1RD---".
Definition tm' := TM_from_str "1LB1LE_0LC0RE_1RD1LF_0RA0LB_1RD---_0LD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1538.

Module TM1539.
Definition tm := TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA0RB_1RB---_0LD0RA".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD1LE_0LA0RB_1RB---_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1539.

Module TM1540.
Definition tm := TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RE_0RA0RB_0LC---".
Definition tm' := TM_from_str "1LB1RC_0LC---_1RD0LE_0RA0RE_0RA0RF_0LC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1540.

Module TM1541.
Definition tm := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA0LE_0RA---_---0LD".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA0LE_0RF---_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1541.

Module TM1542.
Definition tm := TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_---0LF_0LA---".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1542.

Module TM1543.
Definition tm := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RD_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LB_0RD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1543.

Module TM1544.
Definition tm := TM_from_str "1LB0RB_0LC0RF_1RD1LE_0RA0LF_0LD0RB_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RB_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1544.

Module TM1545.
Definition tm := TM_from_str "1LB0RB_0LC0RF_1RD1LE_0RA0LF_0LD0RA_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RB_0LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1545.

Module TM1546.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD1RF_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1RD_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1546.

Module TM1547.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD1RE_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1RD_0RD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1547.

Module TM1548.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD1RD_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1RD_0RD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1548.

Module TM1549.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD1RB_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1RD_0RD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1549.

Module TM1550.
Definition tm := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC1LD_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1550.

Module TM1551.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD0LA_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1RD_0RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1551.

Module TM1552.
Definition tm := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA0LF_0LD1LF_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC1RD_0LD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1552.

Module TM1553.
Definition tm := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_0RD1RD_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1553.

Module TM1554.
Definition tm := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA0LF_0LD1LB_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC1RD_0LD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1554.

Module TM1555.
Definition tm := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_0RD0LB_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1555.

Module TM1556.
Definition tm := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_0RD0LA_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1556.

Module TM1557.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RE_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LD_0RD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1557.

Module TM1558.
Definition tm := TM_from_str "1LB0RB_0LC0RD_1RD1LE_0RA0LF_0LD0RA_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RD_0LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1558.

Module TM1559.
Definition tm := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD1RE_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LE_0RD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1559.

Module TM1560.
Definition tm := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD1RD_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LE_0RD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1560.

Module TM1561.
Definition tm := TM_from_str "1LB0RB_0LC0RB_1RD1LE_0RA0LF_0LD0RB_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RE_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1561.

Module TM1562.
Definition tm := TM_from_str "1LB0RB_0LC0RB_1RD1LE_0RA0LF_0LD0RA_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RE_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1562.

Module TM1563.
Definition tm := TM_from_str "1LB0RB_0LC1LF_1RD1LE_0RA0LB_0LD0RB_0RE---".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA---_0LF0RB_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1563.

Module TM1564.
Definition tm := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RF_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1564.

Module TM1565.
Definition tm := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD0RF_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF0RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1565.

Module TM1566.
Definition tm := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RE_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RE_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1566.

Module TM1567.
Definition tm := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RD_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RF_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1567.

Module TM1568.
Definition tm := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RB_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RB_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1568.

Module TM1569.
Definition tm := TM_from_str "1LB0RB_0LC1LF_1RD1LE_0RA0LB_0LD0RB_0RA---".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA---_0LF0RB_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1569.

Module TM1570.
Definition tm := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD0LA_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF0LA_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1570.

Module TM1571.
Definition tm := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0RB_0RD1RF_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1571.

Module TM1572.
Definition tm := TM_from_str "1LB0RB_0LC1RF_1RD1LE_0RA0LB_0LD0LF_0RA---".
Definition tm' := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA---_0LF0LD_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1572.

Module TM1573.
Definition tm := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0RB_0RD1RD_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RF_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1573.

Module TM1574.
Definition tm := TM_from_str "1LB0RB_0LC1RF_1RD1LE_0RA0LB_0LD1LB_0RA---".
Definition tm' := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA---_0LF1LB_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1574.

Module TM1575.
Definition tm := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RD_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1575.

Module TM1576.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD1RF_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC1RD_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1576.

Module TM1577.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD1RF_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1577.

Module TM1578.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD0RF_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA---_0RF0RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1578.

Module TM1579.
Definition tm := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA0LB_0LD1LF_0LC---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LE_0LC1RD_0LD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1579.

Module TM1580.
Definition tm := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RB_0RD1RF_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1580.

Module TM1581.
Definition tm := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA0LB_0LD0LF_0RA---".
Definition tm' := TM_from_str "1LB0RB_0LC1RF_1RD1LE_0RA---_0LF0LD_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1581.

Module TM1582.
Definition tm := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD1RF_0LB---".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1582.

Module TM1583.
Definition tm := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD1RF_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1583.

Module TM1584.
Definition tm := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD0RF_0LA---".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF0RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1584.

Module TM1585.
Definition tm := TM_from_str "1LB0RB_0LC0LE_1RD1LA_0RA0LF_0RC---_---0LB".
Definition tm' := TM_from_str "1LB0RB_0LC0LE_1RD1LA_0RA0LF_0RF---_1RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1585.

Module TM1586.
Definition tm := TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_---0RF_0RC---".
Definition tm' := TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1586.

Module TM1587.
Definition tm := TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RA_---1LB".
Definition tm' := TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RE_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1587.

Module TM1588.
Definition tm := TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB1RA_0LD0RA_---1RA".
Definition tm' := TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB---_0LF0RA_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1588.

Module TM1589.
Definition tm := TM_from_str "1LB1LA_0LC1RE_1RD1LC_1LB0RF_---1RF_0RE0RA".
Definition tm' := TM_from_str "1LB1LD_0LC1RE_1RD1LC_1LB0RF_---1RF_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1589.

Module TM1590.
Definition tm := TM_from_str "1LB0RE_0LC1RE_1RD0RF_1LB1RC_---0RD_0LA1RA".
Definition tm' := TM_from_str "1LB0RE_0LC1RE_1RD0RF_1LB1RC_---0RD_0LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1590.

Module TM1591.
Definition tm := TM_from_str "1LB1LD_0LC0RE_1RD0LA_1LB---_1RD1RF_0RA1RB".
Definition tm' := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LA_1RA1RF_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1591.

Module TM1592.
Definition tm := TM_from_str "1LB1LD_0LC0RE_1RD0LA_1LB---_1RA1RF_0RA1RB".
Definition tm' := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LA_1RD1RF_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1592.

Module TM1593.
Definition tm := TM_from_str "1LB1LA_0LC0RE_1RD0LA_1LB---_1RD1RF_0RA1RB".
Definition tm' := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LD_1RA1RF_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1593.

Module TM1594.
Definition tm := TM_from_str "1LB1LF_0LC0RE_1RD1LA_1LB0LA_0RD1RE_0LB---".
Definition tm' := TM_from_str "1LB1LF_0LC0RE_1RD1LA_1LB0LD_0RD1RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1594.

Module TM1595.
Definition tm := TM_from_str "1LB0LD_0LC0RE_1RD1LD_1LB1LF_0RA1RE_0LB---".
Definition tm' := TM_from_str "1LB1LF_0LC0RE_1RD1LA_1LB0LD_0RD1RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1595.

Module TM1596.
Definition tm := TM_from_str "1LB0LA_0LC0RE_1RD1LD_1LB1LF_0RA1RE_0LB---".
Definition tm' := TM_from_str "1LB1LF_0LC0RE_1RD1LA_1LB0LD_0RD1RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1596.

Module TM1597.
Definition tm := TM_from_str "1LB1RB_0LC0RA_1RD1LE_1LB0RB_1LC0LF_---1RA".
Definition tm' := TM_from_str "1LB1RB_0LC0RA_1RD1LE_1LB0RB_1LC0LF_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1597.

Module TM1598.
Definition tm := TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RA_1RF0LF_0RC1LD".
Definition tm' := TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1598.

Module TM1599.
Definition tm := TM_from_str "1RB0LD_0RC0LA_1LD0RD_0LE0LF_1RB1LC_0RE---".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA0LE_0RF---_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1599.

Module TM1600.
Definition tm := TM_from_str "1RB0LF_0RC0LA_1LD0RD_0LE1RB_1RB1LC_0LE---".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1600.

Module TM1601.
Definition tm := TM_from_str "1LB1RD_0LC0LB_1RD1RA_0RE0RF_1RA0LC_1RD---".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_1RD1RA_0RE0RF_1RA0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1601.

Module TM1602.
Definition tm := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_0LA0RC_0LA0RE".
Definition tm' := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_0LA0RC_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1602.

Module TM1603.
Definition tm := TM_from_str "1LB0LB_0LC0LF_1RD1LE_0RE0LA_1LB0RB_0RC---".
Definition tm' := TM_from_str "1LB0RB_0LC0LE_1RD1LA_0RA0LF_0RF---_1RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1603.

Module TM1604.
Definition tm := TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RC---".
Definition tm' := TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1604.

Module TM1605.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RF_1RE---_1RA1LF_1LB1RC".
Definition tm' := TM_from_str "1LB---_0LC0LB_1RD0RF_1RE---_1RF1LF_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1605.

Module TM1606.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RA1LF_---1RC".
Definition tm' := TM_from_str "1LB---_0LC0LB_1RD0RF_1RE---_1RF1LF_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1606.

Module TM1607.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LF_1LE---_1LA0LF_1RB1LC".
Definition tm' := TM_from_str "1RB---_0RC0RB_1LD0LF_1LE---_1LF0LF_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1607.

Module TM1608.
Definition tm := TM_from_str "1RB---_0RC0RB_1LD0LF_1LE---_1LF1RE_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RF_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1608.

Module TM1609.
Definition tm := TM_from_str "1LB0LE_0LC0LA_1RD1LF_1RE0RB_1LA0RD_1RE---".
Definition tm' := TM_from_str "1LB0LE_0LC0LA_1RD1LD_1RE---_1LA0RF_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1609.

Module TM1610.
Definition tm := TM_from_str "1LB1RA_0LC0LC_1RD1LC_1RE1RF_---1LC_0RE0RA".
Definition tm' := TM_from_str "1LB1RA_0LC0LC_1RD1LC_1RC1RE_0RF0RA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1610.

Module TM1611.
Definition tm := TM_from_str "1LB0RA_0LC0LB_1RD1RF_1RE0RA_0RC1RA_0LA---".
Definition tm' := TM_from_str "1LB0RA_0LC0LB_1RD1RF_1RE0RA_0RC1RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1611.

Module TM1612.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA1RC".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1612.

Module TM1613.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0RC".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1613.

Module TM1614.
Definition tm := TM_from_str "1LB1RA_0LC0LC_1RD1LC_1LE1RF_---1LC_0RE0RA".
Definition tm' := TM_from_str "1LB1RA_0LC0LC_1RD1LC_1LC1RE_0RF0RA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1614.

Module TM1615.
Definition tm := TM_from_str "1LB1RB_0LC0RA_1RD1LF_1LE0RE_---0RA_1LC1LE".
Definition tm' := TM_from_str "1LB1RB_0LC0RA_1RD1LE_1LB0RF_1LC1LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1615.

Module TM1616.
Definition tm := TM_from_str "1LB1RB_0LC0RA_1RD1LF_1LE0RB_---0RA_1LC1LE".
Definition tm' := TM_from_str "1LB1RB_0LC0RA_1RD1LE_1LB0RB_1LC1LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1616.

Module TM1617.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0RD0RA_1LE0LD_1LA0LF_1LE---".
Definition tm' := TM_from_str "1RB0LE_0RC0RA_0RD0RA_1LE0LF_1LA0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1617.

Module TM1618.
Definition tm := TM_from_str "1LB0RF_0LC---_0LD1LE_1RE1LA_0RA0LE_0RA1LC".
Definition tm' := TM_from_str "1LB0RE_0LC---_0LD1LF_1RE1LA_0RA1LC_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1618.

Module TM1619.
Definition tm := TM_from_str "1RB0LF_0RC---_0RD1RC_1RE0RA_1LE1LF_0LA1LF".
Definition tm' := TM_from_str "1RB0LF_0RC---_0RD1RC_1RE0RA_1LF1LF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1619.

Module TM1620.
Definition tm := TM_from_str "1LB1RA_0LC0RF_0LD0LF_1LE0RE_0RA---_0RA1RF".
Definition tm' := TM_from_str "1LB1RA_0LC0RF_0LD0LF_1LE0RF_0RA---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1620.

Module TM1621.
Definition tm := TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB1RA_1RD---".
Definition tm' := TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB1RE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1621.

Module TM1622.
Definition tm := TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA0LB_0LD0LF_1RA---".
Definition tm' := TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA---_0LF0LD_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1622.

Module TM1623.
Definition tm := TM_from_str "1LB0LA_0LC0RD_0RD1LA_1RB1RE_1RE1RF_1RB---".
Definition tm' := TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB---_1RB1RF_1RF1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1623.

Module TM1624.
Definition tm := TM_from_str "1LB0RF_0LC0LB_0RD1RA_1RD0RE_1LB0RA_---0RE".
Definition tm' := TM_from_str "1LB0RF_0LC0LB_0RD1RE_1RD0RE_1LB0RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1624.

Module TM1625.
Definition tm := TM_from_str "1LB0RF_0LC0LB_0RD1RA_1RD0RE_1LB0RA_---1LC".
Definition tm' := TM_from_str "1LB0RF_0LC0LB_0RD1RE_1RD0RE_1LB0RA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1625.

Module TM1626.
Definition tm := TM_from_str "1RB0RA_0RC0RA_0LD0LF_1LE0RF_1RA1LC_1LC---".
Definition tm' := TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0RF_1RB0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1626.

Module TM1627.
Definition tm := TM_from_str "1RB1RA_0RC0LF_0LD0RA_1LE---_0LA1LB_0LD0RC".
Definition tm' := TM_from_str "1RB1RA_0RC0LF_0LD0RA_1LE---_0LA1LB_0LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1627.

Module TM1628.
Definition tm := TM_from_str "1LB1RD_0LC0LB_1RC0RA_1RE0RA_1RF---_1RA1LC".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_1RC0RA_1RE0RA_1RF---_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1628.

Module TM1629.
Definition tm := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA0RC".
Definition tm' := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1629.

Module TM1630.
Definition tm := TM_from_str "1LB1RA_0LC1LD_1RC0RA_1LB0LE_0LB0LF_---0RA".
Definition tm' := TM_from_str "1LB1RA_0LC1LD_1RC0RA_1LB0LE_0LB0LF_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1630.

Module TM1631.
Definition tm := TM_from_str "1LB1RA_0LC0LC_1RC1LD_1RE1LD_---1RF_1RE0RA".
Definition tm' := TM_from_str "1LB1RA_0LC0LC_1RD1LC_1RC1RE_1RF0RA_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1631.

Module TM1632.
Definition tm := TM_from_str "1RB0RF_0RC0LE_1LC1RD_0RA0LB_1LB0LE_1RA---".
Definition tm' := TM_from_str "1RB0RF_0RC0LE_1LC1RD_0RA0LE_1LB0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1632.

Module TM1633.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LA1RD_1RE0RF_1LF1RD_---0LB".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC0RF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1633.

Module TM1634.
Definition tm := TM_from_str "1LB1RD_0LC0RD_1RA0LE_0RA1RD_1LF1RE_---0LD".
Definition tm' := TM_from_str "1LB1RD_0LC0RA_1RA0LE_0RA1RD_1LF1RE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1634.

Module TM1635.
Definition tm := TM_from_str "1RB1LA_1LC1RC_1LE1RD_0RF0RB_0LA1LE_---1LE".
Definition tm' := TM_from_str "1RB1LA_1LC1RC_1LE1RD_0RE0RB_---1LF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1635.

Module TM1636.
Definition tm := TM_from_str "1LB1RE_1RC0LB_0LC1LD_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_1RC0LB_0LD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1636.

Module TM1637.
Definition tm := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_---1RB_1RF0RB".
Definition tm' := TM_from_str "1LB1RB_1RC1LF_1LE1LD_---0RA_1RE0RB_1LB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1637.

Module TM1638.
Definition tm := TM_from_str "1RB0LC_1LC---_1LA1RD_1LF1RE_0RD1RE_0LA0LD".
Definition tm' := TM_from_str "1RB0LF_1LC---_1LE1RD_0RC1RD_0LA0LC_1LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1638.

Module TM1639.
Definition tm := TM_from_str "1RB1LD_1LC1RE_---1LD_1LA0LA_1LE0RF_0RC1RB".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1639.

Module TM1640.
Definition tm := TM_from_str "1LB0LE_1RC0RE_1LA1RD_1LA1RB_0RD0RF_0LC---".
Definition tm' := TM_from_str "1LB0LE_1RC0RE_1LA1RD_1LA1RB_0RD0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1640.

Module TM1641.
Definition tm := TM_from_str "1LB0LE_1RC0RF_1LA1RD_1LA1RB_0RC1LA_0RD---".
Definition tm' := TM_from_str "1LB0LE_1RC0RF_1LA1RD_1LA1RB_0RD1LA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1641.

Module TM1642.
Definition tm := TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RE_1RF0LA_0LC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LE_1LE1RD_0RB0RE_1RF0LA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1642.

Module TM1643.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LE_1LF0RA_0LB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LB0LE_1LF0RA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1643.

Module TM1644.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LF_1LD0RA_1LD---".
Definition tm' := TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LB0LF_1LD0RA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1644.

Module TM1645.
Definition tm := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_1RB0LE".
Definition tm' := TM_from_str "1LB0RF_1RC0LF_1RE1RD_1RB---_1LB0LA_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1645.

Module TM1646.
Definition tm := TM_from_str "1LB0RC_1RC0LE_---1RD_1LB0RD_---1LF_1LA1RB".
Definition tm' := TM_from_str "1LB1RC_1RA0LD_1LB0RC_---1LE_1LF1RB_1LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1646.

Module TM1647.
Definition tm := TM_from_str "1LB0RF_1RC0LE_0RB1RD_1LB0RA_0LB1RA_---0RD".
Definition tm' := TM_from_str "1LB0RF_1RC0LE_0RB1RD_1LB0RA_0LB1RD_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1647.

Module TM1648.
Definition tm := TM_from_str "1RB0RA_1LC0LE_1LF1LD_1RB0LC_---1RA_1RA1LB".
Definition tm' := TM_from_str "1RB0RA_1LC0LE_1LF1LD_1RB0LC_---1RD_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1648.

Module TM1649.
Definition tm := TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RB1LE_0LD1LC_---1LD".
Definition tm' := TM_from_str "1RB1RA_1LC0RA_---1LD_1RB1LE_0LD1LF_0LC1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1649.

Module TM1650.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1RF1LD_0LE---_0LF1LF_0LB0RA".
Definition tm' := TM_from_str "1RB1LC_1LA0RF_0LD---_0LE1LE_0LB0RF_1RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1650.

Module TM1651.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF0LF_0RB0LA".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE0LE_0RB0LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1651.

Module TM1652.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF1RC_0RB0LA".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RA_0RB0LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1652.

Module TM1653.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LA1RD_0RE---_0RF1RF_0RB1LF".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RE_0RB1LE_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1653.

Module TM1654.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LA1RD_0RE---_0RF0LF_0RB1LF".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE0LE_0RB1LE_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1654.

Module TM1655.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LA1RD_0RE---_0RF0LF_0RB0LA".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE0LE_0RB0LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1655.

Module TM1656.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LA1RD_0RE---_0RF1RC_0RB1LF".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RA_0RB1LE_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1656.

Module TM1657.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LA1RD_0RE---_0RF1RC_0RB0LA".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RA_0RB0LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1657.

Module TM1658.
Definition tm := TM_from_str "1RB0LC_1LC0RA_1RA1LD_0LE1LA_1RC1LF_---1LD".
Definition tm' := TM_from_str "1RB0LF_1LC0RA_---1LD_0LE1LA_1RF1LC_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1658.

Module TM1659.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1RA1LD_0LE0LF_1LC0RF_1LD---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA0RF_1RB0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1659.

Module TM1660.
Definition tm := TM_from_str "1LB0LE_1RC0LF_---1RD_0RE0RA_1LA1RD_0LC1LA".
Definition tm' := TM_from_str "1LB0LC_1RC0LE_1LA1RD_0RC0RA_0LF1LA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1660.

Module TM1661.
Definition tm := TM_from_str "1LB0LE_1RC0LA_1RE1RD_1RE---_0LF0RB_0RC1RA".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_1RE1RD_1RE---_0LF0RB_0RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1661.

Module TM1662.
Definition tm := TM_from_str "1LB0RC_1RC1LC_1LE1RD_1RE0RA_0LA0RF_---1RD".
Definition tm' := TM_from_str "1LB0RF_1RC1LF_---1RD_1RE0RA_0LA0RC_1LE1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1662.

Module TM1663.
Definition tm := TM_from_str "1LB0RA_1RC0LD_1RA0LD_1LE0RC_1LC0LF_0LC---".
Definition tm' := TM_from_str "1LB0RA_1RB0LC_1LE0RD_1RA0LC_1LD0LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1663.

Module TM1664.
Definition tm := TM_from_str "1RB0LD_1LC0RE_1LC0RD_1LA1LD_1RF1LE_---0RC".
Definition tm' := TM_from_str "1RB0RE_1LB0RC_1LD1LC_1RA0LC_1RF1LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1664.

Module TM1665.
Definition tm := TM_from_str "1LB0LC_1RC1LA_1LF0LD_---0RE_1RB0RB_1RE0RB".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF0LD_---0RE_1RB---_1RF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1665.

Module TM1666.
Definition tm := TM_from_str "1LB0LA_1RC0LA_0RF0LD_1RB0RE_1RB---_1RA0RD".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1666.

Module TM1667.
Definition tm := TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0LE_0RB---".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_0LE0RD_1LB0LD_1LA0LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1667.

Module TM1668.
Definition tm := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_1LA---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0RD0LD_1RF0RE_1RB1RA_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1668.

Module TM1669.
Definition tm := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0LA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1669.

Module TM1670.
Definition tm := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1LD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1670.

Module TM1671.
Definition tm := TM_from_str "1LB0RB_1RC0LA_1LF0LD_---1RE_0RB1RE_1RD1LC".
Definition tm' := TM_from_str "1LB0RB_1RC0LA_1LF0LD_---1RE_0RB1RE_1RE1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1671.

Module TM1672.
Definition tm := TM_from_str "1LB0RB_1RC1RF_0RA0LD_1LF1LE_0LB1LC_1RC---".
Definition tm' := TM_from_str "1LB0RF_1RC---_0RA0LD_1LB1LE_0LF1LC_1RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1672.

Module TM1673.
Definition tm := TM_from_str "1LB0RB_1RC1RF_0RA0LD_1LB1LE_0LB1LC_1RC---".
Definition tm' := TM_from_str "1LB0RF_1RC---_0RA0LD_1LF1LE_0LF1LC_1RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1673.

Module TM1674.
Definition tm := TM_from_str "1LB0RB_1RC1RB_0RA0LD_1LF1LE_0LB1LC_1RC---".
Definition tm' := TM_from_str "1LB0RF_1RC---_0RA0LD_1LB1LE_0LF1LC_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1674.

Module TM1675.
Definition tm := TM_from_str "1LB1RC_1RC0LE_0RF0RD_1RA1RA_1LB1RA_---0RA".
Definition tm' := TM_from_str "1LB1RC_1RC0LE_0RF0RD_1RA1RA_1LB1RE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1675.

Module TM1676.
Definition tm := TM_from_str "1RB1LF_1LC0RD_---0LD_1LA0RE_0LA0RB_1RB0LF".
Definition tm' := TM_from_str "1RB1LF_1LC0RD_---0LD_1LA0RE_0LF0RB_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1676.

Module TM1677.
Definition tm := TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RA1RE_1RF1LA_---1RC".
Definition tm' := TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RA1RE_1RF1LB_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1677.

Module TM1678.
Definition tm := TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LA1LE_1LA0RB_---0RA".
Definition tm' := TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LA1LE_1LA0RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1678.

Module TM1679.
Definition tm := TM_from_str "1RB0LA_1LC0RE_0RF0LD_1RA0RB_0RC---_1RA1LD".
Definition tm' := TM_from_str "1RB0LA_1LC0RE_0RF0LD_1RA0RB_0RC---_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1679.

Module TM1680.
Definition tm := TM_from_str "1LB0LE_1RC0LD_1RD0RD_1LA0RC_1LA0LF_0RD---".
Definition tm' := TM_from_str "1LB0LE_1RC0LD_1RD0RD_1LA0RC_1LA0LF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1680.

Module TM1681.
Definition tm := TM_from_str "1RB---_1LC1LF_1RD0LD_0LB0RE_1RC0RE_0RD0LA".
Definition tm' := TM_from_str "1RB---_1LC1LF_1RD0LD_0LB0RE_1RC0RE_0RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1681.

Module TM1682.
Definition tm := TM_from_str "1LB1LE_1RC1RF_1LA0RD_0RB1LE_0LA---_0RA0LF".
Definition tm' := TM_from_str "1LB1LE_1RC1RF_1LD0RD_0RB1LE_0LA---_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1682.

Module TM1683.
Definition tm := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB0RD_---1LF_1RD0LA".
Definition tm' := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB0RE_1RB1LF_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1683.

Module TM1684.
Definition tm := TM_from_str "1LB---_1RC0RE_0LD0RD_1RB1LE_1RF0LA_1RB0RF".
Definition tm' := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB0RE_1RB1LF_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1684.

Module TM1685.
Definition tm := TM_from_str "1LB---_1RC0RE_0LD0RD_1RB1LE_1RF0LA_1RB0RD".
Definition tm' := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB0RE_1RB1LF_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1685.

Module TM1686.
Definition tm := TM_from_str "1LB1LE_1RC0RE_0LA0RD_1RB0RD_1RD0LF_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB0RE_1RB1LF_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1686.

Module TM1687.
Definition tm := TM_from_str "1RB---_1LC0RE_1LE0LD_0LC0RA_0RF0LF_1RB1LA".
Definition tm' := TM_from_str "1RB---_1LC0RE_1LE0LD_0LC0RF_0RF0LF_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1687.

Module TM1688.
Definition tm := TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0LE_0LA0RA_1LD---".
Definition tm' := TM_from_str "1LB---_1RC0LE_1RE0RD_0RC0LE_0LF0RF_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1688.

Module TM1689.
Definition tm := TM_from_str "1LB0LB_1RC1LD_1LE0RD_1RC1RE_0RF0LA_---1LB".
Definition tm' := TM_from_str "1LB0LB_1RC1LD_1LE0RD_1RC1RE_0RF0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1689.

Module TM1690.
Definition tm := TM_from_str "1RB0LA_1LC0RF_1LE0LD_1LC---_1RB1LA_0LA0RB".
Definition tm' := TM_from_str "1RB0LA_1LC0RF_1LE0LD_1LC---_1RB1LA_0LE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1690.

Module TM1691.
Definition tm := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC0LF_1RA0LB_0RB---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC0LF_1RA0LB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1691.

Module TM1692.
Definition tm := TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LA_1LA0LF_---1RB".
Definition tm' := TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LA_1LA0LF_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1692.

Module TM1693.
Definition tm := TM_from_str "1LB0RD_1RC0LE_1LA0RD_1RC1RA_0LF---_0RC1LC".
Definition tm' := TM_from_str "1LB0RC_1RA0LE_1RD1RA_1LA0RC_0LF---_0RD1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1693.

Module TM1694.
Definition tm := TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RF0LB_1RA---".
Definition tm' := TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RF0LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1694.

Module TM1695.
Definition tm := TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RC0LB_1RC---_1LC0RD".
Definition tm' := TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RC0LB_1RC---_1LC0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1695.

Module TM1696.
Definition tm := TM_from_str "1RB1RA_1LC1RE_1RA0LD_1RC1LC_1LD0RF_---1RA".
Definition tm' := TM_from_str "1RB1RA_1LC1RF_1RE0LD_1RC1LC_---1RA_1LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1696.

Module TM1697.
Definition tm := TM_from_str "1LB0LC_1RC0LB_1RC0RD_1LD1LE_0LB1LF_---1LA".
Definition tm' := TM_from_str "1LB0LB_1RB0RC_1LC1LD_0LE1LF_1RB0LE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1697.

Module TM1698.
Definition tm := TM_from_str "1LB1LF_1RC0LB_1RC0RD_1LD1LE_0LB1LA_---0LC".
Definition tm' := TM_from_str "1LB1LF_1RB0RC_1LC1LD_0LE1LA_1RB0LE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1698.

Module TM1699.
Definition tm := TM_from_str "1LB1LF_1RC0RD_1LA0RD_1LD0RE_0RD0LC_0LA---".
Definition tm' := TM_from_str "1LB1LF_1RB0RC_1LC0RD_0RC0LE_1LA---_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1699.

Module TM1700.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE---_1LF1RE_1RA0LB".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE---_1LF1RE_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1700.

Module TM1701.
Definition tm := TM_from_str "1RB0RD_1LC0RA_1LA0LD_0RE0LF_1LB1RA_1LC---".
Definition tm' := TM_from_str "1RB0RD_1LC0RA_1LA0LD_0RE0LF_1LF1RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1701.

Module TM1702.
Definition tm := TM_from_str "1RB0LD_1LC0RA_---0LD_1LE1LA_1RF0RC_1RB1RE".
Definition tm' := TM_from_str "1RB0LC_1LA0RA_1LD1LA_1RE0RF_1RB1RD_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1702.

Module TM1703.
Definition tm := TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE0LA_1RF1LC_---0RA".
Definition tm' := TM_from_str "1RB1LC_1LC0RE_1LF0LD_1LA0LE_1RB1RE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1703.

Module TM1704.
Definition tm := TM_from_str "1RB0LC_1LC0LD_1LA0LD_1LE0RF_1RD0RA_1RE---".
Definition tm' := TM_from_str "1RB0LF_1LB0LC_1LD0RE_1RC0RA_1RD---_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1704.

Module TM1705.
Definition tm := TM_from_str "1LB0LC_1RC1LF_1LA0RD_1RE0LB_1RC0RE_0LA---".
Definition tm' := TM_from_str "1LB0LC_1RC1LF_1LA0RD_1RE0LE_1RC0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1705.

Module TM1706.
Definition tm := TM_from_str "1RB1LD_1LC0RE_---0LD_1LE0RB_1RB1RF_1RB0LA".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_---0LD_1LA0RB_1RB0LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1706.

Module TM1707.
Definition tm := TM_from_str "1RB---_1LC1RD_1RF0LD_1LE0RE_0RB0LB_---0RA".
Definition tm' := TM_from_str "1RB0LC_1LA0RF_1LD0RD_0RE0LE_1LA1RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1707.

Module TM1708.
Definition tm := TM_from_str "1RB0RF_1LC1RD_1RA0LD_1LE0RE_0RB0LB_1RB---".
Definition tm' := TM_from_str "1RB0LC_1LA0RF_1LD0RD_0RE0LE_1LA1RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1708.

Module TM1709.
Definition tm := TM_from_str "1LB0LF_1RC0LC_0LD0RD_1RE1LB_1LA0RB_1LD---".
Definition tm' := TM_from_str "1LB0RF_1RC0LE_0LD0RD_1RA1LF_1LD---_1RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1709.

Module TM1710.
Definition tm := TM_from_str "1RB1LB_1LC0RE_1LF0LD_1RE0LA_1RA1RA_1RA---".
Definition tm' := TM_from_str "1RB1LB_1LC0RF_1LE0LD_1RE0LA_1RA---_1RA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1710.

Module TM1711.
Definition tm := TM_from_str "1LB0RD_1RC1LE_1RA1LC_1LB1RD_1LF0LC_---0RD".
Definition tm' := TM_from_str "1LB1RA_1RC1LF_1RA1LD_1RE1LD_---0RA_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1711.

Module TM1712.
Definition tm := TM_from_str "1RB0LF_1LC---_0RD1RC_1LE1RC_0LA0LD_1LA1RD".
Definition tm' := TM_from_str "1RB0LF_1LC---_1LE1RD_0RC1RD_0LA0LC_1LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1712.

Module TM1713.
Definition tm := TM_from_str "1LB0LA_1RC1LC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1LB0LA_1RB1LC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1713.

Module TM1714.
Definition tm := TM_from_str "1RB1LE_1LC---_1LD1RC_1RF1LE_1LB0LA_0RE0RF".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LC---_0RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1714.

Module TM1715.
Definition tm := TM_from_str "1LB1RE_1RC---_1RD1LC_1LF1RE_1RB0RA_1LC0LF".
Definition tm' := TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RC---_1LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1715.

Module TM1716.
Definition tm := TM_from_str "1RB1LE_1LC---_1LD1RC_1RF1LE_1LB0LA_1RA0RF".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LC---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1716.

Module TM1717.
Definition tm := TM_from_str "1LB1RE_1RC---_1RD1LC_1LF1RE_1RB0RA_0RA0LF".
Definition tm' := TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RC---_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1717.

Module TM1718.
Definition tm := TM_from_str "1LB1RF_1RC0RD_1RD1LC_1LE1RB_0RA0LE_1RC---".
Definition tm' := TM_from_str "1LB1RB_1RC---_1RD1LC_1LF1RE_1RC0RD_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1718.

Module TM1719.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1RD1LC_---0RA_1LD0LF_1RA1LC".
Definition tm' := TM_from_str "1LB1RA_1RC1LF_1RA1LD_1RE1LD_---0RA_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1719.

Module TM1720.
Definition tm := TM_from_str "1LB0RF_1RC0LD_1RA1RC_---0LE_1RA1LE_1LF1RC".
Definition tm' := TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_---0LF_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1720.

Module TM1721.
Definition tm := TM_from_str "1LB0RF_1RC0LD_1RA1RC_---0LE_1RA1LE_1LB1RC".
Definition tm' := TM_from_str "1LB1RC_1RA0LE_1RD1RC_1LB0RA_---0LF_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1721.

Module TM1722.
Definition tm := TM_from_str "1LB0LD_1RC0LE_1LA1RC_1LA1RE_0RD0LF_---1RD".
Definition tm' := TM_from_str "1LB0LE_1RC0LF_---1RD_1LA1RD_1LA1RF_0RE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1722.

Module TM1723.
Definition tm := TM_from_str "1LB0LD_1RC0LE_1LA1RC_1LA1RE_0RD0LF_---1RC".
Definition tm' := TM_from_str "1LB0LE_1RC0LF_---1RD_1LA1RD_1LA1RF_0RE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1723.

Module TM1724.
Definition tm := TM_from_str "1RB0RD_1LC1LC_0LD1LC_1RE0LC_0RF---_0RA1RF".
Definition tm' := TM_from_str "1RB0RD_1LB1LC_0LD1LC_1RE0LC_0RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1724.

Module TM1725.
Definition tm := TM_from_str "1LB0LC_1RC1LA_0RD1RC_1RE1RA_1LF1RC_---0LE".
Definition tm' := TM_from_str "1LB0LD_1RC1LA_1LF1RD_0RE1RD_1RC1RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1725.

Module TM1726.
Definition tm := TM_from_str "1RB---_1LC0RE_0LD1LC_1RA0LD_1RD0RF_0RD1LC".
Definition tm' := TM_from_str "1RB---_1LC0RF_0RE1LD_0LE1LD_1RA0LE_1RE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1726.

Module TM1727.
Definition tm := TM_from_str "1LB1LE_1RC1LF_1LD1RC_---1LE_1LA1RF_0LD0RE".
Definition tm' := TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1727.

Module TM1728.
Definition tm := TM_from_str "1LB0RA_1RC1RC_1LD1RC_1RA1LE_1LF0LD_1LC---".
Definition tm' := TM_from_str "1LB0RA_1RB1RC_1LD1RC_1RA1LE_1LF0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1728.

Module TM1729.
Definition tm := TM_from_str "1RB1LE_1LC0RE_1RD1LC_1RA1LE_0LD1RF_---0RD".
Definition tm' := TM_from_str "1RB1LD_1LC0RD_1RA1LC_0LF1RE_---0RF_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1729.

Module TM1730.
Definition tm := TM_from_str "1LB0LE_1RC0LF_1LD1RC_---0LE_1LA1RF_0RE1LD".
Definition tm' := TM_from_str "1LB0LD_1RC0LE_1LA1RC_1LA1RE_0RD1LF_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1730.

Module TM1731.
Definition tm := TM_from_str "1RB0LC_1LC1RD_1LA0LC_1LE---_0RA1RF_1RE0RF".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE---_0RA1RF_1RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1731.

Module TM1732.
Definition tm := TM_from_str "1RB0LC_1LC1RD_1LA0LC_0RE---_0RF1RF_0RA1LF".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE---_0RF1RF_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1732.

Module TM1733.
Definition tm := TM_from_str "1RB0LC_1LC1RD_1LA0LC_0RE0RF_1RB0LF_1RD---".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE0RF_1RB0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1733.

Module TM1734.
Definition tm := TM_from_str "1RB0LC_1LC1RD_1LA0LC_0RE---_1RF0RE_0RA1RE".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE---_1RF0RE_0RA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1734.

Module TM1735.
Definition tm := TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA0RE_1RF0LC_0LB---".
Definition tm' := TM_from_str "1RB0LC_1LC1RE_1RF0LD_1LA0LD_0RA0RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1735.

Module TM1736.
Definition tm := TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA0RE_1RF0LC_0RA---".
Definition tm' := TM_from_str "1RB0LC_1LC1RE_1RF0LD_1LA0LD_0RA0RC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1736.

Module TM1737.
Definition tm := TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RA0RF_1RD0LC_1RD---".
Definition tm' := TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LA0LD_0RA0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1737.

Module TM1738.
Definition tm := TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0RE_0LC0RF_0LA---".
Definition tm' := TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0RE_0LC0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1738.

Module TM1739.
Definition tm := TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1RB_0RA0RF_1RE---".
Definition tm' := TM_from_str "1RB0LF_1LC1RE_0LD0LC_1RE1RB_0RA0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1739.

Module TM1740.
Definition tm := TM_from_str "1LB1RD_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RE_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1740.

Module TM1741.
Definition tm := TM_from_str "1LB0RD_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB0RE_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1741.

Module TM1742.
Definition tm := TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LD---".
Definition tm' := TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1742.

Module TM1743.
Definition tm := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0RD---".
Definition tm' := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1743.

Module TM1744.
Definition tm := TM_from_str "1LB1LA_1RC1RB_0LD0RC_1LE1LA_1LF0LE_1RA---".
Definition tm' := TM_from_str "1LB1LA_1RC1RB_0LD0RC_1LE1LA_1LF0LE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1744.

Module TM1745.
Definition tm := TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE1RF_1RA---_1RE0RD".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1RA0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1745.

Module TM1746.
Definition tm := TM_from_str "1RB1RB_1LC1RD_1LD0LC_1RE0RA_1RB0RF_1LA---".
Definition tm' := TM_from_str "1RB1RB_1LC1RD_1LD0LC_1RE0RA_1RB0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1746.

Module TM1747.
Definition tm := TM_from_str "1LB1RA_1RC0LD_1RD0RC_1LE0RC_1LA0LF_0LA---".
Definition tm' := TM_from_str "1LB1RA_1RC0LC_1LE0RD_1RC0RD_1LA0LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1747.

Module TM1748.
Definition tm := TM_from_str "1RB0RB_1LC1RE_1LD0LC_1RE1LF_0RA1RE_---0LC".
Definition tm' := TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE1RD_1RB0RB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1748.

Module TM1749.
Definition tm := TM_from_str "1LB0LB_1RC1LE_1RD0RC_1LE0RF_0LA1LE_---1LB".
Definition tm' := TM_from_str "1LB0RF_1RC1LD_1RA0RC_0LE1LD_1LB0LB_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1749.

Module TM1750.
Definition tm := TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE0RB_1RB1LF_---0LC".
Definition tm' := TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LD_1LF0RB_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1750.

Module TM1751.
Definition tm := TM_from_str "1LB1LF_1RC0RF_1RD0RC_1RE0RB_0LA0RC_---0LA".
Definition tm' := TM_from_str "1LB1LE_1RC0RF_0LA0RD_1RB0RD_---0LA_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1751.

Module TM1752.
Definition tm := TM_from_str "1LB1LB_1RC0LF_1RD0RC_1RE0RB_0LA0RC_1LD---".
Definition tm' := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB0RE_1RB1LF_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1752.

Module TM1753.
Definition tm := TM_from_str "1LB0LE_1RC1LD_1RD0RC_0LE0RC_1LA1LF_0LA---".
Definition tm' := TM_from_str "1LB0LE_1RC1LC_0LE0RD_1RC0RD_1LA1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1753.

Module TM1754.
Definition tm := TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0LA---".
Definition tm' := TM_from_str "1LB0LE_1RC1LB_0LE0RD_1RC0RD_1LA1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1754.

Module TM1755.
Definition tm := TM_from_str "1RB0RF_1LC1RF_1LD0LC_0RE0LC_0RA1RE_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC1RF_0RE0LD_1LC0LD_0RA1RE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1755.

Module TM1756.
Definition tm := TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE0RC_0LA1LE_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC1LB_0LE0RD_1RC0RD_0LA1LE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1756.

Module TM1757.
Definition tm := TM_from_str "1LB0LA_1RC0LF_1RD0RC_0LE0RC_1RF1LD_1LA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LF_0LE0RD_1RC0RD_1RF1LC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1757.

Module TM1758.
Definition tm := TM_from_str "1RB0LF_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RE---".
Definition tm' := TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1758.

Module TM1759.
Definition tm := TM_from_str "1RB0LF_1LC1RE_1LD0LC_0RB0LC_0RA0RF_1RE---".
Definition tm' := TM_from_str "1RB0LF_1LC1RE_0RB0LD_1LC0LD_0RA0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1759.

Module TM1760.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RB0LC_0RA1RF_0RE---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_0RB0LD_1LC0LD_0RA1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1760.

Module TM1761.
Definition tm := TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LF_1RD0LA_---1RC".
Definition tm' := TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LF_1RD0LA_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1761.

Module TM1762.
Definition tm := TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE---".
Definition tm' := TM_from_str "1LB0LC_1RC1LE_1LA0RD_1RC0RD_0LD0LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1762.

Module TM1763.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA1LA_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RD1LA_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1763.

Module TM1764.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD1LA".
Definition tm' := TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF---_1RC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1764.

Module TM1765.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LA0RE_1RF---_1RB1LC".
Definition tm' := TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF---_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1765.

Module TM1766.
Definition tm := TM_from_str "1LB1RF_1RC1LE_1RD0RC_1RA---_0LA0LE_1RF0RC".
Definition tm' := TM_from_str "1LB1RC_1RC1LF_1RC0RD_1RE0RD_1RA---_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1766.

Module TM1767.
Definition tm := TM_from_str "1LB0RE_1RC1LF_1RD0RC_0LA0RC_1LF---_0LA0LE".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RC0RD_1LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1767.

Module TM1768.
Definition tm := TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE---_1RB1LE_1RC1RA".
Definition tm' := TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE---_1RF1LE_1RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1768.

Module TM1769.
Definition tm := TM_from_str "1LB---_1RC0LF_1LD0RC_0RE0LA_1LA1RC_0LD0RC".
Definition tm' := TM_from_str "1LB---_1RC0LC_0LE0RD_1LE0RD_0RF0LA_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1769.

Module TM1770.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1LD0RC_1RA1RA_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1LD0RC_1RD1RA_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1770.

Module TM1771.
Definition tm := TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RB1RA_0LF0RA_1LC---".
Definition tm' := TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RB1RA_0LF0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1771.

Module TM1772.
Definition tm := TM_from_str "1LB1LD_1RC0LE_1LA1RB_---1LE_1LB1LF_0RB0RF".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_1RA0LE_---1LE_1LC1LF_0RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1772.

Module TM1773.
Definition tm := TM_from_str "1LB1LE_1RC0RF_1RD1RB_1LE0RE_1RD0LA_---0LA".
Definition tm' := TM_from_str "1LB1LF_1RC0RE_1RD1RB_1LE0RF_---0LA_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1773.

Module TM1774.
Definition tm := TM_from_str "1RB1RE_1LC0LF_1LD1LB_1RE0LC_1LD0RA_---0RA".
Definition tm' := TM_from_str "1RB1RF_1LC0LE_1LD1LB_1RE0LC_---0RA_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1774.

Module TM1775.
Definition tm := TM_from_str "1LB1LF_1RC0LA_1LD1RB_---1LE_---1LA_0RB0RF".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_1RA0LE_---1LE_1LC1LF_0RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1775.

Module TM1776.
Definition tm := TM_from_str "1LB0RE_1RC0LA_1LD1RB_0LF0RE_1RA1LD_---0LD".
Definition tm' := TM_from_str "1LB0RD_1RC0LA_1LA1RB_1RA1LE_0LF0RD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1776.

Module TM1777.
Definition tm := TM_from_str "1RB1LE_1LC1LE_1RD1LB_---1RC_0LB1RF_---0RA".
Definition tm' := TM_from_str "1RB1LF_1LC1LE_1RD1LB_---1RC_0LB1RF_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1777.

Module TM1778.
Definition tm := TM_from_str "1RB0RF_1LC1LE_1RD1LB_---1RC_0LB1RA_1RB1LE".
Definition tm' := TM_from_str "1RB1LF_1LC1LE_1RD1LB_---1RC_0LB1RF_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1778.

Module TM1779.
Definition tm := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RA0RF_---0LC".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RA0RF_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1779.

Module TM1780.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0LB0RF_---0LD".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0LB0RF_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1780.

Module TM1781.
Definition tm := TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RE0LA_1RB0RE_0LC---".
Definition tm' := TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RE0LE_1RB0RE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1781.

Module TM1782.
Definition tm := TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA1LF_0LA0LC_0LB---".
Definition tm' := TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA1LF_0LA0LD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1782.

Module TM1783.
Definition tm := TM_from_str "1LB0LD_1RC0RD_1LA0RB_0RE0LF_1LC1RB_1LA---".
Definition tm' := TM_from_str "1LB0LD_1RC0RD_1LA0RB_0RE0LF_1LF1RB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1783.

Module TM1784.
Definition tm := TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LB0LF_1RB0LC_---0RA".
Definition tm' := TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LB0LF_1RB0LC_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1784.

Module TM1785.
Definition tm := TM_from_str "1LB0LF_1RC0LA_0RD0RB_0RE0RB_1LA0LE_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC0LA_0RD0RB_0RE0RB_1LA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1785.

Module TM1786.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA0LA".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1786.

Module TM1787.
Definition tm := TM_from_str "1RB0RD_1LC0RA_1LD0LB_0LE0LC_1RF1LF_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LC_1RF1LA_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1787.

Module TM1788.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE---".
Definition tm' := TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1788.

Module TM1789.
Definition tm := TM_from_str "1LB1LE_1RC0LD_1RD0RB_0LA0RD_1RB0LF_1RC---".
Definition tm' := TM_from_str "1LB1LF_1RC0LE_1RE0RD_1RC---_0LA0RE_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1789.

Module TM1790.
Definition tm := TM_from_str "1RB1RE_1LC---_1LD0LB_0RA1RF_1LF1RE_1LC0RD".
Definition tm' := TM_from_str "1RB1RF_1LC0RE_1LE0LD_1LC---_0RA1RB_1LB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1790.

Module TM1791.
Definition tm := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RE_1LC0LF_1LC---".
Definition tm' := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC0LF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1791.

Module TM1792.
Definition tm := TM_from_str "1RB0LC_1LC1RE_1RD0LB_1LA0RB_0RF---_1RD0LF".
Definition tm' := TM_from_str "1RB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1792.

Module TM1793.
Definition tm := TM_from_str "1RB0LC_1LC1RE_1RD0LB_1LA0RB_0RF---_1RD0LC".
Definition tm' := TM_from_str "1RB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1793.

Module TM1794.
Definition tm := TM_from_str "1LB0LE_1RC1LF_1LD0RB_0LA0RA_1LC0LE_0RC---".
Definition tm' := TM_from_str "1LB0LE_1RC1LF_1LD0RB_0LA0RE_1LC0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1794.

Module TM1795.
Definition tm := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC1LF_1RB---".
Definition tm' := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC1LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1795.

Module TM1796.
Definition tm := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC0LF_1RA---".
Definition tm' := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1796.

Module TM1797.
Definition tm := TM_from_str "1LB1RA_1RC0LD_---1RA_1RE1LD_0RE1RF_1RC0RA".
Definition tm' := TM_from_str "1LB1RA_1RA0LC_1RD1LC_0RD1RE_1RF0RA_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1797.

Module TM1798.
Definition tm := TM_from_str "1LB1RD_1RC1RE_1LC0LA_1RA0RB_---0LF_---1LA".
Definition tm' := TM_from_str "1LB1LD_1RC1RF_1LC0LD_1LB1RE_1RD0RB_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1798.

Module TM1799.
Definition tm := TM_from_str "1LB1LD_1RC0RD_1RE0LA_1RB0LA_1LC0RF_1RC---".
Definition tm' := TM_from_str "1LB1LD_1RC0RD_1RE0LA_1RB0LA_1LD0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1799.

Module TM1800.
Definition tm := TM_from_str "1RB0LE_1RC0LE_1RD0LB_1LB1RF_1RC1LC_0RA---".
Definition tm' := TM_from_str "1RB0LE_1RC0LE_1RD0LB_1LA1RF_1RC1LC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1800.

Module TM1801.
Definition tm := TM_from_str "1RB0LB_1RC0LE_1RD0LB_1LB1RF_1RC1LC_0RA---".
Definition tm' := TM_from_str "1RB0LE_1RC0LE_1RD0LB_1LA1RF_1RC1LC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1801.

Module TM1802.
Definition tm := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LD1LE_---0LF_1LB1RA".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA1LE_---0LF_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1802.

Module TM1803.
Definition tm := TM_from_str "1LB1RE_1LC1RF_1LD0RB_1RE0LC_---1RF_0RA1RC".
Definition tm' := TM_from_str "1LB1RF_1LC1RE_1LD0RB_1RB0LC_0RA1RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1803.

Module TM1804.
Definition tm := TM_from_str "1LB0LF_1LC0RB_1LD---_1RE0LA_0RB1RE_0LB1RE".
Definition tm' := TM_from_str "1LB0LE_1LC0RB_1LD---_1RE0LA_0LB1RF_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1804.

Module TM1805.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1RF0LE_1LC1LC".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1RF0LE_1LF1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1805.

Module TM1806.
Definition tm := TM_from_str "1LB0LF_1LC---_1LD1RC_1RE1LA_0LF0RE_1RB1LA".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1LC0RF_0LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1806.

Module TM1807.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LA_1LE1RA_0LF0LE_1RF0RD".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LF_1LE1RA_0LF0LE_1RF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1807.

Module TM1808.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD0RA_1RE1LA_0RF0RE_1LF0LD".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD0RF_1RE1LA_0RF0RE_1LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1808.

Module TM1809.
Definition tm := TM_from_str "1LB1RC_1LC0RE_1LD0LC_1RE0LF_1RB0RE_1LA---".
Definition tm' := TM_from_str "1LB1RC_1LC0RE_1LD0LC_1RB0LF_1RB0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1809.

Module TM1810.
Definition tm := TM_from_str "1RB0LE_1RC0RF_1RD1LC_1LE0RA_1LA0LE_0RC---".
Definition tm' := TM_from_str "1RB0LE_1RC0RF_1RD1LC_1LA0RA_1LA0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1810.

Module TM1811.
Definition tm := TM_from_str "1LB0RE_1LC0LF_1LD0RC_1RE1LB_1RA0RE_0LB---".
Definition tm' := TM_from_str "1LB0RE_1LC0LF_1LD0RC_1RA1LB_1RA0RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1811.

Module TM1812.
Definition tm := TM_from_str "1RB1LD_1RC---_1RD0RF_1LE0LF_1RC0LD_0LA0RB".
Definition tm' := TM_from_str "1RB1LD_1RC0LD_1RD0RE_1LB0LE_0LA0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1812.

Module TM1813.
Definition tm := TM_from_str "1RB---_1RC0LF_1RD0RD_1LE0RA_1RC0LB_0LC0LF".
Definition tm' := TM_from_str "1RB---_1RC0LE_1RD0RD_1LB0RA_1RC0LF_0LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1813.

Module TM1814.
Definition tm := TM_from_str "1RB0LD_1RC0RE_1LD0RA_1LA0LA_1RB0RF_0LA---".
Definition tm' := TM_from_str "1RB0LD_1RC0RE_1LD0RA_1LA0LA_1RB0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1814.

Module TM1815.
Definition tm := TM_from_str "1RB1LA_1RC1RE_1LD1RC_---0LA_1RD0RF_1LA1RC".
Definition tm' := TM_from_str "1RB1LA_1RC1RE_1LD1RC_1RB0LA_1RF0RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1815.

Module TM1816.
Definition tm := TM_from_str "1LB0LC_1LC1RE_1RD0LB_1LA0RB_0RF---_1RD0LF".
Definition tm' := TM_from_str "1LB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1816.

Module TM1817.
Definition tm := TM_from_str "1LB0LC_1LC1RE_1RD0LB_1LA0RB_0RF---_1RD0LC".
Definition tm' := TM_from_str "1LB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1817.

Module TM1818.
Definition tm := TM_from_str "1LB---_1LC0LE_1RD0RE_1LB0RC_0RF0LA_1LA1RC".
Definition tm' := TM_from_str "1LB---_1LC0LE_1RD0RE_1LB0RC_0RF0LA_1LD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1818.

Module TM1819.
Definition tm := TM_from_str "1LB0RC_1LC0LA_1RD0RE_1LA0RC_1LE1LF_0LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_1RD0RE_1LD0RC_1LE1LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1819.

Module TM1820.
Definition tm := TM_from_str "1LB1LF_1LC1LA_1RD0RE_1LB0RC_0LB0LA_0LC---".
Definition tm' := TM_from_str "1LB1LF_1LC1LA_1RD0RE_1LB0RC_0LB0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1820.

Module TM1821.
Definition tm := TM_from_str "1LB1RF_1LC0LE_1RD0LB_1RE0RC_0RA0RD_1LC---".
Definition tm' := TM_from_str "1LB1RB_1LC---_1RD0LE_1RF0RC_1LC0LF_0RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1821.

Module TM1822.
Definition tm := TM_from_str "1LB---_1LC0LA_1RD0LB_0RE0RC_0RF0RC_1LB0LA".
Definition tm' := TM_from_str "1LB---_1LC0LA_1RD0LB_0RE0RC_0RF0RC_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1822.

Module TM1823.
Definition tm := TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LC0RA_0RC---".
Definition tm' := TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LE0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1823.

Module TM1824.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_1RB1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_1RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1824.

Module TM1825.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RB1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1825.

Module TM1826.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1RB1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1RE1LB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1826.

Module TM1827.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0LB1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0LE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1827.

Module TM1828.
Definition tm := TM_from_str "1LB---_1LC1RE_1RD1LF_0RE0RD_1LE0LC_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RF_1RD1LF_0RE0RD_1LE0LC_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1828.

Module TM1829.
Definition tm := TM_from_str "1LB---_1LC0RE_1RD1LF_0RE0RD_1LE0LC_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC0RF_1RD1LF_0RE0RD_1LE0LC_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1829.

Module TM1830.
Definition tm := TM_from_str "1RB0RA_1RC1LE_1LD0RA_1LB1RD_1LF0LB_1LD---".
Definition tm' := TM_from_str "1RB0RA_1RC1LF_1LD---_1LE1RD_1RA1LF_1LC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1830.

Module TM1831.
Definition tm := TM_from_str "1LB1RB_1LC0LC_1RD0LA_---0RE_1RF1LE_1LC0RF".
Definition tm' := TM_from_str "1LB1RF_1LC0LC_1RD0LA_---0RE_1RF1LE_1LC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1831.

Module TM1832.
Definition tm := TM_from_str "1RB0RA_1RC1LD_1LD1RA_---0LE_1LF0LE_1LB0RC".
Definition tm' := TM_from_str "1RB0RA_1RC1LF_1LD1RA_1LE0LD_1LB0RC_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1832.

Module TM1833.
Definition tm := TM_from_str "1LB---_1LC0LB_1RD0LA_0LF0RE_1RD0RE_1RA1LD".
Definition tm' := TM_from_str "1LB---_1LC0LB_1RD0LA_1RE0RD_0LF0RD_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1833.

Module TM1834.
Definition tm := TM_from_str "1RB0RF_1RC1LB_1LD0RD_1RA0LE_1LD0LE_0RB---".
Definition tm' := TM_from_str "1RB0RF_1RC1LB_1LD0RE_1LE0LD_1RA0LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1834.

Module TM1835.
Definition tm := TM_from_str "1RB1RF_1RC0RA_1LD1RD_0RA0LE_1LD0LE_0RB---".
Definition tm' := TM_from_str "1RB1RF_1RC0RA_1LD1RE_1LE0LD_0RA0LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1835.

Module TM1836.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RB0LE_1LC0LE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1LA1RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1836.

Module TM1837.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RB0LE_0RC0LE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA1RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1837.

Module TM1838.
Definition tm := TM_from_str "1LB---_1LC0RD_1RD0LD_1LF0RE_0RC0RE_0RF0LA".
Definition tm' := TM_from_str "1LB---_1LC0RE_1RD0LD_1LF0RE_0RC0RE_0RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1838.

Module TM1839.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LB0RE_1RB0RE_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LE_1RB0RD_1LA0LF_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1839.

Module TM1840.
Definition tm := TM_from_str "1RB0RF_1RC1RA_1LD0RD_1RC0LE_1LA1LD_---0LE".
Definition tm' := TM_from_str "1RB0RD_1RC1RA_1LD0RF_---0LE_1LA1LF_1RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1840.

Module TM1841.
Definition tm := TM_from_str "1LB1LA_1LC0LD_1RD0RA_1LB0RE_1RF0RC_---0RB".
Definition tm' := TM_from_str "1LB1LD_1LC0LD_1RD0RA_1LB0RE_1RF0RC_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1841.

Module TM1842.
Definition tm := TM_from_str "1RB1LC_1RC0RB_1LD0LF_1LA1LE_1RC0LD_---1RB".
Definition tm' := TM_from_str "1RB1LC_1RC0RB_1LD0LF_1LA1LE_1RC0LD_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1842.

Module TM1843.
Definition tm := TM_from_str "1LB1RE_1LC0LB_1RD1LC_1LB1RE_1RF0RA_1RC---".
Definition tm' := TM_from_str "1LB---_1LC0LB_1RD1LC_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1843.

Module TM1844.
Definition tm := TM_from_str "1RB---_1RC0LF_0RD0RE_1LB0LA_1LD0RB_1LD0RE".
Definition tm' := TM_from_str "1RB---_1RC0LF_0RD0RE_1LB0LA_1LD0RB_1LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1844.

Module TM1845.
Definition tm := TM_from_str "1LB---_1LC0LA_0LD0RF_1RD1LE_0LB0RC_1RC0RF".
Definition tm' := TM_from_str "1LB---_1LC0LA_0LD0RF_1RD1LE_0LB0RF_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1845.

Module TM1846.
Definition tm := TM_from_str "1RB0RF_1RC0LB_0RD0LB_1LD1RE_0RA1LB_---0LE".
Definition tm' := TM_from_str "1RB0RF_1RC0LB_0RD0LB_1LD1RE_0RA1LC_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1846.

Module TM1847.
Definition tm := TM_from_str "1LB0LF_1LC0RB_0LD0RB_1RD1LE_0LA1RB_---1LB".
Definition tm' := TM_from_str "1LB0LF_1LC0RB_0LD0RB_1RD1LE_0LA1RC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1847.

Module TM1848.
Definition tm := TM_from_str "1RB0LA_1RC1LF_0RD0RC_1LE0LA_1LD0LB_---1RA".
Definition tm' := TM_from_str "1RB0LA_1RC1LF_0RD0RC_1LE0LA_1LD0LB_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1848.

Module TM1849.
Definition tm := TM_from_str "1LB0RE_1LC0LA_0LD0LB_1RE1LF_1RA0RC_1RA---".
Definition tm' := TM_from_str "1LB0RF_1LC0LA_0LD0LB_1RE1LE_1RA---_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1849.

Module TM1850.
Definition tm := TM_from_str "1RB0RA_1RC0RA_0LD1LE_0RA0LC_1LF0RA_1LC---".
Definition tm' := TM_from_str "1RB0RA_1RC0RA_0LD1LE_0RA0LC_1LF0RB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1850.

Module TM1851.
Definition tm := TM_from_str "1LB0RA_1LC1RA_0RD1LF_1RB0LE_1LD0LE_---1LA".
Definition tm' := TM_from_str "1LB0RA_1LC1RA_0RD1LF_1LE0LD_1RB0LD_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1851.

Module TM1852.
Definition tm := TM_from_str "1LB0RC_1LC0LF_0RD1RA_1RA1RE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_0RD1RA_1RF1RE_1LA0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1852.

Module TM1853.
Definition tm := TM_from_str "1LB0RC_1LC0LF_0RD1RA_0RA1RE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_0RD1RA_0RF1RE_1LA0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1853.

Module TM1854.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RF1RE_1LA0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1854.

Module TM1855.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_0RA1RE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD1RA_0RF1RE_1LA0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1855.

Module TM1856.
Definition tm := TM_from_str "1RB---_1RC0RA_0LD1LF_1LA1LE_1RF1LE_1RB0LC".
Definition tm' := TM_from_str "1RB---_1RC0RA_0LD1LF_1LF1LE_1RF1LE_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1856.

Module TM1857.
Definition tm := TM_from_str "1LB---_1LC0LA_0RD1RF_0RA1RE_1LF1RE_1LB0RC".
Definition tm' := TM_from_str "1LB---_1LC0LA_0RD1RF_0RF1RE_1LF1RE_1LB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1857.

Module TM1858.
Definition tm := TM_from_str "1LB1RC_1LC0LA_0RD1RD_1LF1RE_0RD0RC_0LB---".
Definition tm' := TM_from_str "1LB1RE_1LC0LA_0RD1RD_1LF1RE_0RD0RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1858.

Module TM1859.
Definition tm := TM_from_str "1RB0RE_1RC0RF_0LD---_0LD1LE_1RA0LB_1LC1RE".
Definition tm' := TM_from_str "1RB0RE_1RC0RF_0LD---_0LD1LE_1RA0LB_1LD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1859.

Module TM1860.
Definition tm := TM_from_str "1RB0LE_1RC1RF_0LD0RA_0RB1RE_1LA0LC_1RC---".
Definition tm' := TM_from_str "1RB0LE_1RC1RF_0LD0RA_0RF1RE_1LA0LC_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1860.

Module TM1861.
Definition tm := TM_from_str "1LB0LE_1LC1LF_1RC0RD_1LA1RD_1RC1LE_---1LA".
Definition tm' := TM_from_str "1LB0LC_1LC1LF_1RD1LC_1RD0RE_1LA1RE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1861.

Module TM1862.
Definition tm := TM_from_str "1LB1RA_1LC0LF_1RC1LD_1RE1LD_1RE0RA_---0LE".
Definition tm' := TM_from_str "1LB1RA_1LC0LF_1RD1LD_1RE1LD_1RE0RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1862.

Module TM1863.
Definition tm := TM_from_str "1LB1RE_1LC0LB_0RC1LD_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1863.

Module TM1864.
Definition tm := TM_from_str "1LB---_1LC0RD_1RB0LF_1LF1RE_0RC---_1RB0LD".
Definition tm' := TM_from_str "1LB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1864.

Module TM1865.
Definition tm := TM_from_str "1LB0LB_1LC1RD_1RB0LA_0LF1LE_1RB0LD_---0RC".
Definition tm' := TM_from_str "1LB0LB_1LC1RD_1RB0LA_0LF1LE_1RB0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1865.

Module TM1866.
Definition tm := TM_from_str "1RB---_1RC1LD_1LB0RF_1RC1LE_1LF0LB_0RB0LA".
Definition tm' := TM_from_str "1RB---_1RC1LE_1LD0RF_1RC1LB_1LF0LD_0RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1866.

Module TM1867.
Definition tm := TM_from_str "1LB0RA_1LC1RD_1RB0LE_1RB0RB_0LF0LA_---1RD".
Definition tm' := TM_from_str "1LB0RA_1LC1RE_1RD0LF_---1RE_1RB0RB_0LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1867.

Module TM1868.
Definition tm := TM_from_str "1LB0RA_1LC1RD_1RB0LE_1RB0RB_0LF0LA_---1RC".
Definition tm' := TM_from_str "1LB0RA_1LC1RE_1RD0LF_---1RE_1RB0RB_0LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1868.

Module TM1869.
Definition tm := TM_from_str "1LB1RC_1LC0LD_1RA0RC_0LE1LF_1LC0LC_---0LE".
Definition tm' := TM_from_str "1LB0LE_1LC0LC_1RD0RC_1LA1RC_0LB1LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1869.

Module TM1870.
Definition tm := TM_from_str "1LB0RD_1LC0LC_1RA0LD_1LC1RE_0RF---_1RA0LF".
Definition tm' := TM_from_str "1LB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1870.

Module TM1871.
Definition tm := TM_from_str "1LB0RD_1LC0LC_1RA0LD_1LC1RE_0RF---_1RA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1871.

Module TM1872.
Definition tm := TM_from_str "1RB0LD_1RC1RF_1LA0RB_---1LE_1LC1RA_1LA0RF".
Definition tm' := TM_from_str "1RB0LD_1RC1RC_1LA0RC_---1LE_1LF1RA_1LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1872.

Module TM1873.
Definition tm := TM_from_str "1LB0RD_1LC0LF_1RA0LF_1LF1RE_0RC---_1RA0LD".
Definition tm' := TM_from_str "1LB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1873.

Module TM1874.
Definition tm := TM_from_str "1LB0RD_1LC0LF_1RA0LC_1LF1RE_0RC---_1RA0LD".
Definition tm' := TM_from_str "1LB---_1LC1RE_1RD0LB_1LF0RB_0RF---_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1874.

Module TM1875.
Definition tm := TM_from_str "1RB0LD_1RC0RF_1LA1RD_1LE0RE_0RC0LC_1RC---".
Definition tm' := TM_from_str "1RB0RB_1RC---_1LD1RE_1RA0LE_1LF0RF_0RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1875.

Module TM1876.
Definition tm := TM_from_str "1RB0LD_1RC1RF_1LA0LD_1RD0LE_0LD0RA_0RB---".
Definition tm' := TM_from_str "1RB---_1RC1RF_1LC0LD_1RD0LE_0LD0RA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1876.

Module TM1877.
Definition tm := TM_from_str "1RB0LD_1RC0LA_1LA0RE_1LB0LD_1RF---_0RB0RA".
Definition tm' := TM_from_str "1RB0LD_1RC0LA_1LD0RE_1LB0LD_1RF---_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1877.

Module TM1878.
Definition tm := TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE---".
Definition tm' := TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1878.

Module TM1879.
Definition tm := TM_from_str "1RB1LD_1RC0LA_1LA1RE_1LB1LD_---0RF_1LF0RD".
Definition tm' := TM_from_str "1RB1LD_1RC0LA_1LD1RE_1LB1LD_---0RF_1LF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1879.

Module TM1880.
Definition tm := TM_from_str "1RB1LD_1RC0LA_1LA0RB_0LE1LB_1RA1LF_---1LD".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1LD0RB_---1LE_0LF1LB_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1880.

Module TM1881.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LC1LF_---1RD".
Definition tm' := TM_from_str "1LB1RE_1LC0LA_1RD1LF_---1RE_0RA0RB_1LC1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1881.

Module TM1882.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1RD_---1LE".
Definition tm' := TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1882.

Module TM1883.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1LD_---0RD".
Definition tm' := TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1883.

Module TM1884.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1LD_---1RB".
Definition tm' := TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1884.

Module TM1885.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF1RD_---1RB".
Definition tm' := TM_from_str "1LB1RE_1LC0LA_1RD1LD_0LF1RE_0RA0RB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1885.

Module TM1886.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0RF1RB_---1LD".
Definition tm' := TM_from_str "1RB1LE_1RC0RA_1LD0RF_---1LE_0LA0LB_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1886.

Module TM1887.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA0RE_1RF0RA_1LC1LB_1RC---".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA0RE_1RF0RA_1LC1LE_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1887.

Module TM1888.
Definition tm := TM_from_str "1RB0LC_1RC0RF_0LA1RD_1LE0RA_---1LA_---0RB".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_0LD1RE_1RB0LC_1LA0RD_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1888.

Module TM1889.
Definition tm := TM_from_str "1LB1RD_1LC0RE_0RA0LF_0RF1RE_0RB0LB_1LB---".
Definition tm' := TM_from_str "1LB---_1LC0RF_0RD0LA_---1RE_0RA1RF_0RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1889.

Module TM1890.
Definition tm := TM_from_str "1LB1RC_1RA0LD_1LB0RC_---1LE_1LF1RB_1LB0RA".
Definition tm' := TM_from_str "1RB0LD_1RC1RC_1LA0RC_---1LE_1LF1RA_1LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1890.

Module TM1891.
Definition tm := TM_from_str "1LB0LE_1RB0LC_1RD1RC_1LA0RC_1LF1RE_---0LB".
Definition tm' := TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1RD_---0LF_1RF0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1891.

Module TM1892.
Definition tm := TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LC_1LF---_1LD1RF".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RF_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1892.

Module TM1893.
Definition tm := TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LC_1LF---_1LD1RD".
Definition tm' := TM_from_str "1RB---_0RC0RB_1LD0LF_1LE---_1LF1RF_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1893.

Module TM1894.
Definition tm := TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LC_1LF---_1LD0LD".
Definition tm' := TM_from_str "1RB---_0RC0RB_1LD0LF_1LE---_1LF0LF_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1894.

Module TM1895.
Definition tm := TM_from_str "1LB0RD_0RC1LC_1RA0LC_---1RE_1RF1LA_1RA0LB".
Definition tm' := TM_from_str "1RB1LC_1LA0RD_1RB0LC_---1RE_1RF1LB_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1895.

Module TM1896.
Definition tm := TM_from_str "1LB0RB_1RC---_1LF1RD_1LE0RE_0RC0LC_1RA0LD".
Definition tm' := TM_from_str "1RB0LC_1RC0RF_1LD0RD_0RE0LE_1LA1RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1896.

Module TM1897.
Definition tm := TM_from_str "1LB1LD_1RC1RF_1LC0LD_1LB1RE_1RD0RB_---0LA".
Definition tm' := TM_from_str "1RB1LC_1RC0RD_1LD1RB_1RF1RE_---0LA_1LF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1897.

Module TM1898.
Definition tm := TM_from_str "1LB---_1RC1LD_0LC0LD_1RD1RE_1LC0RF_1RA0RE".
Definition tm' := TM_from_str "1RB1LD_1LC0RE_0LC0LD_1RD1RB_1RF0RB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1898.

Module TM1899.
Definition tm := TM_from_str "1LB1RD_1RC0LE_0RC0RD_1LD1LB_1LF0LB_1RA---".
Definition tm' := TM_from_str "1RB---_0RC1RC_1LC1LD_1RE0LF_0RE0RC_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1899.

Module TM1900.
Definition tm := TM_from_str "1LB---_1RC0RB_1LD1RC_1RB1LE_1LF0LD_1LC---".
Definition tm' := TM_from_str "1RB---_1RC0RB_1LD1RC_1RB1LE_1LF0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1900.

Module TM1901.
Definition tm := TM_from_str "1LB---_1RC1LE_1LD0RB_1RF0LB_0LF---_1LD0RC".
Definition tm' := TM_from_str "1RB0LC_0RC0RD_1RD1LE_1LA0RC_0LF---_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1901.

Module TM1902.
Definition tm := TM_from_str "1RB---_1LB1RC_0RD0RC_1LD0RE_1LF0LE_1LA0LE".
Definition tm' := TM_from_str "1RB---_0RC1RC_0RD0RC_1LD0RE_1LF0LE_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1902.

Module TM1903.
Definition tm := TM_from_str "1RB1LE_1LB1RC_---1RD_1RE1RF_1LA0RD_0LE0LF".
Definition tm' := TM_from_str "1RB1LD_1RC1RF_1RD1RE_1LA0RC_0LD0LE_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1903.

Module TM1904.
Definition tm := TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC0RB_0LD0RA".
Definition tm' := TM_from_str "1RB0RC_1RC0LC_0RD0RF_1LE1RB_0LB0RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1904.

Module TM1905.
Definition tm := TM_from_str "1RB0LD_1LC0RF_1LA1RD_1LE0RE_0RC0LC_1RC---".
Definition tm' := TM_from_str "1RB0LF_0RC0RE_0RD0LD_1LA1RF_1RD---_1LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1905.

Module TM1906.
Definition tm := TM_from_str "1RB---_1LC---_1LD1RC_1RF1LE_1LB0LD_1RC0RF".
Definition tm' := TM_from_str "1RB---_1RC0RB_1LD1RC_1RB1LE_1LF0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1906.

Module TM1907.
Definition tm := TM_from_str "1RB---_0LC1RC_1LC1LD_1RE0LF_0RE0RC_1LA0LD".
Definition tm' := TM_from_str "1RB---_0RC1RC_1LC1LD_1RE0LF_0RE0RC_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 5 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1907.

Module TM1908.
Definition tm := TM_from_str "1RB0LE_1LC1RB_0LA1RD_1RF0RB_1RD1LE_1RC---".
Definition tm' := TM_from_str "1LB0LB_1RC1LB_1RF0RD_1LE1RD_0LA1RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1908.

Module TM1909.
Definition tm := TM_from_str "1LB0RD_0RC0LF_1RA1LD_1RE0LE_0LC0RC_1LC---".
Definition tm' := TM_from_str "1LB0RF_1RC0LE_0LD0RD_1RA1LF_1LD---_1RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 5 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1909.

Module TM1910.
Definition tm := TM_from_str "1RB1LD_0LC0RE_1RD0RD_1LA0LD_0RC1RF_---0RC".
Definition tm' := TM_from_str "1RB1LE_0RC0RC_0RD1RF_1RE0RE_1LA0LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 6 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1910.

Module TM1911.
Definition tm := TM_from_str "1LB1RD_1RC---_1LE0LD_1LF0RB_0RA0LF_1LC0LF".
Definition tm' := TM_from_str "1LB1RC_0RA0LD_1LD0RF_1LE0LD_1LB0LC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 5 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1911.

Module TM1912.
Definition tm := TM_from_str "1LB0RD_1LC0RE_1RA1LC_1LE0LC_1LF1RE_---1LD".
Definition tm' := TM_from_str "1RB0RD_1RC1LB_1LA0RF_1LE1RD_---1LF_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 6 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1912.

Module TM1913.
Definition tm := TM_from_str "1LB0RE_0RB0LC_1LD---_1RA1LE_1RF0LF_0LD0RD".
Definition tm' := TM_from_str "1LB0RC_1RA0LF_1RD0LD_0LE0RE_1RA1LC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 6 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1913.

Module TM1914.
Definition tm := TM_from_str "1LB1LF_0RC0RB_1RE0LD_1LC1LB_1LA1RC_---1LD".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_1RA0LE_---1LE_1LC1LF_0RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 6 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1914.

Module TM1915.
Definition tm := TM_from_str "1RB0LE_0LC1RD_1LA0RB_1LA0RD_---1LF_1LC1RA".
Definition tm' := TM_from_str "1RB0LD_1RC1RC_1LA0RC_---1LE_1LF1RA_1LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 7 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1915.

Module TM1916.
Definition tm := TM_from_str "1LB0RE_1RC0LC_0RF1LD_0LB0RA_0RF---_1LD1RB".
Definition tm' := TM_from_str "1RB0RD_1LC1RE_0LE0RA_0RB---_1RF0LF_0RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 5 4 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1916.

Module TM1917.
Definition tm := TM_from_str "1LB0RB_1RC0LD_1RE0LD_0LC1LC_1RA0RF_1RB---".
Definition tm' := TM_from_str "1LB0RE_1RC0LF_1RA0RD_1RE---_1RB0LF_0LB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 6 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1917.

Module TM1918.
Definition tm := TM_from_str "1RB1LD_1LC0RE_1RD0RD_1LA0LD_0RC1RF_---0RC".
Definition tm' := TM_from_str "1RB1LE_0RC0RC_0RD1RF_1RE0RE_1LA0LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 7 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1918.

Module TM1919.
Definition tm := TM_from_str "1RB1LE_0LC1RF_1RE1RD_0LE0LD_1LA0RC_---1RC".
Definition tm' := TM_from_str "1RB1RF_0LC0LB_1LE0RD_1RC1RB_1RA1LC_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 6 4 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1919.

Module TM1920.
Definition tm := TM_from_str "1RB1RF_1LC---_1LE0RD_0RC0LC_0RA0LB_0RB1RD".
Definition tm' := TM_from_str "1LB1RC_0RA0LD_0RD1RF_1LE---_1LB0RF_0RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 7 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1920.

Module TM1921.
Definition tm := TM_from_str "1RB1LC_0LC0RD_1LA0LC_0RE1RF_1RC0RC_---0RE".
Definition tm' := TM_from_str "1RB1LE_0RC0RC_0RD1RF_1RE0RE_1LA0LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 8 4 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1921.

Module TM1922.
Definition tm := TM_from_str "1LB0RB_0LC0LE_1RD1LA_0RA0LF_0RF---_1RD0LB".
Definition tm' := TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LA_1LF0RF_0LC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 8 4 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1922.

Module TM1923.
Definition tm := TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE---_1RB0LF_0LE0RE".
Definition tm' := TM_from_str "1LB1LB_0LC1LF_1RD---_1RE0LF_0LA0RC_0LD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 8 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1923.

Module TM1924.
Definition tm := TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0LC---".
Definition tm' := TM_from_str "1LB0LF_1LC0RC_0LD1RE_1RE1LB_0RB0LA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 9 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1924.

Module TM1925.
Definition tm := TM_from_str "1RB0RD_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LE---".
Definition tm' := TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA0RE_0LF---_1LB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 10 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1925.

Module TM1926.
Definition tm := TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RE---".
Definition tm' := TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LC0RB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 10 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1926.

Module TM1927.
Definition tm := TM_from_str "1LB1RA_0LC1RE_1RB0LD_1RE1LD_1RF0RA_1RB---".
Definition tm' := TM_from_str "1LB1RA_0LC1RE_0LD0LD_1RE1LD_1RF0RA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 9 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1927.

Module TM1928.
Definition tm := TM_from_str "1RB1LD_1RC1RF_1LC0LD_1LB1RE_1RD0RB_---0LA".
Definition tm' := TM_from_str "1LB1LB_1LC1RE_1RD1RF_1LD0LB_1RB0RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 8 8 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1928.

Module TM1929.
Definition tm := TM_from_str "1LB0RC_1RA0LF_1RD0LD_0LE0RE_1RA1LC_1LE---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_1RD0LD_0LE0RE_1RA1LC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 9 8 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1929.

Module TM1930.
Definition tm := TM_from_str "1LB0LB_1RC1LB_1RF0RD_1LE1RD_0LA1RC_1RE---".
Definition tm' := TM_from_str "1LB1RA_0LC1RE_0LD0LD_1RE1LD_1RF0RA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 10 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1930.

Module TM1931.
Definition tm := TM_from_str "1LB0RD_1RC1LC_1RA0LC_---1RE_1RF1LA_1RA0LB".
Definition tm' := TM_from_str "1LB0RD_1LC1LC_1RA0LC_---1RE_1RF1LA_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 11 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1931.

Module TM1932.
Definition tm := TM_from_str "1RB1LD_0RC1RE_0LD0LC_1LA0RF_---1RF_1RD1RC".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0RE_---1RE_1RC1RF_0LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 10 8 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1932.

Module TM1933.
Definition tm := TM_from_str "1RB1LD_1RC0RF_0LD1RE_1RB0LC_1LA0RD_---0RB".
Definition tm' := TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RF0RE_---0RD_0LC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 11 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1933.

Module TM1934.
Definition tm := TM_from_str "1LB1RA_0LC1RE_0RD0LD_1RE1LD_1RF0RA_1RB---".
Definition tm' := TM_from_str "1LB1RA_0LC1RE_0LD0LD_1RE1LD_1RF0RA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 12 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1934.

Module TM1935.
Definition tm := TM_from_str "1RB1LB_1LC1RF_1RE1RD_---0LA_1LE0LB_1RB0RC".
Definition tm' := TM_from_str "1RB1LD_1RC1RF_1LC0LD_1LB1RE_1RD0RB_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 12 8 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1935.

Module TM1936.
Definition tm := TM_from_str "1RB0LC_0LA0RF_1LD0RD_0RE0LE_1LA1RC_1RE---".
Definition tm' := TM_from_str "1RB0LF_1LC0RE_0RD0LD_1LA1RF_1RD---_1LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 13 8 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1936.

Module TM1937.
Definition tm := TM_from_str "1LB1RD_1LC1LF_1LD1LE_1RA0LC_0RD0RE_---1LC".
Definition tm' := TM_from_str "1LB1RD_0LC1LE_0RD0RC_1RA0LF_---1LF_1LD1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 15 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1937.

Module TM1938.
Definition tm := TM_from_str "1RB0LD_1RC---_0LA1RE_1RE1LD_1RB0RF_1LC1RF".
Definition tm' := TM_from_str "1LB1RA_0LC1RE_0LD0LD_1RE1LD_1RF0RA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 14 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1938.

Module TM1939.
Definition tm := TM_from_str "1RB1LC_1LC1RF_1LA0RD_1RC1RE_0LC0LE_---1RD".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0RE_---1RE_1RC1RF_0LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 14 8 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1939.

Module TM1940.
Definition tm := TM_from_str "1RB0RB_1RC---_1LD1RE_1RA0LE_1LF0RF_0RC0LC".
Definition tm' := TM_from_str "1RB0LF_1LC0RE_0RD0LD_1LA1RF_1RD---_1LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 14 8 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1940.

Module TM1941.
Definition tm := TM_from_str "1LB0RC_1RC0LC_0RE0RD_0LE---_1LF1RB_0LB0RA".
Definition tm' := TM_from_str "1RB0RD_1LC1RE_0LE0RA_0RB0RF_1RD0LD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 13 10 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1941.

Module TM1942.
Definition tm := TM_from_str "1RB1RA_1LC1RF_0RA0LD_0LE1LC_1RE0RA_1RC---".
Definition tm' := TM_from_str "1RB---_0RC0LE_1RD1RC_1LB1RA_0LF1LB_1RF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBEFA") 888%N 1016%N. Qed.
End TM1942.

Module TM1943.
Definition tm := TM_from_str "1RB1LD_1LC0RB_0RD1LB_1LF0LE_1RC1LA_1LA---".
Definition tm' := TM_from_str "1RB1LE_1LC0RB_0RE0LD_1LA---_1LD0LF_1RC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 14 14 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1943.

Module TM1944.
Definition tm := TM_from_str "1LB1RC_1LC0LD_1RA1LD_1RF1LE_---0RB_0LC0RC".
Definition tm' := TM_from_str "1LB1RD_0RC0LE_0LD0RD_1RA1LE_1RC1LF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 15 13 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1944.

Module TM1945.
Definition tm := TM_from_str "1LB0LD_1RC1LE_0RE0LA_0LB---_1LF0RF_0LB1RC".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 18 13 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1945.

Module TM1946.
Definition tm := TM_from_str "1LB1RE_0RC0LC_1LD0RB_0RA0LF_0RF1RB_1LC---".
Definition tm' := TM_from_str "1LB---_1LC0RF_0RD0LA_---1RE_0RA1RF_0RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 23 10 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1946.

Module TM1947.
Definition tm := TM_from_str "1LB0LD_1RC1LE_0RE0LA_0LB0LF_1LD0RD_0RB---".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA0LE_0RF---_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 20 15 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1947.

Module TM1948.
Definition tm := TM_from_str "1LB1RE_1RC0LF_---0LD_1LE0LE_1RA0RE_0LD1LC".
Definition tm' := TM_from_str "1LB1RE_0LC0LC_0LD1LF_1LE0LE_1RA0RE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 24 19 7 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1948.

Module TM1949.
Definition tm := TM_from_str "1RB0RF_1RC0LB_1LD0RE_1RE1LB_1LD1RA_---0RC".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_1RD0RF_1RE0LD_1LB0RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBAF") 1030%N 1039%N. Qed.
End TM1949.

Module TM1950.
Definition tm := TM_from_str "1LB1LC_0RA0LC_0LD1LE_1RE1LF_0RF---_0LB0RC".
Definition tm' := TM_from_str "1LB0RB_0LC1LF_1RD1LE_0RA0LB_0LD0RB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1950.

Module TM1951.
Definition tm := TM_from_str "1LB1LC_0RA0LC_0LD1LE_1RE1LF_0RF---_0LB0RC".
Definition tm' := TM_from_str "1LB0RB_0LC1LF_1RD1LE_0RA0LB_0LD0RA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1951.

Module TM1952.
Definition tm := TM_from_str "1LB1LC_0RA0LC_0LD1LE_1RE1LF_0RF---_0LB0RC".
Definition tm' := TM_from_str "1LB0RB_0LC1LF_1RD1LE_0RA0LB_0LD0RA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1952.

Module TM1953.
Definition tm := TM_from_str "1LB1LC_0RA0LC_0LD1LE_1RE1LF_0RF---_0LB0RC".
Definition tm' := TM_from_str "1LB---_0LC1LD_1RD1LE_0RE---_0LF0RB_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1953.

Module TM1954.
Definition tm := TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1RD_1RB1LF_1LC0LE".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LC---_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1954.

Module TM1955.
Definition tm := TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1RD_1RB1LF_1LC0LE".
Definition tm' := TM_from_str "1RB0RF_1LC---_1LD1RC_1RF1LE_1LB0LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1955.

Module TM1956.
Definition tm := TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1RD_1RB1LF_1LC0LE".
Definition tm' := TM_from_str "1RB1RB_1LC---_1LD1RC_1RF1LE_1LB0LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1956.

Module TM1957.
Definition tm := TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1RD_1RB1LF_1LC0LE".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LC---_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1957.

Module TM1958.
Definition tm := TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1RD_1RB1LF_1LC0LE".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LC---_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1958.

Module TM1959.
Definition tm := TM_from_str "1RB1LC_0LA1LE_1RD1LF_---1RE_1LA0RF_1RD1LB".
Definition tm' := TM_from_str "1RB1LC_0LA1LF_0RC1LD_1RE1LB_---1RF_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1959.

Module TM1960.
Definition tm := TM_from_str "1LB1RC_0RA0LD_1LD0RF_1LE0LD_1LB0LC_1RE---".
Definition tm' := TM_from_str "1RB---_1LC0LF_0RE0LD_1LB0LC_0LD1RF_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1960.

Module TM1961.
Definition tm := TM_from_str "1LB1RC_0RA0LD_1LD0RF_1LE0LD_1LB0LC_1RE---".
Definition tm' := TM_from_str "1RB---_1LC0LF_0RD0LC_0LE1RF_1LB0LE_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1961.

Module TM1962.
Definition tm := TM_from_str "1LB1RC_0RA0LD_1LD0RF_1LE0LD_1LB0LC_1RE---".
Definition tm' := TM_from_str "1RB0LE_1LC0RF_1LD0LC_1LE0LB_0RA0LC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1962.

Module TM1963.
Definition tm := TM_from_str "1RB0RC_0LA0RE_1LD0LC_1LA1RA_0RF1RA_---1RB".
Definition tm' := TM_from_str "1RB0RC_0LA0RE_1LD0LC_1LA1RF_0RF1RA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1963.

Module TM1964.
Definition tm := TM_from_str "1RB0LC_0LA1LC_1LA1RD_0RF0RE_0RB1LC_---0RD".
Definition tm' := TM_from_str "1RB0LC_0LA1LC_1LA1RD_0RF0RE_0RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1964.

Module TM1965.
Definition tm := TM_from_str "1RB1LA_0LA1RC_0RB0RD_1RB0RE_1RF0LB_0LB---".
Definition tm' := TM_from_str "1RB1LA_0LA1RC_0RB0RD_1RB0RE_1RF0LB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1965.

Module TM1966.
Definition tm := TM_from_str "1LB1RC_1RA0LD_1RA1RE_---1LE_1LF0RE_0LA0RD".
Definition tm' := TM_from_str "1LB1RC_1RA0LD_1RA1RE_---1LE_1LF0RE_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1966.

Module TM1967.
Definition tm := TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_---0LB_0RA0RB".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_0LB1LA_1RE1RF_---0LC_0RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1967.

Module TM1968.
Definition tm := TM_from_str "1LB1RC_1RA1LD_0RB1RE_1LB0LB_0RF1RA_---1RA".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_0RB1RE_1LB0LB_0RF1RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1968.

Module TM1969.
Definition tm := TM_from_str "1LB1RC_1RA0LD_1LB1LE_0LA1LC_0LF0RE_0RC---".
Definition tm' := TM_from_str "1LB1RC_1RA0LD_1LB1LE_0LA1LC_1LF0RE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1969.

Module TM1970.
Definition tm := TM_from_str "1LB1RC_1RA1LD_0RD---_0RE1RE_0RB0LF_1LB1RD".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RE_0RB0LF_1LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1970.

Module TM1971.
Definition tm := TM_from_str "1LB1RC_1RA1LD_0RD---_0RE1RF_0RB0LA_0RB0RE".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RE_0RB0LF_1LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1971.

Module TM1972.
Definition tm := TM_from_str "1RB1LC_1LA1RE_0RD0LA_---1LB_1LE0RF_0RD1RB".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1972.

Module TM1973.
Definition tm := TM_from_str "1LB1RC_1RA1LE_0LD0RA_---1RB_1RD0LF_0LD1LB".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_1RA0RA_1RF0LE_0LF1LB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1973.

Module TM1974.
Definition tm := TM_from_str "1LB1RC_1RA0LE_1RD1RC_1LB0RA_---0LF_1RD1LF".
Definition tm' := TM_from_str "1LB1RC_1RA0LE_1RD0LD_1LB0RA_---0LF_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1974.

Module TM1975.
Definition tm := TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_---1LD".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1975.

Module TM1976.
Definition tm := TM_from_str "1RB1LC_1LA0LB_1RD1LC_1LB1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1RB1RC_1LA0LB_1RD1LC_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1976.

Module TM1977.
Definition tm := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1977.

Module TM1978.
Definition tm := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1978.

Module TM1979.
Definition tm := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_1RE1LB_0LF1LC_0RD0RE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1979.

Module TM1980.
Definition tm := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1980.

Module TM1981.
Definition tm := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1981.

Module TM1982.
Definition tm := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1982.

Module TM1983.
Definition tm := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB1LA_1LA0LC_0LF1LD_1RE1LB_0RC0RE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1983.

Module TM1984.
Definition tm := TM_from_str "1RB0RC_1LA0LD_1RF1LB_1RE1LD_0LA0RA_---0RE".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_1RF1LB_1RE1LD_1LB0RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1984.

Module TM1985.
Definition tm := TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_0LD---".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1985.

Module TM1986.
Definition tm := TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_1RB---".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1986.

Module TM1987.
Definition tm := TM_from_str "1LB0RC_1RA1LD_1RA1LC_1LE0LF_0LA0LD_---1LE".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_1RA1LC_1LE1LF_0LA0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1987.

Module TM1988.
Definition tm := TM_from_str "1LB0RC_1RA1LD_1RA0RC_0LE---_1LF0LE_0LA1LE".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_1RA0RC_1RE---_0LA1LF_1LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1988.

Module TM1989.
Definition tm := TM_from_str "1LB0RC_1RA0LD_1LA0RA_0LE---_0RC0LF_1LE0LE".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_1LA0RA_1RE---_0RC0LF_1LE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1989.

Module TM1990.
Definition tm := TM_from_str "1LB0RC_1RA1LD_0RB1RD_1RA1RE_0RF0LE_0LD---".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_0RB1RD_1RA1RE_1RF0LE_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1990.

Module TM1991.
Definition tm := TM_from_str "1RB0LC_1LA0RE_0LD---_0RE0LF_1LB0RB_1LD0LD".
Definition tm' := TM_from_str "1RB1LC_1LA0RF_1RD---_0RF0LE_1LD0LD_1LB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1991.

Module TM1992.
Definition tm := TM_from_str "1LB0RC_1RA0LE_0RD---_1RB1RD_0LF0RE_1LB0LF".
Definition tm' := TM_from_str "1LB0RC_1RA1LE_0RD---_1RB1RD_1RF0RF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1992.

Module TM1993.
Definition tm := TM_from_str "1LB0RC_1RA0LE_0RD---_1RB1RD_1LF1LB_1RB0RB".
Definition tm' := TM_from_str "1LB0RC_1RA1LE_0RD---_1RB1RD_1RF0RF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1993.

Module TM1994.
Definition tm := TM_from_str "1LB0RC_1RA0LE_0RD---_1RB1RD_0LF1LB_1LB0LF".
Definition tm' := TM_from_str "1LB0RC_1RA1LE_0RD---_1RB1RD_1RF0RF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1994.

Module TM1995.
Definition tm := TM_from_str "1RB0LC_1LA0RA_1LD1LA_1RE0RF_1RB1RD_---0LC".
Definition tm' := TM_from_str "1RB0LC_1LA0RA_1LD1LA_1RE1RF_1RB1RD_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1995.

Module TM1996.
Definition tm := TM_from_str "1LB0RC_1RA0LE_1RD0RC_1RB0RF_1LB0LB_0RC---".
Definition tm' := TM_from_str "1LB0RC_1RA0LE_1RD0RC_1RB1RF_1LB0LB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1996.

Module TM1997.
Definition tm := TM_from_str "1LB0RC_1RA0LA_1LD1RC_0LE1RA_1LF1RE_---1LB".
Definition tm' := TM_from_str "1LB0RC_1RA0LA_1LD1RC_0LE0RF_1LF1RE_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1997.

Module TM1998.
Definition tm := TM_from_str "1LB1RB_1RA0RC_1RE1LD_0LC1LB_1RF0RA_---0RC".
Definition tm' := TM_from_str "1LB1RB_1RA0RC_1RF1LD_0LC0RE_---1LA_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1998.

Module TM1999.
Definition tm := TM_from_str "1LB1RB_1RA0RC_1RE1LD_0LC1LB_1RF0RA_---1LA".
Definition tm' := TM_from_str "1LB1RB_1RA0RC_1RF1LD_0LC0RE_---1LA_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM1999.

Module TM2000.
Definition tm := TM_from_str "1LB0RB_1RA0LC_1RD1LC_0RE1LB_1RF1LE_---1RA".
Definition tm' := TM_from_str "1LB0RB_1RA0LC_1RD1LC_0RE0LF_1RF1LE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2000.

Module TM2001.
Definition tm := TM_from_str "1LB0RB_1RA1LC_0RD0LB_1RF1RE_0LF1RA_---1RD".
Definition tm' := TM_from_str "1LB0RB_1RA1LC_0RD0LB_0LD1RE_1RF1RA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2001.

Module TM2002.
Definition tm := TM_from_str "1LB1RA_1RA0LC_1RD1LC_0LA1RE_1RF0RA_---1RD".
Definition tm' := TM_from_str "1LB1RA_1RA0LC_1RD1LC_1LB1RE_1RF0RA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2002.

Module TM2003.
Definition tm := TM_from_str "1RB1RD_0LB1RC_0LA1RA_1LE0RC_---1LF_1RC0LD".
Definition tm' := TM_from_str "1RB1RC_0LA1RF_1LD0RF_---1LE_1RF0LC_0LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2003.

Module TM2004.
Definition tm := TM_from_str "1RB1LE_0LB1RC_1LD1LF_1LA1RD_1LC0LA_---0RB".
Definition tm' := TM_from_str "1RB1LD_1LC1RE_1LA1RC_1LE0LA_1LC1LF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2004.

Module TM2005.
Definition tm := TM_from_str "1RB1LE_0LB1RC_1LD1LF_1LA1RD_1LC0LA_---0RB".
Definition tm' := TM_from_str "1RB1LD_1RC1RE_1LA1RC_1LE0LA_1LC1LF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2005.

Module TM2006.
Definition tm := TM_from_str "1RB0RA_0LB1LC_0LD1LF_0LE---_1RA1LD_1RA1LE".
Definition tm' := TM_from_str "1RB0RA_0LB1LC_0LD1LF_0LE---_1RA1LD_0RF1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2006.

Module TM2007.
Definition tm := TM_from_str "1RB1LA_0LB0RC_1LD1RC_1LA1LE_1LF0LA_---0LD".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_1LA1LE_1LF0LA_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2007.

Module TM2008.
Definition tm := TM_from_str "1RB0LC_1LB1RC_0RE1RD_1LE0RC_---0LF_1RA1LF".
Definition tm' := TM_from_str "1RB1LE_1LB1RC_0RE1RD_1LE0RC_---0LF_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2008.

Module TM2009.
Definition tm := TM_from_str "1LB0LB_1RB1RC_1LD0RC_0LF1LE_---1LF_0LB0LA".
Definition tm' := TM_from_str "1LB0RD_1RB1RC_1LD0RC_0LF1LE_---1LF_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2009.

Module TM2010.
Definition tm := TM_from_str "1LB0LF_1RB0LC_1LD0RD_1RE0LA_1RC0RE_1LD---".
Definition tm' := TM_from_str "1LB1LF_1RB0LC_1LD0RD_1RE0LA_1RC0RE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2010.

Module TM2011.
Definition tm := TM_from_str "1LB1RC_1RB0LC_0LF0RD_0RE---_1RA1RC_0LB0RA".
Definition tm' := TM_from_str "1LB1RC_1RB0LC_0LF0RD_0RE---_1RA1RC_0LB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2011.

Module TM2012.
Definition tm := TM_from_str "1RB0RE_1LB0LC_1LA1RD_1RC0RA_---0LF_1LC---".
Definition tm' := TM_from_str "1RB1RE_1LB0LC_1LA1RD_1RC0RA_---0LF_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2012.

Module TM2013.
Definition tm := TM_from_str "1LB0LA_1RB0RC_1LA1RD_1RD1RE_0RF---_0LF1RC".
Definition tm' := TM_from_str "1LB0LA_1RB0RC_1LA1RD_1LF1RE_0RF---_0LF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2013.

Module TM2014.
Definition tm := TM_from_str "1LB0LA_1RB0RC_1LA1RD_1LF1RE_0RF---_0LC1RC".
Definition tm' := TM_from_str "1LB0LA_1RB0RC_1LA1RD_1LF1RE_0RF---_0LF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2014.

Module TM2015.
Definition tm := TM_from_str "1LB0LA_1RB0RC_1LA1RD_1RD1RE_0RF---_0LC1RC".
Definition tm' := TM_from_str "1LB0LA_1RB0RC_1LA1RD_1LF1RE_0RF---_0LF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2015.

Module TM2016.
Definition tm := TM_from_str "1LB1LE_1RB0RC_0RD0LA_1LD1RA_---0LF_1LC1RA".
Definition tm' := TM_from_str "1LB1LE_1RB0RC_0RD0LA_1LD1RA_---0LF_1LC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2016.

Module TM2017.
Definition tm := TM_from_str "1LB0RF_1RB0RC_1LD0RA_0LE0LD_0RB1RC_---0RC".
Definition tm' := TM_from_str "1LB0RF_1RB0RC_1LD0RA_0LE0LD_0RB1RC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2017.

Module TM2018.
Definition tm := TM_from_str "1RB0RC_1LB1RA_1LD---_0LD0LE_0RF0RE_1LE0RA".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2018.

Module TM2019.
Definition tm := TM_from_str "1RB0RC_1LB1RA_1LD---_0LD0LE_0RF0RE_0RA---".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2019.

Module TM2020.
Definition tm := TM_from_str "1RB1LC_1LB1RA_0LD0RA_0RA0LE_---0LF_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_0LD0RA_0RA0LE_---0LF_0RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2020.

Module TM2021.
Definition tm := TM_from_str "1RB1RC_1LB1RA_1LD---_0RA0LE_0LE0LF_0RD0RF".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2021.

Module TM2022.
Definition tm := TM_from_str "1RB1LE_0LC0RB_0RA1RD_1LA0RF_0LD0LF_1LE---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA0RF_1RB0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2022.

Module TM2023.
Definition tm := TM_from_str "1RB0LE_0LC0RF_1RE1RD_0RB---_1LA0LC_0LA0RC".
Definition tm' := TM_from_str "1RB0LE_0LC0RF_1RE1RD_0RB---_1LA0LC_1LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2023.

Module TM2024.
Definition tm := TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0RD1RD".
Definition tm' := TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF1LD_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2024.

Module TM2025.
Definition tm := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0LE_0RA1RA_---1LA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2025.

Module TM2026.
Definition tm := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC1LB_0RA1RA_---1LA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2026.

Module TM2027.
Definition tm := TM_from_str "1LB0LF_0RC1LF_1RE1LD_1LC---_1RA0RE_0LA0RC".
Definition tm' := TM_from_str "1LB0LC_1RB1LC_0LA0RD_1RF1LE_1LD---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2027.

Module TM2028.
Definition tm := TM_from_str "1RB1LC_0LC---_0LA1RD_1RC0RE_0RF1RF_1LB0LA".
Definition tm' := TM_from_str "1RB1LC_0LC---_1LE1RD_1RC0RE_0RF1RF_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2028.

Module TM2029.
Definition tm := TM_from_str "1RB0LE_0LC1RC_1RE1RD_0LD0RB_1LF1RB_---1LA".
Definition tm' := TM_from_str "1RB1RC_0LA1RF_1LD0RF_---1LE_1RF0LC_0LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2029.

Module TM2030.
Definition tm := TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LD---".
Definition tm' := TM_from_str "1RB0RA_0LC0RA_1LF0RD_1LE---_0LC0LD_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2030.

Module TM2031.
Definition tm := TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LD---".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RA1LE_0LC0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2031.

Module TM2032.
Definition tm := TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LD---".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RA1LE_1RB0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2032.

Module TM2033.
Definition tm := TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LD---".
Definition tm' := TM_from_str "1LB0RA_0RC0RD_1LD1RA_1RA1LE_0LC0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2033.

Module TM2034.
Definition tm := TM_from_str "1LB0LA_0RC0LE_1RF1LD_0RE---_1LA1LC_1LB0RB".
Definition tm' := TM_from_str "1LB0RB_0RC0LE_1RA1LD_1RA---_1LF1LC_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2034.

Module TM2035.
Definition tm := TM_from_str "1RB0LF_0LC0LE_1RA1RD_0RE---_1RF0RC_1LA0LF".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2035.

Module TM2036.
Definition tm := TM_from_str "1LB0RE_0RC---_1RF1LD_0LE0LA_1LC0RA_1RD0RF".
Definition tm' := TM_from_str "1LB0RC_0LC---_1LD0RA_1RE1LF_1RF0RE_0LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2036.

Module TM2037.
Definition tm := TM_from_str "1LB---_0RC1RD_1RF1LD_0LE0LA_1LC0RA_0LB0RF".
Definition tm' := TM_from_str "1LB---_0RC0RA_1RF1LD_0LE0LA_1LC1RF_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2037.

Module TM2038.
Definition tm := TM_from_str "1LB---_0RC1RD_1RF1LD_0LE0LA_1LC0RA_0LB0RF".
Definition tm' := TM_from_str "1LB---_0RC0RA_1RF1LD_0LE0LA_1LC0RA_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2038.

Module TM2039.
Definition tm := TM_from_str "1LB1LC_0RC---_1RF1LD_0LE0LA_1LC0RA_0RA0RF".
Definition tm' := TM_from_str "1LB1LC_0RC---_1RF1LD_1LE0LA_1RD1LE_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2039.

Module TM2040.
Definition tm := TM_from_str "1LB1LC_0RC---_1RF1LD_0LE0LA_1LC0RA_0RA0RF".
Definition tm' := TM_from_str "1LB1LD_0LC---_1LD0RA_1RE1LF_0RA0RE_0LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2040.

Module TM2041.
Definition tm := TM_from_str "1LB1LC_0RC---_1RF1LD_0LE0LA_1LC0RA_0RA0RF".
Definition tm' := TM_from_str "1LB1LE_1LC---_1RD1LC_1RC0LA_1RF1LD_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2041.

Module TM2042.
Definition tm := TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RA---".
Definition tm' := TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2042.

Module TM2043.
Definition tm := TM_from_str "1LB1LC_0RC---_1RF1LD_1RE0LA_1RD1LE_0RA0RF".
Definition tm' := TM_from_str "1LB1LC_0RC---_1RF1LD_0LE0LA_1LC0RA_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2043.

Module TM2044.
Definition tm := TM_from_str "1RB---_0LC0RE_0RF1RD_1LE0LB_1RF0LD_1RB1RA".
Definition tm' := TM_from_str "1RB---_0LC0RE_0RA1RD_1LE0LB_1RF0LD_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2044.

Module TM2045.
Definition tm := TM_from_str "1RB0RF_0LC0RE_0RA1RD_1LE0LB_1RA0LD_0LE---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0RA1RD_1LE0LB_1RF0LD_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2045.

Module TM2046.
Definition tm := TM_from_str "1LB0RB_0RC1LF_1RE1LD_1RE0LA_---1RA_0LB1LC".
Definition tm' := TM_from_str "1LB0RB_0RC1LE_1RF1LD_0RE0LA_0LB1LC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2046.

Module TM2047.
Definition tm := TM_from_str "1RB0LF_0LC1RC_1RF1RD_1LE0RB_---1LA_1LE1RB".
Definition tm' := TM_from_str "1RB1RC_0LA1RF_1LD0RF_---1LE_1RF0LC_0LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2047.

Module TM2048.
Definition tm := TM_from_str "1RB0LD_0LC1RC_1RF1RD_1LE0RB_---1LA_1LE0RE".
Definition tm' := TM_from_str "1RB1RC_0LA0RD_1LD0RF_---1LE_1RF0LC_0LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2048.

Module TM2049.
Definition tm := TM_from_str "1RB0LD_0LC1RC_1RF1RD_1LE0RB_---1LA_1LE1RB".
Definition tm' := TM_from_str "1RB1RC_0LA1RF_1LD0RF_---1LE_1RF0LC_0LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2049.

Module TM2050.
Definition tm := TM_from_str "1RB1LF_0LC1RA_---1RD_1RE1LD_1LC1RF_0RB0LA".
Definition tm' := TM_from_str "1RB1LF_0LC1RA_---1RD_1RE1LD_1LD1RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2050.

Module TM2051.
Definition tm := TM_from_str "1LB0RE_0RC0LB_1LE1RD_1RA0RC_1LF---_1RC0RB".
Definition tm' := TM_from_str "1LB0RE_0RC0LB_1LE1RD_1RA0RC_1LF---_1RC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2051.

Module TM2052.
Definition tm := TM_from_str "1LB0LA_0RC0RF_1RE1RD_1RB---_0LA0RB_1LE1LD".
Definition tm' := TM_from_str "1LB0LA_0RC1RF_1RE1RD_1RB---_0LA0RB_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2052.

Module TM2053.
Definition tm := TM_from_str "1RB1RD_0LC0RE_1LB1LD_1RB0RF_1RA0RC_---0RC".
Definition tm' := TM_from_str "1RB1RD_0LC0RE_1LB1LD_1RB1RF_1RA0RC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2053.

Module TM2054.
Definition tm := TM_from_str "1RB0RA_0LC0RF_0LE1LD_1LC0LC_1RA0LA_---1LE".
Definition tm' := TM_from_str "1RB0RA_0LC1RF_0LE1LD_1LC0LC_1RA0LA_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2054.

Module TM2055.
Definition tm := TM_from_str "1RB0RF_0LC0RB_1LF1LD_0RD0LE_1LF---_1RA0LB".
Definition tm' := TM_from_str "1RB0RF_0LC0RB_1LF1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2055.

Module TM2056.
Definition tm := TM_from_str "1RB0RF_0LC1LF_0RA1LD_0RD0LE_1LF---_1RA0LB".
Definition tm' := TM_from_str "1RB0RF_0LC1LF_0RA1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2056.

Module TM2057.
Definition tm := TM_from_str "1RB0RF_0LC0RB_1LF1LD_0RD0LE_0RB---_1RA0LB".
Definition tm' := TM_from_str "1RB0RF_0LC0RB_1LF1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2057.

Module TM2058.
Definition tm := TM_from_str "1RB0LC_0LC1RC_0RD1LD_0LE0RE_1RF0LE_0RA---".
Definition tm' := TM_from_str "1RB0LE_0LC1RC_0RD1LD_0LE0RE_1RF0LE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2058.

Module TM2059.
Definition tm := TM_from_str "1LB0RF_0RC0LC_1LA1RD_0RE1RF_1LA---_0RA0LA".
Definition tm' := TM_from_str "1LB0RF_0RC0LC_1LA1RD_0RE1RF_0LB---_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2059.

Module TM2060.
Definition tm := TM_from_str "1LB0LA_0RC1LA_---1RD_0RE1RF_1LA0RC_1LC0RA".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1RD_0RE1RF_1LA0RC_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2060.

Module TM2061.
Definition tm := TM_from_str "1LB0LE_0RC0LA_0RE1RD_0RE0RE_1LA0LF_1RB---".
Definition tm' := TM_from_str "1LB0LE_0RC0LA_0RE1RD_1LC0RE_1LA0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2061.

Module TM2062.
Definition tm := TM_from_str "1LB0LE_0RC0LA_0RE1RD_0RE0LC_1LA0LF_1RB---".
Definition tm' := TM_from_str "1LB0LE_0RC0LA_0RE1RD_1LC0RE_1LA0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2062.

Module TM2063.
Definition tm := TM_from_str "1LB0RD_0RC0LA_1RD1RD_0RE1RF_1RA1LF_0LB---".
Definition tm' := TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RE1LF_1LB0RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2063.

Module TM2064.
Definition tm := TM_from_str "1RB---_0LC0RC_1RA1LD_0LE0LD_0RA0RF_1RF0RB".
Definition tm' := TM_from_str "1RB---_0LC1RC_1LE1LD_0LE0LD_0RA0RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2064.

Module TM2065.
Definition tm := TM_from_str "1RB---_0LC0RC_1RA1LD_0LE0LD_0RA0RF_1RF1RA".
Definition tm' := TM_from_str "1RB---_0LC1RC_1LE1LD_0LE0LD_0RA0RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2065.

Module TM2066.
Definition tm := TM_from_str "1RB1RE_0LC1RA_---1LD_0LE0LA_0RA1LF_1LC1RC".
Definition tm' := TM_from_str "1RB1RE_0LC1RA_---1LD_0LE1RE_0RA1LF_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2066.

Module TM2067.
Definition tm := TM_from_str "1RB1RE_0LC1RA_---1LD_0LE0LA_0RA1LF_1LC0LA".
Definition tm' := TM_from_str "1RB1RE_0LC1RA_---1LD_0LE1RE_0RA1LF_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2067.

Module TM2068.
Definition tm := TM_from_str "1RB---_0LC0RA_1RA1LD_0LE0LD_0RA0RF_1RF1RC".
Definition tm' := TM_from_str "1RB---_0LC0RD_1RA1LD_0LE0LD_0RA0RF_1RF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2068.

Module TM2069.
Definition tm := TM_from_str "1LB0RF_0RC---_1LC1RD_0LE0LD_1RE1RF_0RB0RA".
Definition tm' := TM_from_str "1RB0RD_0LC0LB_1RC1RD_0RE0RA_0RF---_1LF1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2069.

Module TM2070.
Definition tm := TM_from_str "1LB0RA_0RC---_1LC1RD_0LE0LD_1RE1RF_0RB0RA".
Definition tm' := TM_from_str "1RB0RA_0LC0LB_1RC1RD_0RE0RA_0RF---_1LF1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2070.

Module TM2071.
Definition tm := TM_from_str "1RB0LA_0LC1RE_1LA1LD_0RE1LF_0LC0RC_1LC---".
Definition tm' := TM_from_str "1RB0LA_0LB1RC_0LD0RD_1LA1LE_0RC1LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2071.

Module TM2072.
Definition tm := TM_from_str "1LB0LF_0RC0LE_---1RD_0LE0RA_1LA1RA_1RF0RB".
Definition tm' := TM_from_str "1LB0LF_0RC0LE_---1RD_1LB0RA_1LA1RD_1RF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2072.

Module TM2073.
Definition tm := TM_from_str "1LB1LB_0RC1LF_---1RD_1RE0RE_1RF1RD_0LB0LA".
Definition tm' := TM_from_str "1LB1LB_0RC1LE_1RE1RD_1RC0RC_0LF0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2073.

Module TM2074.
Definition tm := TM_from_str "1RB1LF_0LC---_0RE1LD_1LE1RF_1RC0LA_1LB0RF".
Definition tm' := TM_from_str "1RB1LF_0LC---_0RE1LD_1LE1RF_1RF0LA_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2074.

Module TM2075.
Definition tm := TM_from_str "1RB0RB_0LC0RA_1LA1LD_1LE0LF_1LC0LD_1LE---".
Definition tm' := TM_from_str "1RB0RB_0LC0RA_1LA1LD_1LE1LF_1LC0LD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2075.

Module TM2076.
Definition tm := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB1LE_1LD0LB".
Definition tm' := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB0RC_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2076.

Module TM2077.
Definition tm := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB1LE_1LD0LB".
Definition tm' := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB1LE_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2077.

Module TM2078.
Definition tm := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB1LE_1LD0LB".
Definition tm' := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB0RC_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2078.

Module TM2079.
Definition tm := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB1LE_1LD0LB".
Definition tm' := TM_from_str "1RB1RA_0LC0RA_---1LD_1RE0LF_1RB1LE_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2079.

Module TM2080.
Definition tm := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB1LE_1LD0LB".
Definition tm' := TM_from_str "1RB1RA_0LC0RA_---1LD_1RE0LF_1RB1LE_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2080.

Module TM2081.
Definition tm := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB1LE_1LD0LB".
Definition tm' := TM_from_str "1RB1LA_1LC0RF_---0RD_1RA0LE_1LD0LB_1RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2081.

Module TM2082.
Definition tm := TM_from_str "1RB1RA_0LC0RA_---1LD_1LE0LF_1RB1LE_1LD0LB".
Definition tm' := TM_from_str "1RB1LA_1LC0RF_---0RD_1LA0LE_1LD0LB_1RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2082.

Module TM2083.
Definition tm := TM_from_str "1RB1LF_0LC0RB_1RF1LD_1LE---_1LA1RE_1LE0LA".
Definition tm' := TM_from_str "1RB1LE_0LC0RB_1RE1LD_0RA---_1LF0LA_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2083.

Module TM2084.
Definition tm := TM_from_str "1RB1LF_0LC0RB_1RD1LD_1LE---_1LA1RE_0RC0LA".
Definition tm' := TM_from_str "1RB1LE_0LC0RB_1RE1LD_0RA---_1LF0LA_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2084.

Module TM2085.
Definition tm := TM_from_str "1LB1RA_0RC0RC_0RA1RD_1LE0RC_1LC0LF_1LE---".
Definition tm' := TM_from_str "1RB1RE_1LC---_1LD0LB_0RA1RF_1LF1RE_1LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2085.

Module TM2086.
Definition tm := TM_from_str "1RB0RE_0LC1LE_0RA1LD_1RE1LF_1RA0LB_1RE---".
Definition tm' := TM_from_str "1RB0RF_0LC1LF_0RA1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2086.

Module TM2087.
Definition tm := TM_from_str "1RB0RE_0LC1LE_0RA1LD_1RE1LF_1RA0LB_0RC---".
Definition tm' := TM_from_str "1RB0RF_0LC1LF_0RA1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2087.

Module TM2088.
Definition tm := TM_from_str "1RB0RE_0LC1LE_0RA1LD_1RE0LF_1RA0LB_1LE---".
Definition tm' := TM_from_str "1RB0RF_0LC1LF_0RA1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2088.

Module TM2089.
Definition tm := TM_from_str "1LB0LE_0RC1RE_0RF1RD_1LE0RF_1LA0RB_1LA---".
Definition tm' := TM_from_str "1LB0LE_0RC1RE_0RE1RD_1LE0RF_1LA0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2089.

Module TM2090.
Definition tm := TM_from_str "1RB0RE_0LC0RB_1LE1LD_1RE1LF_1RA0LB_1RE---".
Definition tm' := TM_from_str "1RB0RF_0LC0RB_1LF1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2090.

Module TM2091.
Definition tm := TM_from_str "1RB0RE_0LC0RB_1LE1LD_1RE1LF_1RA0LB_0RC---".
Definition tm' := TM_from_str "1RB0RF_0LC0RB_1LF1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2091.

Module TM2092.
Definition tm := TM_from_str "1RB0RE_0LC0RB_1LE1LD_1RE0LF_1RA0LB_1LE---".
Definition tm' := TM_from_str "1RB0RF_0LC0RB_1LF1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2092.

Module TM2093.
Definition tm := TM_from_str "1RB0RE_0LC0RB_1LE1LD_1RE0LF_1RA0LB_0RB---".
Definition tm' := TM_from_str "1RB0RF_0LC0RB_1LF1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2093.

Module TM2094.
Definition tm := TM_from_str "1LB0LA_0RC0RF_1RF1RD_1LE0RE_---1LA_0LF1RC".
Definition tm' := TM_from_str "1LB0LA_0RC0RF_1RF1RD_1LE0RE_---1LA_1RF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2094.

Module TM2095.
Definition tm := TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LC_1LF---_1LD0LD".
Definition tm' := TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LC_1LF---_1LD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2095.

Module TM2096.
Definition tm := TM_from_str "1LB0RB_0RC0RA_1LE0LD_1RB1LC_1LF---_1LD0LD".
Definition tm' := TM_from_str "1LB0RB_0RC0RA_1LE0LD_1RB1LC_1LF---_1LD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2096.

Module TM2097.
Definition tm := TM_from_str "1RB0LA_0LC0LA_1RE0RD_1LB1RC_1RF---_1RD0RD".
Definition tm' := TM_from_str "1RB0LA_0LC0LA_1RE0RD_1LB1RC_1RF---_1RD1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2097.

Module TM2098.
Definition tm := TM_from_str "1RB0LA_0LC0RD_1LE0RD_1LB0RC_1LF---_1RC1LA".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1LE0RD_1LB0RC_1LF---_0RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2098.

Module TM2099.
Definition tm := TM_from_str "1RB0LA_0LC1LF_0LE0RD_1LB0RC_1RD---_1RC1LA".
Definition tm' := TM_from_str "1RB0LA_0LC1LF_1LE0RD_1LB0RC_1LF---_1RC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2099.

Module TM2100.
Definition tm := TM_from_str "1RB1LE_0LC0RB_0RA0RD_1LE---_0LF0LD_1LA0RD".
Definition tm' := TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2100.

Module TM2101.
Definition tm := TM_from_str "1LB1RE_0RC0LB_0LA0LD_1RE---_0RF0RD_1RA0LD".
Definition tm' := TM_from_str "1LB1RE_0RC0LB_0LA0LD_1RE---_0RF0RD_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2101.

Module TM2102.
Definition tm := TM_from_str "1RB0LF_0LC0LB_1RC0RD_1RE---_1LA0RA_0LE0RA".
Definition tm' := TM_from_str "1RB0LF_0LC0LB_1RC0RD_1RE---_1LA0RA_0LE1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2102.

Module TM2103.
Definition tm := TM_from_str "1LB0LC_0RC0RD_0LE0RD_1RB1RD_1LA0LF_1LA---".
Definition tm' := TM_from_str "1LB0LC_0RC0RD_0LE0RD_1RB1RD_1LA0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2103.

Module TM2104.
Definition tm := TM_from_str "1RB1LE_0LC0RB_1RE0LD_0RC---_1LF0LA_1LA1RF".
Definition tm' := TM_from_str "1RB1LE_0LC0RB_1RE1LD_0RB---_1LF0LA_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2104.

Module TM2105.
Definition tm := TM_from_str "1RB1LD_0LC1LE_1RE0LD_1LC1RE_0RF0RA_---0RE".
Definition tm' := TM_from_str "1RB0LC_0LA1LC_1LA1RD_0RF0RE_0RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2105.

Module TM2106.
Definition tm := TM_from_str "1RB1LD_0LC1LE_1RE0LD_1LC0RB_0RF0RA_---0RE".
Definition tm' := TM_from_str "1RB0LC_0LA1LC_1LA1RD_0RF0RE_0RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2106.

Module TM2107.
Definition tm := TM_from_str "1RB1LA_0LC1LD_1RE0LD_1LC0RB_0RF0RA_---0RE".
Definition tm' := TM_from_str "1RB0LC_0LA1LC_1LA1RD_0RF0RE_0RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2107.

Module TM2108.
Definition tm := TM_from_str "1RB1LD_0LC1LE_1RA0LD_1LC1RE_0RF0RA_---0RE".
Definition tm' := TM_from_str "1RB0LC_0LA1LC_1LA1RD_0RF0RE_0RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2108.

Module TM2109.
Definition tm := TM_from_str "1LB0LF_0RC0LC_---0RD_1RE1RE_1LA1RB_1LE1RD".
Definition tm' := TM_from_str "1LB0LF_0RC1LC_---0RD_1RE1RE_1LA1RB_1LE1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2109.

Module TM2110.
Definition tm := TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_---0RF_1RC0RB".
Definition tm' := TM_from_str "1RB0RD_0LC1RE_1LA1RC_---1LB_1RD0RF_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2110.

Module TM2111.
Definition tm := TM_from_str "1LB0RC_0RC1LD_1RA1LC_1LE1LF_0LA0LD_---0RE".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_1RA1LC_1LE1LF_0LA0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2111.

Module TM2112.
Definition tm := TM_from_str "1LB0RC_0RC1LD_1RA1LC_1LE0LF_0LA0LD_---1LE".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_1RA1LC_1LE1LF_0LA0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2112.

Module TM2113.
Definition tm := TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_---1LB_1RC0RB".
Definition tm' := TM_from_str "1RB0RD_0LC1RE_1LA1RC_---1LB_1RD0RF_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2113.

Module TM2114.
Definition tm := TM_from_str "1RB0RA_0LC0RD_0LD1RC_1RA0RE_1LF0RF_0LB---".
Definition tm' := TM_from_str "1RB0RA_0LC0RF_0LF0RD_1LE0RE_0LB---_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2114.

Module TM2115.
Definition tm := TM_from_str "1RB1LF_0LC1LC_0LD1RC_1LA0RE_1RD0RE_0LB---".
Definition tm' := TM_from_str "1RB1LE_0LC1RB_1LA0RD_1RC0RD_0LF---_0LB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2115.

Module TM2116.
Definition tm := TM_from_str "1LB1LA_0RC1LE_1RD1LC_---0RE_1LA0LF_1RB1LA".
Definition tm' := TM_from_str "1LB0RB_0RC1LE_1RD1LC_---0RE_1LA0LF_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2116.

Module TM2117.
Definition tm := TM_from_str "1RB0RA_0LC0RF_1LD1RC_0LE0LB_0RA---_1RA0LE".
Definition tm' := TM_from_str "1RB0RA_0LC0RF_1LD1RC_1LE0LB_0RF---_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2117.

Module TM2118.
Definition tm := TM_from_str "1RB0RA_0LC0RF_1LD1RC_0LE0LB_0RA---_1RA1RB".
Definition tm' := TM_from_str "1RB0RA_0LC0RF_1LD1RC_1LE0LB_0RF---_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2118.

Module TM2119.
Definition tm := TM_from_str "1LB0RE_0RC1RE_1RD1LC_---1RA_0LF1LE_1RB0LA".
Definition tm' := TM_from_str "1LB0RE_0RC1LE_1RD1LC_---1RA_0LF1LE_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2119.

Module TM2120.
Definition tm := TM_from_str "1RB0LC_0LC0RD_1LA1LC_1RF1RE_1RB1LA_---1LB".
Definition tm' := TM_from_str "1RB0RF_0LC0RD_1LA1LC_1RF1RE_1RB1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2120.

Module TM2121.
Definition tm := TM_from_str "1RB0LC_0LC0RD_1LA1LC_0RF1RE_1RB1LA_---1RE".
Definition tm' := TM_from_str "1RB0RF_0LC0RD_1LA1LC_1RF1RE_1RB1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2121.

Module TM2122.
Definition tm := TM_from_str "1RB0RE_0LC0RD_1LA1LC_1RE0RE_0LF1LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC0RD_1LA1LC_1RF1RE_1RB1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2122.

Module TM2123.
Definition tm := TM_from_str "1RB0LC_0LC0RD_1LA1LC_1RE0RE_0LF1LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC0RD_1LA1LC_1RF1RE_1RB1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2123.

Module TM2124.
Definition tm := TM_from_str "1RB0LC_0LC0RD_1LA1LC_0RE1LD_---1RF_1RB1LA".
Definition tm' := TM_from_str "1RB0RF_0LC0RD_1LA1LC_1RF1RE_1RB1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2124.

Module TM2125.
Definition tm := TM_from_str "1RB0LD_0LC0RB_1RA1LC_---1LE_1LF1LC_1LA1RF".
Definition tm' := TM_from_str "1RB0LD_0LC0RB_1RA1LC_---1LE_1LF1RC_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2125.

Module TM2126.
Definition tm := TM_from_str "1RB0LA_0LC0RF_1LD1LC_0RE0LA_1RA1LA_---0RD".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1LA1LC_---0RE_0RF0LA_1RA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2126.

Module TM2127.
Definition tm := TM_from_str "1RB0RE_0LC0RD_1RD1LC_1LE1LE_1RF0LD_---1RA".
Definition tm' := TM_from_str "1RB0RE_0LC0RD_0LD1LC_1LE1LE_1RF0LD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2127.

Module TM2128.
Definition tm := TM_from_str "1RB0RF_0LC1RA_1RD1LC_0RC0RE_1LA1RE_---1LB".
Definition tm' := TM_from_str "1RB0RF_0LC1RA_1RD1LC_1RD0RE_1LA1RE_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2128.

Module TM2129.
Definition tm := TM_from_str "1RB0RB_0LC0RF_1RD1LC_1RA0LE_0RB0LE_---0RA".
Definition tm' := TM_from_str "1RB0RB_0LC0RF_1RD1LC_1RA0LE_1RD0LE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2129.

Module TM2130.
Definition tm := TM_from_str "1LB0RB_0RC1RE_1LD1RC_1RB0LC_1RF0RA_---0RA".
Definition tm' := TM_from_str "1LB0RB_0RC1RE_1LD1RC_1RB0LC_1RF0RA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2130.

Module TM2131.
Definition tm := TM_from_str "1RB0RF_0LC1RE_1RD1LC_---1RB_1RA1RF_0RA0LB".
Definition tm' := TM_from_str "1RB0RF_0LC1RE_0RD1LC_---0LE_1RA1RF_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2131.

Module TM2132.
Definition tm := TM_from_str "1LB1RB_0RC0LE_0RD0LC_1RA0RF_1LA0LA_0RE---".
Definition tm' := TM_from_str "1LB0RF_0RC0LE_0RA1RD_1LB1RB_1LD0LD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2132.

Module TM2133.
Definition tm := TM_from_str "1RB1LC_0LC0RD_1LA0LC_1RB0RE_---0RF_1LB1RB".
Definition tm' := TM_from_str "1RB1LC_0LC0RD_1LA0LC_1RB0RE_---1RF_1LC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2133.

Module TM2134.
Definition tm := TM_from_str "1LB0LF_0RC0LD_1RA1RB_0LE1LF_---1RC_1RC1LB".
Definition tm' := TM_from_str "1LB0LF_0RC0LD_1RA1RB_1LE1LF_---0RA_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2134.

Module TM2135.
Definition tm := TM_from_str "1LB1RE_0RC0LD_1RA1RB_0LA0LB_1RF0LA_0RB---".
Definition tm' := TM_from_str "1LB1RE_0RC0LD_1RA1RB_0LA0LB_1RF1RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2135.

Module TM2136.
Definition tm := TM_from_str "1LB1RE_0RC0LD_1RA1RB_0LA0LB_1LA1RF_0RB---".
Definition tm' := TM_from_str "1LB1RE_0RC0LD_1RA1RB_0LA0LB_1RF1RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2136.

Module TM2137.
Definition tm := TM_from_str "1LB0LD_0RC1LA_1LA1RB_0LE1LE_1RF0RC_0RB---".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_0LD1LD_1RF0RE_1LF1RB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2137.

Module TM2138.
Definition tm := TM_from_str "1LB0LD_0RC1LA_1LA1RB_0LE1LE_1RF0RC_0RB---".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF0LD_---0RE_1RB0RB_1RE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2138.

Module TM2139.
Definition tm := TM_from_str "1LB0LD_0RC1LA_1LA1RB_0LE1LE_1RF0RC_0RB---".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF0LD_---0RE_1RB---_1RF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2139.

Module TM2140.
Definition tm := TM_from_str "1LB0LD_0RC1LA_1LA1RB_0LE1LE_1RF0RC_0RB---".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LD0LD_1RF0RE_1RB1LA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2140.

Module TM2141.
Definition tm := TM_from_str "1LB0LA_0RC0RF_1RD1RB_1RE---_1LA1RE_0RC0LE".
Definition tm' := TM_from_str "1LB0LA_0RC0RF_1RD1RB_1LE---_1LA1RE_0RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2141.

Module TM2142.
Definition tm := TM_from_str "1LB1LD_0RC1RE_1RD1RB_1LA0RC_1RF0LA_---0RC".
Definition tm' := TM_from_str "1LB1LD_0RC1RE_1RD1RB_1LA0RC_1RF0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2142.

Module TM2143.
Definition tm := TM_from_str "1LB1LD_0RC1RE_1RD1RB_1LA0RC_0RF0LA_---1LC".
Definition tm' := TM_from_str "1LB1LD_0RC1RE_1RD1RB_1LA0RC_1RF0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2143.

Module TM2144.
Definition tm := TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LB_---1LF_1LF1LC".
Definition tm' := TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1RF_---1LF_1LF1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2144.

Module TM2145.
Definition tm := TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LE_1LB1RF_0RB1RA".
Definition tm' := TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2145.

Module TM2146.
Definition tm := TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RA".
Definition tm' := TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2146.

Module TM2147.
Definition tm := TM_from_str "1LB0LE_0RC1LA_1LD1RB_0RB---_0LF1LF_1RD0RC".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_0RF1RB_1RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2147.

Module TM2148.
Definition tm := TM_from_str "1LB0LE_0RC1LA_1LD1RB_0RB---_0LF1LF_1RD0RC".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_0RE1RB_1RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2148.

Module TM2149.
Definition tm := TM_from_str "1LB0LE_0RC1LA_1LD1RB_0RB---_0LF1LF_1RD0RC".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_1RC1RB_1RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2149.

Module TM2150.
Definition tm := TM_from_str "1LB0LE_0RC1LA_1LD1RB_0RB---_0LF1LF_1RD0RC".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_0RE1RB_1RD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2150.

Module TM2151.
Definition tm := TM_from_str "1LB0LE_0RC1LA_1LD1RB_0RB---_0LF1LF_1RD0RC".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_1RC1RB_1RD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2151.

Module TM2152.
Definition tm := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0LA---_1RB0LF_1RF0LC".
Definition tm' := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0LA---_0LF0LF_1RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2152.

Module TM2153.
Definition tm := TM_from_str "1RB1RA_0LC1RE_1RD1LB_0RA---_0RA0RF_1LF0RC".
Definition tm' := TM_from_str "1RB1RA_0LC1RE_1RD1LB_0LB---_0RA0RF_1LF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2153.

Module TM2154.
Definition tm := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0LA---_0RA0LF_1RF0LC".
Definition tm' := TM_from_str "1LB0LF_0RC1LA_1LD1RB_0LE---_1LB1LE_1RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2154.

Module TM2155.
Definition tm := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0LA---_0LF0RB_1RF0LC".
Definition tm' := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0LA---_0LF0LF_1RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2155.

Module TM2156.
Definition tm := TM_from_str "1LB0RF_0RC0LE_1RD0LB_0RE1RF_1LA---_0RA0LA".
Definition tm' := TM_from_str "1LB1RC_0RA0LD_0RD1RF_1LE---_1LB0RF_0RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2156.

Module TM2157.
Definition tm := TM_from_str "1LB0RD_0RC0LA_1RD0LB_0RE1RF_1RA1LF_0LB---".
Definition tm' := TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RE1LF_1LB0RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2157.

Module TM2158.
Definition tm := TM_from_str "1RB1LF_0LC1RE_0RD0LB_1RA---_1LC0RC_0RB1RF".
Definition tm' := TM_from_str "1RB1RF_0LC1RE_0RD0LB_1RA---_1LC0RC_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2158.

Module TM2159.
Definition tm := TM_from_str "1LB0LD_0RC1RE_0LD0RB_1LA1RA_1RF0LA_1RB---".
Definition tm' := TM_from_str "1LB0LD_0RC1RE_0LD0RB_1LA0LD_1RF0LD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2159.

Module TM2160.
Definition tm := TM_from_str "1RB1RD_0LC1RA_0LD1LA_0RF0RE_1LB1RE_1RC---".
Definition tm' := TM_from_str "1RB1RD_0LC1RA_0LD1LA_0RF0RE_1LB1RE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2160.

Module TM2161.
Definition tm := TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RA1LE_1RB0LF_1LC---".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RA1LE_0LC0LF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2161.

Module TM2162.
Definition tm := TM_from_str "1LB0RA_0RC0RD_1LD1RA_1RA1LE_0LC0LF_1LC---".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RA1LE_0LC0LF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2162.

Module TM2163.
Definition tm := TM_from_str "1RB1RF_0LC0RD_1LB1LA_1RE0RC_0LE1RA_---1LB".
Definition tm' := TM_from_str "1RB1RD_0LC0RE_1LB1LD_1RB1RF_1RA0RC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2163.

Module TM2164.
Definition tm := TM_from_str "1RB0RF_0LC0RD_1LB1LA_1RE0RC_0LE1RA_---0RC".
Definition tm' := TM_from_str "1RB1RD_0LC0RE_1LB1LD_1RB1RF_1RA0RC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2164.

Module TM2165.
Definition tm := TM_from_str "1RB1LF_0LC0RD_1LB1LA_1RE0RE_1LB1RD_---1RB".
Definition tm' := TM_from_str "1RB1LF_0LC0RD_1LB1LA_1RE0RE_1LB1RD_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2165.

Module TM2166.
Definition tm := TM_from_str "1RB1RF_0LC0RD_1LB1LA_1RE0RC_0RB1RA_---1LB".
Definition tm' := TM_from_str "1RB1RD_0LC0RE_1LB1LD_1RB1RF_1RA0RC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2166.

Module TM2167.
Definition tm := TM_from_str "1RB0RF_0LC0RD_1LB1LA_1RE0RC_0RB1RA_---0RC".
Definition tm' := TM_from_str "1RB1RD_0LC0RE_1LB1LD_1RB1RF_1RA0RC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2167.

Module TM2168.
Definition tm := TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LA0RF_0RB0LE".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LF0RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2168.

Module TM2169.
Definition tm := TM_from_str "1RB0LF_0LC0RD_0LE1LA_0RB1RA_1LC---_1LA0RE".
Definition tm' := TM_from_str "1RB0RF_0LC0RE_0LF1LD_1RB0LA_0RB1RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2169.

Module TM2170.
Definition tm := TM_from_str "1LB1RB_0RC0LD_0RE1RA_1LA0LA_1RA0RF_0RD---".
Definition tm' := TM_from_str "1LB0RF_0RC0LE_0RA1RD_1LB1RB_1LD0LD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2170.

Module TM2171.
Definition tm := TM_from_str "1RB0LE_0LC1RD_1LC1LA_0RC0RD_1LA0LF_---0LA".
Definition tm' := TM_from_str "1RB0LF_0LC1RE_1LC1LD_1RB0LA_0RC0RE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2171.

Module TM2172.
Definition tm := TM_from_str "1LB1RE_0RC1LD_0RA1RA_1LA0RB_1RF0LE_1RB---".
Definition tm' := TM_from_str "1LB1RE_0RC1LD_0RA1RA_1RB1LA_1RF0LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2172.

Module TM2173.
Definition tm := TM_from_str "1LB1RE_0RC1LD_0RA1RA_1LA1LA_1RF0LE_1RB---".
Definition tm' := TM_from_str "1LB1RE_0RC1LD_0RA1RA_1RB1LA_1RF0LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2173.

Module TM2174.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA0RA_1LD1LF_0LE---".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA1LD_1LD1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2174.

Module TM2175.
Definition tm := TM_from_str "1LB1RD_0LC---_1LD1LC_0RA1LE_0LF0RD_1RF0LA".
Definition tm' := TM_from_str "1LB1RD_0LC---_1LD1LC_0RA1LE_0LF0LF_1RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2175.

Module TM2176.
Definition tm := TM_from_str "1LB1RD_0LC---_1LD1LC_0RA1LE_1RD0LF_1RF0LA".
Definition tm' := TM_from_str "1LB1RD_0LC---_1LD1LC_0RA1LE_0LF0LF_1RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2176.

Module TM2177.
Definition tm := TM_from_str "1RB1LD_0RC---_1RD1RC_0LA1RE_0RC0RF_1LF0RA".
Definition tm' := TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RF_1RC1RE_1LF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2177.

Module TM2178.
Definition tm := TM_from_str "1RB1LD_0RC---_1RD1RC_0LA1RE_0LC0RF_1LF0RA".
Definition tm' := TM_from_str "1RB1LD_0RC---_1RD1RC_0LA1RE_1RD0RF_1LF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2178.

Module TM2179.
Definition tm := TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA1RB".
Definition tm' := TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2179.

Module TM2180.
Definition tm := TM_from_str "1RB0LE_0RC1RA_1RD0LD_1LA0RF_0LD0RA_1LE---".
Definition tm' := TM_from_str "1RB0LE_0RC1RA_1RD0LD_1LA1RF_0LD0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2180.

Module TM2181.
Definition tm := TM_from_str "1RB0LE_0RC---_1RD0LA_1LA1RF_1LC0LE_0RC0RA".
Definition tm' := TM_from_str "1RB0LF_0LC---_1LF1RD_0RE0RA_1RC0LA_1LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2181.

Module TM2182.
Definition tm := TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0LD_1RA1RF_0LC---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2182.

Module TM2183.
Definition tm := TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0LD_1RA1RF_0LC---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2183.

Module TM2184.
Definition tm := TM_from_str "1RB0LD_0RC0LE_1RD0RF_1LA0LD_---0RF_1RA0RB".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2184.

Module TM2185.
Definition tm := TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0LD_1LA0RF_1RA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0LD_1RA1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2185.

Module TM2186.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD1RE_1LA0LD_0LE0RF_1RA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LE_1RD1RE_1LA0LD_0LE0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2186.

Module TM2187.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1LD---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2187.

Module TM2188.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0LD---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2188.

Module TM2189.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0RC---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2189.

Module TM2190.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0LC---".
Definition tm' := TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0LD_1RA1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2190.

Module TM2191.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1RB---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2191.

Module TM2192.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1LB---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2192.

Module TM2193.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0LB---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2193.

Module TM2194.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0LB".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2194.

Module TM2195.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB0RF_---1LB".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2195.

Module TM2196.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB0RF_---0LA".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2196.

Module TM2197.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_0LA1RF_---0RC".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2197.

Module TM2198.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_0LA1RF_---0LB".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2198.

Module TM2199.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_0LA0RF_---1LB".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2199.

Module TM2200.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_0LA0RF_---0LA".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2200.

Module TM2201.
Definition tm := TM_from_str "1RB1LF_0RC0LD_1RD1RE_1LB0LD_1RA---_0RF0RA".
Definition tm' := TM_from_str "1RB0RA_0RC0LD_1RD1RE_1LB0LD_1RF---_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2201.

Module TM2202.
Definition tm := TM_from_str "1RB1RF_0RC0RA_1RD1LE_0LC---_1LF1LA_1RA0LC".
Definition tm' := TM_from_str "1RB1RE_0RC0RA_1RD1LF_1LA---_1RA0LC_1LE1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2202.

Module TM2203.
Definition tm := TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---1RB".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RA_1LC1RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2203.

Module TM2204.
Definition tm := TM_from_str "1LB0LA_0LC---_1LD0RF_0RD1LE_1RF1LA_1LB0RC".
Definition tm' := TM_from_str "1LB0RC_0LC---_1LD0RA_1RA1LE_1RA1LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2204.

Module TM2205.
Definition tm := TM_from_str "1LB0RF_0LC0RC_1LD0RA_0RD1LE_1RB0LE_---0RC".
Definition tm' := TM_from_str "1LB0RF_0LC0RC_1LD0RA_1RB1LE_1RB0LE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2205.

Module TM2206.
Definition tm := TM_from_str "1LB1LE_0LC---_1LD1LE_1RD1RE_0RF0LF_0LA0RA".
Definition tm' := TM_from_str "1LB1LE_0LC---_1LD1RF_1RD1RE_0RF0LF_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2206.

Module TM2207.
Definition tm := TM_from_str "1LB0RA_0LC---_1LD0RA_0RE1LE_0LF1RF_0RA0LA".
Definition tm' := TM_from_str "1LB0RA_0LC---_1LD0RE_0RE1LE_0LF1RF_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2207.

Module TM2208.
Definition tm := TM_from_str "1LB0LF_0LC1RD_1LD0LA_0RE1LC_0RB1RE_---0RC".
Definition tm' := TM_from_str "1LB1LF_0LC1RD_1LD0LA_0RE1LC_0RB1RE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2208.

Module TM2209.
Definition tm := TM_from_str "1RB---_0RC0RF_1RD1RA_0LE0RB_1LB0LE_1LD1LA".
Definition tm' := TM_from_str "1RB---_0RC1RF_1RD1RA_0LE0RB_1LB0LE_1LE1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2209.

Module TM2210.
Definition tm := TM_from_str "1RB0LA_0RC0RB_1RD1RA_0RE0LD_1LF1RA_1LE---".
Definition tm' := TM_from_str "1RB0LA_0RC0RB_1RD1LD_0RE0LD_1LF1RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2210.

Module TM2211.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD0LE_0RE1RA_1LF0LC_0RC1LD".
Definition tm' := TM_from_str "1RB0LA_0RC---_1RD1LF_0RE1RA_1LF0LC_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2211.

Module TM2212.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD0LF_0RE1RA_0LF0LC_1LF1LD".
Definition tm' := TM_from_str "1RB0LA_0RC---_1RD1LF_0RE1RA_1LF0LC_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2212.

Module TM2213.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD0LD_0RE1RA_0LF0LC_1LF1LD".
Definition tm' := TM_from_str "1RB0LA_0RC---_1RD1LF_0RE1RA_1LF0LC_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2213.

Module TM2214.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD1LF_0RE1RA_1LB0LC_1RE1LD".
Definition tm' := TM_from_str "1RB0LA_0RC---_1RD1LF_0RE1RA_1LF0LC_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2214.

Module TM2215.
Definition tm := TM_from_str "1RB0LF_0RC0RF_1RD1LF_0RE0RA_1LB---_1RA1LC".
Definition tm' := TM_from_str "1RB0LF_0RC0RF_1RD1LF_0RE0RA_1LF---_1RA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2215.

Module TM2216.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD0LF_0RE1RA_1LB0LC_1LF1LD".
Definition tm' := TM_from_str "1RB0LA_0RC---_1RD1LF_0RE1RA_1LF0LC_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2216.

Module TM2217.
Definition tm := TM_from_str "1LB---_0LC0LA_1LD0RA_1RE1LB_0LC0RF_1RE0RF".
Definition tm' := TM_from_str "1LB---_0LC0LA_1LD0RF_1RE1LB_0RF0RE_1LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2217.

Module TM2218.
Definition tm := TM_from_str "1RB1RA_0RC1RF_1RD1RA_1LE0LD_1LB1LE_---1LD".
Definition tm' := TM_from_str "1RB1RA_0RC1RF_1RD1RA_1LE0LD_1LB0RF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2218.

Module TM2219.
Definition tm := TM_from_str "1RB0LF_0RC1RA_1RD1RF_1LE---_1LB0LE_0RB1LE".
Definition tm' := TM_from_str "1RB0LE_0RC1RA_1RD1RE_1LC---_0RB1LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2219.

Module TM2220.
Definition tm := TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1LC0RE".
Definition tm' := TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1RE1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2220.

Module TM2221.
Definition tm := TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1LC1LC".
Definition tm' := TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1RE1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2221.

Module TM2222.
Definition tm := TM_from_str "1RB---_0RC1RB_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2222.

Module TM2223.
Definition tm := TM_from_str "1RB0LF_0RC1RA_1RD0RA_1LE1RD_0RB0LD_---0RA".
Definition tm' := TM_from_str "1RB---_0RC1RF_1RD0RA_1LE1RD_0RB0LD_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2223.

Module TM2224.
Definition tm := TM_from_str "1LB0LF_0LC1LA_1LD0LC_1RE0RD_0LB0RD_0LE---".
Definition tm' := TM_from_str "1LB0LF_0LC1LA_1LD0RE_1RE0RD_0LB0RD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2224.

Module TM2225.
Definition tm := TM_from_str "1RB1RF_0RC0LC_1RD1RA_1LE0LE_0RA0LD_0LC---".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2225.

Module TM2226.
Definition tm := TM_from_str "1RB1RF_0RC1RB_1RD1RA_1LE0LE_0RA0LD_0LC---".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2226.

Module TM2227.
Definition tm := TM_from_str "1RB1RF_0RC0LA_1RD1RA_1LE0LE_0RA0LD_0LC---".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2227.

Module TM2228.
Definition tm := TM_from_str "1RB1RF_0RC1RB_1RD1RA_1LE0LE_0RA0LD_1LB---".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2228.

Module TM2229.
Definition tm := TM_from_str "1LB0LF_0LC1LB_1LD1LA_1RE0RE_0LA0RD_1LC---".
Definition tm' := TM_from_str "1LB0LF_0LC0RC_1LD1LA_1RE0RE_0LA0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2229.

Module TM2230.
Definition tm := TM_from_str "1RB0RF_0RC0LC_1RD1RA_1LE0LE_0RA0LD_1LA---".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2230.

Module TM2231.
Definition tm := TM_from_str "1RB0RF_0RC1RB_1RD1RA_1LE0LE_0RA0LD_1LA---".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2231.

Module TM2232.
Definition tm := TM_from_str "1LB0LF_0LC1LA_1LD0LB_1RE0RD_0RA1RC_1LA---".
Definition tm' := TM_from_str "1LB1LF_0LC1LA_1LD0LB_1RE0RD_0RA1RC_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2232.

Module TM2233.
Definition tm := TM_from_str "1RB0RA_0RC---_1RD1LD_1LE0RA_1RF0RC_1LC0LF".
Definition tm' := TM_from_str "1RB0RA_0RC---_1RD1LD_1LE0RA_1RF1LE_1LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2233.

Module TM2234.
Definition tm := TM_from_str "1LB0RE_0LC0LE_1LD0RA_1RE1LF_---0RC_1RB0LF".
Definition tm' := TM_from_str "1LB0RF_0LC0RC_1LD0RA_1RB1LE_1RB0LE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2234.

Module TM2235.
Definition tm := TM_from_str "1RB---_0RC1LF_1RD0LE_1RE1RF_1LF1RA_1RA0LF".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0LE_1RE1RF_1LF0LD_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2235.

Module TM2236.
Definition tm := TM_from_str "1LB0RD_0LC---_1LD1LD_1LE1RE_1RF0LC_0RB0RA".
Definition tm' := TM_from_str "1LB0RD_0LC---_1LD1LD_1LE1RE_1RF0LC_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2236.

Module TM2237.
Definition tm := TM_from_str "1LB0RD_0LC---_1LD0RB_1LE1RE_1RF0LC_1RB0RA".
Definition tm' := TM_from_str "1LB0RD_0LC---_1LD1LD_1LE1RE_1RF0LC_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2237.

Module TM2238.
Definition tm := TM_from_str "1LB0RD_0LC---_1LD0RB_1LE1RE_1RF0LC_0RB0RA".
Definition tm' := TM_from_str "1LB0RD_0LC---_1LD1LD_1LE1RE_1RF0LC_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2238.

Module TM2239.
Definition tm := TM_from_str "1RB0LF_0RC0RF_1RD1LF_1RE0RA_0LF---_1RA1LC".
Definition tm' := TM_from_str "1RB0LF_0RC0RF_1RD1LF_0RE0RA_1LF---_1RA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2239.

Module TM2240.
Definition tm := TM_from_str "1RB---_0RC0LC_1RD0LF_1RE1RB_1LC1RA_1RC1LC".
Definition tm' := TM_from_str "1RB---_0RC0LC_1RD0LF_1RE0LE_1LC1RA_1RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2240.

Module TM2241.
Definition tm := TM_from_str "1RB1RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_0LD---".
Definition tm' := TM_from_str "1RB---_0RC0RB_1RD0LE_1RE0RF_1LC0LE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2241.

Module TM2242.
Definition tm := TM_from_str "1LB0RD_0LC1LA_1LD0RA_1LE1RC_1RC1LF_1LA---".
Definition tm' := TM_from_str "1LB0RD_0LC0RE_1LD0RA_1LE1RC_1RC1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2242.

Module TM2243.
Definition tm := TM_from_str "1LB0RD_0LC1LA_1LD0RA_1LE1RC_1RC0LF_1RA---".
Definition tm' := TM_from_str "1LB0RD_0LC0RE_1LD0RA_1LE1RC_1RC1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2243.

Module TM2244.
Definition tm := TM_from_str "1RB---_0RC1LF_1RD0LD_1RE1RF_0LB1RA_1RA0LF".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0LD_1RE1RF_0LB0LD_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2244.

Module TM2245.
Definition tm := TM_from_str "1RB0LE_0RC0RB_1RD0LA_1RE0RA_1LA0RF_0LD---".
Definition tm' := TM_from_str "1RB0LE_0RC0RB_1RD0LA_1RE0RA_1LA1RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2245.

Module TM2246.
Definition tm := TM_from_str "1LB1RD_0LC0LF_1LD0LC_1LE0RD_1RA0LA_---0LA".
Definition tm' := TM_from_str "1LB1RD_0LC0LE_1LD0LC_1LE0RD_1RF0LA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2246.

Module TM2247.
Definition tm := TM_from_str "1LB1LE_0LC1LE_1RD1LF_0RA0LB_0RF---_0LD0RB".
Definition tm' := TM_from_str "1LB0RB_0LC1LF_1RD1LE_0RA0LB_0LD0RB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2247.

Module TM2248.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RF_0LC0RD".
Definition tm' := TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF1LD_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2248.

Module TM2249.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF1RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2249.

Module TM2250.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF0RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LB_0RB1RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2250.

Module TM2251.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RF_0RF1RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1RB_0RB1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2251.

Module TM2252.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RF_0RF1RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1RB_0RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2252.

Module TM2253.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RF_0RF0RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1RB_0RB0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2253.

Module TM2254.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF1RF_0LC0RD".
Definition tm' := TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2254.

Module TM2255.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF1RF_0LC0RD".
Definition tm' := TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2255.

Module TM2256.
Definition tm := TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA0LA_1RD1RF_0RE---".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1RD1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2256.

Module TM2257.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LE_0LA0RF".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LE_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2257.

Module TM2258.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_0RB1RB_0RA0LF".
Definition tm' := TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1RB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2258.

Module TM2259.
Definition tm := TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RB_0RA0LD".
Definition tm' := TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2259.

Module TM2260.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RC_0LA0RD".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM2260.

Module TM2261.
Definition tm := TM_from_str "1LB1RE_0LC0RF_1RD0LF_0RA---_0RB1RD_0RA1RB".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1RB_0RB0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2261.

Module TM2262.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB0RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2262.

Module TM2263.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB0RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LA_0RB1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2263.

Module TM2264.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB0RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LA_0RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2264.

Module TM2265.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB0RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LA_0RB0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2265.

Module TM2266.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB0RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LF_0RB1RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2266.

Module TM2267.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB0RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2267.

Module TM2268.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB0RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2268.

Module TM2269.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LA_0RB0RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2269.

Module TM2270.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LF_0RB1RB_0LE---".
Definition tm' := TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2270.

Module TM2271.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LF_0RB1RB_0RC---".
Definition tm' := TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2271.

Module TM2272.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1RF_0RB1RB_0LE---".
Definition tm' := TM_from_str "1LB1RC_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2272.

Module TM2273.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LB_0RB0RF_0LB---".
Definition tm' := TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2273.

Module TM2274.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA1LB_0LB0LF_1RC---".
Definition tm' := TM_from_str "1LB---_0RC0LD_1LD0RD_0LE1LB_1RB1LF_0LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2274.

Module TM2275.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RD_1RB---".
Definition tm' := TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2275.

Module TM2276.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RD_1RB---".
Definition tm' := TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2276.

Module TM2277.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RD_1RB---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2277.

Module TM2278.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RD_1RB---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2278.

Module TM2279.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RD_1RB---".
Definition tm' := TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2279.

Module TM2280.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RD_1RB---".
Definition tm' := TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2280.

Module TM2281.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LA_0RB0RF_0LE---".
Definition tm' := TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2281.

Module TM2282.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LA_0RB0RF_0LC---".
Definition tm' := TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA---_0RB1RD_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2282.

Module TM2283.
Definition tm := TM_from_str "1RB1LE_0RC1RD_1LD1RE_0LA0RB_1LA0RF_---0LB".
Definition tm' := TM_from_str "1RB1LE_0RC1RD_1LD1RE_0LA0RB_1LA0RF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2283.

Module TM2284.
Definition tm := TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0LB_1RA---_1LB1LC".
Definition tm' := TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0RF_1RA---_1LB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2284.

Module TM2285.
Definition tm := TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0RA_1RA---_1LB1LC".
Definition tm' := TM_from_str "1LB1RE_0LC0RB_1RD0LF_0RA0LB_1RA---_1LB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2285.

Module TM2286.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LF_0LD0RA".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2286.

Module TM2287.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LF_0LD0RA".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA0LF_0LD0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2287.

Module TM2288.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LF_0LD0RA".
Definition tm' := TM_from_str "1LB0RB_0LC0RB_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2288.

Module TM2289.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LF_0LD0RA".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LE_0RE1LA_0LF1RD_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2289.

Module TM2290.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LF_0LD0RA".
Definition tm' := TM_from_str "1LB0RC_0LC---_1RD1LE_0RE0LA_0LF1RD_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2290.

Module TM2291.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LF_0LD0RA".
Definition tm' := TM_from_str "1LB1LD_0LC1RD_1RA1LE_---0RE_0LF1RA_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2291.

Module TM2292.
Definition tm := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC1LD_0LD1LF".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RE_0LD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2292.

Module TM2293.
Definition tm := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC1RD_0LD0RE".
Definition tm' := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA0LF_0LD0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2293.

Module TM2294.
Definition tm := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RB_0LD0RE".
Definition tm' := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2294.

Module TM2295.
Definition tm := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RB_0LD0RA".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RB_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM2295.

Module TM2296.
Definition tm := TM_from_str "1LB0RE_0LC1RF_1RD1LA_0RA0LB_0LC0RE_---0LD".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2296.

Module TM2297.
Definition tm := TM_from_str "1LB0RE_0LC1RF_1RD1LA_0RA0LB_0LC1LD_---0LD".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2297.

Module TM2298.
Definition tm := TM_from_str "1LB0RE_0LC1RF_1RD1LA_0RA0LB_0LC1RD_---0LD".
Definition tm' := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2298.

Module TM2299.
Definition tm := TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA---_0RC1RD_0RE0RF".
Definition tm' := TM_from_str "1RB1RE_0RC1RE_1LD1RF_0LA0RB_0LF---_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2299.

Module TM2300.
Definition tm := TM_from_str "1LB0RE_0LC0LE_1RD1LA_0RA---_0LC0LF_0RA0LD".
Definition tm' := TM_from_str "1LB0RF_0RC0LF_0RA1LD_0LE---_1RC1LA_0LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2300.

Module TM2301.
Definition tm := TM_from_str "1LB0RE_0LC0LE_1RD1LA_0RA1LF_0LC0LD_0RE---".
Definition tm' := TM_from_str "1LB0RF_0RC0LF_0RA1LD_0LE---_1RC1LA_0LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2301.

Module TM2302.
Definition tm := TM_from_str "1LB0RE_0LC0LE_1RD1LA_0RA1LF_0LC0LD_1RC---".
Definition tm' := TM_from_str "1LB0RF_0RC0LF_0RA1LD_0LE---_1RC1LA_0LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2302.

Module TM2303.
Definition tm := TM_from_str "1LB0RE_0LC0LE_1RD1LA_0RA1LF_0LC0LD_0LC---".
Definition tm' := TM_from_str "1LB0RF_0RC0LF_0RA1LD_0LE---_1RC1LA_0LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2303.

Module TM2304.
Definition tm := TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA0RF_0RC0RD_0LC---".
Definition tm' := TM_from_str "1RB0LE_0RC0RE_1LD1RA_0LA---_0RC0RF_0LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2304.

Module TM2305.
Definition tm := TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0RF0LC_1RC0RB".
Definition tm' := TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0RF0RF_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2305.

Module TM2306.
Definition tm := TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RD---".
Definition tm' := TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2306.

Module TM2307.
Definition tm := TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_1LC0RF_1RC0RB".
Definition tm' := TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0RF0RF_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2307.

Module TM2308.
Definition tm := TM_from_str "1LB1RD_0LC0LF_1RD0RE_0RA1LC_1LA1LB_---0LD".
Definition tm' := TM_from_str "1LB1RD_0LC0LF_1RD0RE_0RA1LC_1LA0LD_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2308.

Module TM2309.
Definition tm := TM_from_str "1LB1RD_0LC0RE_1RD1LA_0RA1LF_---0LF_0LB0RA".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2309.

Module TM2310.
Definition tm := TM_from_str "1LB1RD_0LC0RE_1RD1LA_0RA0LF_---0LF_0LB0RC".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2310.

Module TM2311.
Definition tm := TM_from_str "1LB1RD_0LC0RD_1RD1LA_0RA0LE_0LF0RC_0LC---".
Definition tm' := TM_from_str "1LB0RB_0LC1LD_1RD1LE_0RA0LF_0LD0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2311.

Module TM2312.
Definition tm := TM_from_str "1RB1LD_0RC1RE_1LD0RA_0LA0LD_1RC0RF_1RB---".
Definition tm' := TM_from_str "1RB1LD_0RC1RE_1LD0RA_0LA0LD_1RC1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2312.

Module TM2313.
Definition tm := TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RD---".
Definition tm' := TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2313.

Module TM2314.
Definition tm := TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RC---".
Definition tm' := TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2314.

Module TM2315.
Definition tm := TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_0LA0RD_---0LB".
Definition tm' := TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_0LA0RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM2315.

Module TM2316.
Definition tm := TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LE_0LA0LB_0RE---".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0LF_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2316.

Module TM2317.
Definition tm := TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LE_0LA0LB_1RA---".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0LF_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2317.

Module TM2318.
Definition tm := TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LE_0LA0LB_0LA---".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0LF_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2318.

Module TM2319.
Definition tm := TM_from_str "1LB1RC_0LC0RF_1RD0RE_0RA0LB_0LA---_0RD0LA".
Definition tm' := TM_from_str "1LB1RC_0LC0RF_1RD1RE_0RA0LB_1LB---_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2319.

Module TM2320.
Definition tm := TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LF_0RD0LA_---0RE".
Definition tm' := TM_from_str "1LB1RC_0LC0RE_0RD1RA_0LE0RF_1RF0LA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2320.

Module TM2321.
Definition tm := TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_0RF0LA_0RA---".
Definition tm' := TM_from_str "1LB1RC_0LC0RE_0RD1RA_0LE0RF_1RF0LA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2321.

Module TM2322.
Definition tm := TM_from_str "1LB0RC_0LC1LF_1RD1LE_0RA1RA_0RE0LD_---1LA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2322.

Module TM2323.
Definition tm := TM_from_str "1LB0RC_0LC1LF_1RD1LE_0RA1RA_0RE1LB_---1LA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2323.

Module TM2324.
Definition tm := TM_from_str "1LB0RC_0LC1LF_1RD1LE_0RA1RA_0LC0RF_---1LA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2324.

Module TM2325.
Definition tm := TM_from_str "1LB0RC_0LC1LF_1RD1LE_0RA1RA_0LC0LD_---1LA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2325.

Module TM2326.
Definition tm := TM_from_str "1LB0RC_0LC1LF_1RD1LE_0RA1RA_0LC1LB_---1LA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2326.

Module TM2327.
Definition tm := TM_from_str "1LB0RC_0LC1LD_1RD1RE_0RA0LF_1RD---_1LC1LB".
Definition tm' := TM_from_str "1LB0RC_0LC1LD_1RD1RE_0RA0LF_1RD---_1LE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2327.

Module TM2328.
Definition tm := TM_from_str "1LB0RC_0LC1LD_1RD1RC_0RA0LE_1LF1LB_1RD---".
Definition tm' := TM_from_str "1LB0RC_0LC1LD_1RD1RC_0RA0LE_0LF0RE_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2328.

Module TM2329.
Definition tm := TM_from_str "1LB0RC_0LC1LD_1RD1RC_0RA0LE_0LF1LB_1LB---".
Definition tm' := TM_from_str "1LB0RC_0LC1LD_1RD1RC_0RA0LE_0LF0RE_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2329.

Module TM2330.
Definition tm := TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LA1LE_1LA0LF_1LD---".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LA1LE_1LA1LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2330.

Module TM2331.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LB_1RC0RF_---1LA".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2331.

Module TM2332.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LB_1RC0RF_---1LA".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LB_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2332.

Module TM2333.
Definition tm := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RC_0RD1RF_0RE---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1RC_0RD1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2333.

Module TM2334.
Definition tm := TM_from_str "1LB0RB_0LC0LF_1RD1LE_0RA0LB_0LD0RA_0RC---".
Definition tm' := TM_from_str "1LB0RB_0LC0LF_1RD1LE_0RA0LB_0LD0RB_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2334.

Module TM2335.
Definition tm := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LE---".
Definition tm' := TM_from_str "1RB0LD_0LC---_0RF1RD_0RE0LB_1LF1RC_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2335.

Module TM2336.
Definition tm := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LE---".
Definition tm' := TM_from_str "1RB0LD_0LC---_0RF1RD_0RE0LB_1LF1RC_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2336.

Module TM2337.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD0RF_1LA---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2337.

Module TM2338.
Definition tm := TM_from_str "1LB0RB_0LC0RD_1RD1LE_0RA0LB_0LD0LF_0RD---".
Definition tm' := TM_from_str "1LB0RB_0LC0RD_1RD1LE_0RA0LB_0LD1LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2338.

Module TM2339.
Definition tm := TM_from_str "1LB0RB_0LC0RD_1RD1LE_0RA0LB_0LD0LF_1RB---".
Definition tm' := TM_from_str "1LB0RB_0LC0RD_1RD1LE_0RA0LB_0LD0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2339.

Module TM2340.
Definition tm := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0LA0LD_0LC---".
Definition tm' := TM_from_str "1LB0RB_0LC1RD_1RD1LA_0RA0LE_0LB0LF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2340.

Module TM2341.
Definition tm := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0RA0LD_0LC---".
Definition tm' := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0LA0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2341.

Module TM2342.
Definition tm := TM_from_str "1LB0RB_0LC0LE_1RD1LA_0RA0LF_0RF---_1RD0LB".
Definition tm' := TM_from_str "1LB0RB_0LC1LE_1RD1LA_0RA0LF_0RD---_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2342.

Module TM2343.
Definition tm := TM_from_str "1LB0RB_0LC0LE_1RD1LA_0RA0LF_0RC---_0LC0LF".
Definition tm' := TM_from_str "1LB0RB_0LC1LE_1RD1LA_0RA0LF_0RD---_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2343.

Module TM2344.
Definition tm := TM_from_str "1LB0RB_0LC1RD_1RD1LA_0RA0LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0LA0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2344.

Module TM2345.
Definition tm := TM_from_str "1RB0RA_0RC0RB_1LD0LE_0LA---_1LE1LF_1RE0LD".
Definition tm' := TM_from_str "1RB0RA_0RC0RB_1LD0LE_0LA---_1LE1LF_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2345.

Module TM2346.
Definition tm := TM_from_str "1RB0RA_0RC0RB_1LD0LE_0LA---_1LE1LF_0LD0LD".
Definition tm' := TM_from_str "1RB0RA_0RC0RB_1LD0LE_0LA---_1LE1LF_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2346.

Module TM2347.
Definition tm := TM_from_str "1LB1LC_0LC1LC_1RD1RE_0LA0RD_0RF0RE_---1LA".
Definition tm' := TM_from_str "1LB1LC_0LC1RE_1RD1RF_0LA0RD_---1LA_0RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2347.

Module TM2348.
Definition tm := TM_from_str "1LB0RE_0LC1LB_1RD0LB_1RA0RB_0RF1RA_0RD---".
Definition tm' := TM_from_str "1LB0RE_0LC1LB_1RD0LB_1RA0RB_0RF0LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2348.

Module TM2349.
Definition tm := TM_from_str "1RB1LC_0RC1RB_1LD0LE_1LA1RF_0RA0LD_1LE---".
Definition tm' := TM_from_str "1RB1LC_0RC1RB_1LD0LE_1LA---_0RF1LE_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2349.

Module TM2350.
Definition tm := TM_from_str "1LB0RC_0LC0LA_1RD1LE_1RA0RD_0RE1LF_0LB---".
Definition tm' := TM_from_str "1LB0RC_0LC0LA_1RD1LE_1RA0RD_0LB1LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2350.

Module TM2351.
Definition tm := TM_from_str "1LB0RC_0LC0LA_1RD1LE_1RA0RD_0LB1LF_0LB---".
Definition tm' := TM_from_str "1LB0RC_0LC0LA_1RD1LE_1RA0RD_0LB1LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2351.

Module TM2352.
Definition tm := TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_---1RF_1RB0RD".
Definition tm' := TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2352.

Module TM2353.
Definition tm := TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1RB0RD".
Definition tm' := TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2353.

Module TM2354.
Definition tm := TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1LB0RD".
Definition tm' := TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2354.

Module TM2355.
Definition tm := TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_---0RA".
Definition tm' := TM_from_str "1RB0LA_0RC0LD_1LD1RD_1LA1RE_1RB0RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2355.

Module TM2356.
Definition tm := TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB0RF_---0RA".
Definition tm' := TM_from_str "1RB0LA_0RC0LD_1LD1RD_1LA1RE_1RB0RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2356.

Module TM2357.
Definition tm := TM_from_str "1RB0LA_0RC1RE_1LD0RC_1LA0RF_---1RD_1RB1RC".
Definition tm' := TM_from_str "1RB1RC_1LA1RF_1LD0RC_1LE0RA_1RB0LE_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2357.

Module TM2358.
Definition tm := TM_from_str "1RB0LA_0RC1RE_1LD0RC_1LA0RF_---1RD_0RA0LA".
Definition tm' := TM_from_str "1RB0LA_0RC1RE_1LD0RC_1LA0RF_---1RD_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2358.

Module TM2359.
Definition tm := TM_from_str "1RB1LE_0RC1RC_1LD0RD_1RA0LA_---0LF_0LD1RA".
Definition tm' := TM_from_str "1RB1LE_0RC1RC_1LD0RD_1RA0LA_---0LF_0LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2359.

Module TM2360.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RA0LF_1RC1RF_---0LA".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2360.

Module TM2361.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RA0LB_1RC1RF_---0LA".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2361.

Module TM2362.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RA0LB_1RC0RF_---1LA".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2362.

Module TM2363.
Definition tm := TM_from_str "1LB1RA_0LC1LE_1RD0LB_1LA0RD_1LF1LC_0LB---".
Definition tm' := TM_from_str "1LB1RA_0LC1LE_1RD0LB_1LA0RD_1LF1LC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2363.

Module TM2364.
Definition tm := TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_1LD---".
Definition tm' := TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1RF1RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2364.

Module TM2365.
Definition tm := TM_from_str "1LB1RA_0LC1LE_1RD0LB_1LA0RD_0LF1LC_0RD---".
Definition tm' := TM_from_str "1LB1RA_0LC1LE_1RD0LB_1LA0RD_1LF1LC_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2365.

Module TM2366.
Definition tm := TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_0LB---".
Definition tm' := TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1RF1RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2366.

Module TM2367.
Definition tm := TM_from_str "1RB1LC_0RC1LE_1LD0RF_0RB0LF_0LA---_0LA0LB".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0LE_0LA0LF_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2367.

Module TM2368.
Definition tm := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0LB0LF_0RA0LD_0RD---".
Definition tm' := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0LA0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2368.

Module TM2369.
Definition tm := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0LB0LF_0RA0LD_0LC---".
Definition tm' := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0LA0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2369.

Module TM2370.
Definition tm := TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB---_1LB0LA_---1LA".
Definition tm' := TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB---_0RF0LA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2370.

Module TM2371.
Definition tm := TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB0RE_---1RF_1RA0RE".
Definition tm' := TM_from_str "1RB1LE_0RC0LB_1LD1RC_1LB0RE_---1RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2371.

Module TM2372.
Definition tm := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LD_1RA1RF_0RD1RB".
Definition tm' := TM_from_str "1LB1LA_0LC0RD_1RA0LA_0RF1RE_0RA1RB_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2372.

Module TM2373.
Definition tm := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LD_1RA1RF_0RD1RB".
Definition tm' := TM_from_str "1LB1LA_0LC0RD_1RA0LA_0RF1RE_0RA1RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2373.

Module TM2374.
Definition tm := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LD_1RA1RF_0RD1RB".
Definition tm' := TM_from_str "1LB1LA_0LC0RD_1RA0LA_0RE0LD_1RF---_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2374.

Module TM2375.
Definition tm := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LA_1RD1RF_0RD1RB".
Definition tm' := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LA_1RA1RF_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2375.

Module TM2376.
Definition tm := TM_from_str "1LB1LA_0LC0RE_1RD0LA_1LB---_1RD1RF_0RA1RB".
Definition tm' := TM_from_str "1LB1LA_0LC0RF_0RD0LA_1RE---_0RA1RB_0RD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2376.

Module TM2377.
Definition tm := TM_from_str "1LB1LA_0LC0RE_1RD0LA_1LB---_1RD1RF_0RA1RB".
Definition tm' := TM_from_str "1LB1LA_0LC0RF_0RD0LA_1RE---_0RA1RB_0RD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2377.

Module TM2378.
Definition tm := TM_from_str "1LB0RF_0LC0LB_1RD1RA_0RC1RE_1LA---_1RA0RA".
Definition tm' := TM_from_str "1LB0RF_0LC0LB_1RD1RA_0RC1RE_1LA---_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2378.

Module TM2379.
Definition tm := TM_from_str "1LB0RF_0LC0LB_1RD1RA_0RC0RE_0RA---_1LD0RA".
Definition tm' := TM_from_str "1LB0RF_0LC0LB_1RD1RA_0RC1RE_1LA---_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2379.

Module TM2380.
Definition tm := TM_from_str "1LB0RF_0LC0LB_1RD1RA_0RC0RE_0RA---_1RA0RA".
Definition tm' := TM_from_str "1LB0RF_0LC0LB_1RD1RA_0RC1RE_1LA---_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2380.

Module TM2381.
Definition tm := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1LC1LE_0LF0LA_---1RC".
Definition tm' := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1LC1LE_1LF0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2381.

Module TM2382.
Definition tm := TM_from_str "1RB0RC_0RC1RA_1LD---_0LD0LE_0RF0RE_1LE0RA".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2382.

Module TM2383.
Definition tm := TM_from_str "1RB0RC_0RC1RA_1LD---_0LD0LE_0RF0RE_0RA---".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2383.

Module TM2384.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RD1LE_1LF---_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RD1LE_1LF---_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2384.

Module TM2385.
Definition tm := TM_from_str "1RB1RF_0RC0RE_1LD0RA_1LD1LA_---1LF_1RA0LF".
Definition tm' := TM_from_str "1RB1RF_0RC1RE_1LD0RA_1LD1LA_---1RF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2385.

Module TM2386.
Definition tm := TM_from_str "1LB0RD_0LC---_1RD1LA_0RE0RA_1LC0LF_1LE0RB".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD1LA_0RE0RA_1LC0LF_1LE1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2386.

Module TM2387.
Definition tm := TM_from_str "1RB0RC_0RC---_1LD1RC_0LE1RA_1RF0LF_0RD0LD".
Definition tm' := TM_from_str "1RB0RC_0LC---_1LD1RC_0LE1RA_1RF0LF_0RD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2387.

Module TM2388.
Definition tm := TM_from_str "1RB0RC_0RC1RA_1LD0RA_0LE---_1RA0LF_0LD1LA".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD0RA_0LE---_1RA0LF_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2388.

Module TM2389.
Definition tm := TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1LE".
Definition tm' := TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2389.

Module TM2390.
Definition tm := TM_from_str "1RB0RF_0RC---_1LD1RD_0LE0LD_1RA1LE_0RD1LB".
Definition tm' := TM_from_str "1RB0RF_0RC---_1LD1RD_0LE0LD_1RA1LE_0RD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2390.

Module TM2391.
Definition tm := TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_0RA1RE_1RE0RC".
Definition tm' := TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_0RA1RE_1LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2391.

Module TM2392.
Definition tm := TM_from_str "1RB---_0RC1RF_1LD0LB_0LE1LE_1RF0LD_0RB0RA".
Definition tm' := TM_from_str "1RB---_0RC1RF_1LD1LD_0LE1LE_1RF0LD_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2392.

Module TM2393.
Definition tm := TM_from_str "1RB---_0RC0RD_1LD1LD_0LE1LE_1RF0LD_0RB0RA".
Definition tm' := TM_from_str "1RB---_0RC1RF_1LD1LD_0LE1LE_1RF0LD_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2393.

Module TM2394.
Definition tm := TM_from_str "1RB---_0RC0RD_1LD0LB_0LE1LE_1RF0LD_0RB0RA".
Definition tm' := TM_from_str "1RB---_0RC1RF_1LD1LD_0LE1LE_1RF0LD_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2394.

Module TM2395.
Definition tm := TM_from_str "1RB1RB_0RC1RF_1LD0LC_0LE0RA_1RE0LD_0RB---".
Definition tm' := TM_from_str "1RB1LE_0RC1RF_1LD0LC_0LE0RA_1RE0LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2395.

Module TM2396.
Definition tm := TM_from_str "1LB0LD_0LC0LE_1RD1LD_0RE0LF_1LA0RD_0RB---".
Definition tm' := TM_from_str "1LB0LD_0LC0LE_1RD1LD_0RE0LF_1LA0RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2396.

Module TM2397.
Definition tm := TM_from_str "1LB1LD_0LC1LB_1RD0LF_0RE1RC_1LA0RD_---1LA".
Definition tm' := TM_from_str "1LB1LD_0LC0RF_1RD0LF_0RE1RC_1LA0RD_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2397.

Module TM2398.
Definition tm := TM_from_str "1LB---_0LC1LF_1RD1LA_0RE0LC_1LA0RD_0LD1LB".
Definition tm' := TM_from_str "1LB---_0LC1LF_1RD1LA_0RE0LC_1LA0RD_0LD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2398.

Module TM2399.
Definition tm := TM_from_str "1RB0RF_0RC0RD_1LD0RE_0LE0LC_1RA0LD_0LD---".
Definition tm' := TM_from_str "1RB1RF_0RC0RD_1LD0RE_0LE0LC_1RA0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2399.

Module TM2400.
Definition tm := TM_from_str "1RB0RF_0RC1RA_1LD0RE_0LE0LC_1RA0LD_0LD---".
Definition tm' := TM_from_str "1RB1RF_0RC1RA_1LD0RE_0LE0LC_1RA0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2400.

Module TM2401.
Definition tm := TM_from_str "1RB---_0RC0RE_1LD1RB_0LE0LC_1RF0LC_1RB1RA".
Definition tm' := TM_from_str "1RB---_0RC0RE_1LD1RB_0LE0LC_1RF0LC_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2401.

Module TM2402.
Definition tm := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_1LC0RC_0LA1LB".
Definition tm' := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_1LC0RC_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2402.

Module TM2403.
Definition tm := TM_from_str "1LB1LF_0LC1LF_1RD0LA_0RE0LE_1LA0RC_1LA---".
Definition tm' := TM_from_str "1LB1LF_0LC1LF_1RD0LA_0RE0LE_1LF0RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM2403.

Module TM2404.
Definition tm := TM_from_str "1LB1LE_0LC1LF_1RD0LA_0RE0LE_1LA0RC_0RA---".
Definition tm' := TM_from_str "1LB1LE_0LC1LF_1RD0LA_0RE0LE_1LA0RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2404.

Module TM2405.
Definition tm := TM_from_str "1LB1LF_0LC1LE_1RD0LA_0RE0LE_1LA0RC_1LA---".
Definition tm' := TM_from_str "1LB1LF_0LC1LE_1RD0LA_0RE0LE_1LA0RC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2405.

Module TM2406.
Definition tm := TM_from_str "1RB0RF_0RC0RE_1LD1RB_0LE0LC_1RA0LC_0LE---".
Definition tm' := TM_from_str "1RB---_0RC0RE_1LD1RB_0LE0LC_1RF0LC_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2406.

Module TM2407.
Definition tm := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_0LA0RC_0LA0RF".
Definition tm' := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_1LC0RC_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2407.

Module TM2408.
Definition tm := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_0LA0RC_0LA1LB".
Definition tm' := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_1LC0RC_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2408.

Module TM2409.
Definition tm := TM_from_str "1LB0LC_0LC1LA_1RD1RE_0RE0RF_0LA0RC_---1RA".
Definition tm' := TM_from_str "1LB0LC_1RB1LA_1RD1RE_0RE0RF_0LA0RC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2409.

Module TM2410.
Definition tm := TM_from_str "1RB0RF_0RC0RA_1LD1RC_0LE0RE_1RA0LB_1LC---".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1LD1RC_0LE0RE_1RA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2410.

Module TM2411.
Definition tm := TM_from_str "1RB1RF_0RC0RA_1LD1RC_0LE0LE_1RA0LB_1LE---".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1LD1RC_0LE0RE_1RA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2411.

Module TM2412.
Definition tm := TM_from_str "1RB0RF_0RC0RA_1LD1RC_0LE0LE_1RA0LB_1LC---".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1LD1RC_0LE0RE_1RA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2412.

Module TM2413.
Definition tm := TM_from_str "1LB0RF_0LC0LB_1RD0LE_0RE---_1RA0RB_0RB1RC".
Definition tm' := TM_from_str "1LB0RF_0LC0LB_1RD0LE_0RE---_1RA0RB_1LD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2413.

Module TM2414.
Definition tm := TM_from_str "1RB0RC_0RC1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2414.

Module TM2415.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LE---_1RF1RE_1RA1LF".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RA1LF_0RF1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2415.

Module TM2416.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LE---_1RF1RE_1RA1LF".
Definition tm' := TM_from_str "1LB---_0LC0LB_1RD0RF_1RE---_1RF1LE_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2416.

Module TM2417.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LE---_1RF1RE_1RA1LF".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_0RD0RA_1LE---_1RE1RF_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2417.

Module TM2418.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LE---_1RF1RE_1RA1LF".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_0RC0LD_1RE0RA_1RF---_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2418.

Module TM2419.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2419.

Module TM2420.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_0RF1RA_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2420.

Module TM2421.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_0LC0RD_1LE0LA_1LF---_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2421.

Module TM2422.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_0LC0RD_1LE0LA_1LF---_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2422.

Module TM2423.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA0LA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2423.

Module TM2424.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RF_1LC0LE".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2424.

Module TM2425.
Definition tm := TM_from_str "1RB---_0RC0RB_1LD0LF_1LE---_1LF1RF_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2425.

Module TM2426.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1LF_0RC1RC".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2426.

Module TM2427.
Definition tm := TM_from_str "1LB---_0LC0RA_1RD0LB_1RE1RE_1LC1RF_0RC0RB".
Definition tm' := TM_from_str "1LB---_0LC0RA_1RD0LB_1RE0LF_1LC1RF_0RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2427.

Module TM2428.
Definition tm := TM_from_str "1LB---_0LC0RA_1RD0LB_1RE0RC_1LC1RF_0RC0RB".
Definition tm' := TM_from_str "1LB---_0LC0RA_1RD0LB_1RE0LE_1LC1RF_0RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2428.

Module TM2429.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_1RA1LF".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2429.

Module TM2430.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1LE0LB_1RC0RF_---1LA".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_0LA0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2430.

Module TM2431.
Definition tm := TM_from_str "1LB1RA_0LC0LB_1RD0RA_1RE1RF_---0RF_1LC1RF".
Definition tm' := TM_from_str "1LB1RA_0LC0LB_1RD0RA_1RE1LF_---0RF_1LC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2431.

Module TM2432.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RF_1RE---_1RA0RF_1LB1RE".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD0RA_1RE---_1RF1LF_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2432.

Module TM2433.
Definition tm := TM_from_str "1LB1RE_0LC0LB_1RD0RF_1RE---_1RA0RF_1LB1RC".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD0RF_1RE---_1RA1LF_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2433.

Module TM2434.
Definition tm := TM_from_str "1RB0LB_0RC0RB_1LD0LF_1LE---_1LA0LF_1RB1LC".
Definition tm' := TM_from_str "1RB0LB_0RC0RB_1LD0LF_1LE---_1LA1RF_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2434.

Module TM2435.
Definition tm := TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RA_0LA1LE_0LD1RE".
Definition tm' := TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RA_0LA1LE_0LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2435.

Module TM2436.
Definition tm := TM_from_str "1RB---_0RC1RD_1LD0RD_1LE1RC_1RF0LE_1LB1RA".
Definition tm' := TM_from_str "1RB---_0RC1RD_1LD0RD_1LE1RC_1RF0LE_1RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2436.

Module TM2437.
Definition tm := TM_from_str "1LB1RB_0LC1LF_1RD0LF_1RE---_1LA0RE_0RD1LE".
Definition tm' := TM_from_str "1LB1LE_0LC1LF_1RD0LF_1RE---_1LA0RE_0RD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2437.

Module TM2438.
Definition tm := TM_from_str "1LB0RD_0LC---_1RD0LF_1RE0RA_0RA1RD_0LB1LD".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD0LF_1RE0RA_1LE1RD_0LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2438.

Module TM2439.
Definition tm := TM_from_str "1RB0LC_0RC0RA_1LD0RB_1LE0LF_0LA1LD_0RB---".
Definition tm' := TM_from_str "1RB0LC_0RC0RA_1LD0RB_1LE1LF_0LA1LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2439.

Module TM2440.
Definition tm := TM_from_str "1LB1RE_0LC0LB_1RD1LB_1RE---_1RF0RD_0RA1RF".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD1LB_1RE---_1LF0RD_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2440.

Module TM2441.
Definition tm := TM_from_str "1LB1RE_0LC0LB_1RD1LB_1RE---_1RF0RD_0RA0LA".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD1LB_1RE---_1LF0RD_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2441.

Module TM2442.
Definition tm := TM_from_str "1LB0LA_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RC".
Definition tm' := TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2442.

Module TM2443.
Definition tm := TM_from_str "1RB0LC_0RC1RE_1LD0LF_1LE0RA_0LA0LD_0RE---".
Definition tm' := TM_from_str "1RB---_0RC1RE_1LD0LA_1LE0RF_0LF0LD_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2443.

Module TM2444.
Definition tm := TM_from_str "1LB1RA_0LC1LD_1RD0RA_1RE0RF_0LA1RC_---0LB".
Definition tm' := TM_from_str "1LB1RC_0LC1LD_1RD0RF_1RA0RE_---0LB_1LB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2444.

Module TM2445.
Definition tm := TM_from_str "1LB1LA_0LC0LE_1RD1RE_1RE1RC_1LF0RC_---0LA".
Definition tm' := TM_from_str "1LB1LA_0LC0LE_1RD1RE_1LD1RC_1LF0RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2445.

Module TM2446.
Definition tm := TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0LB_0LF0LC_1RB0RB".
Definition tm' := TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_0RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2446.

Module TM2447.
Definition tm := TM_from_str "1RB0RB_0RC0LF_1LD0RB_1LE0LB_0LA0LC_0RE---".
Definition tm' := TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_0RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2447.

Module TM2448.
Definition tm := TM_from_str "1LB1RE_0LC0LA_1RD0LA_1RE1RF_0RA0RC_1RE---".
Definition tm' := TM_from_str "1LB1RF_0LC0LA_1RD0LA_0LD1RE_1RF---_0RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2448.

Module TM2449.
Definition tm := TM_from_str "1LB1RE_0LC0LA_1RD0LA_1RE0RF_0RA0RC_0LC---".
Definition tm' := TM_from_str "1LB1RF_0LC0LA_1RD0LA_0LD1RE_1RF---_0RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2449.

Module TM2450.
Definition tm := TM_from_str "1RB1RD_0RC1RF_1LD0LD_1LE---_1RE1LB_0RA0RB".
Definition tm' := TM_from_str "1RB1RD_0RC1RF_1LD0LD_1LE---_1RF1LB_0RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2450.

Module TM2451.
Definition tm := TM_from_str "1RB0RE_0RC0LC_1LD1RA_1LE1LD_1RF0RB_---1RB".
Definition tm' := TM_from_str "1RB0RE_0RC0LC_1LD1RA_1LE1LD_1RF0RB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2451.

Module TM2452.
Definition tm := TM_from_str "1RB0RE_0RC0LC_1LD1RA_1LE1LD_0RF0RB_---1LA".
Definition tm' := TM_from_str "1RB0RE_0RC0LC_1LD1RA_1LE1LD_1RF0RB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2452.

Module TM2453.
Definition tm := TM_from_str "1RB0LC_0RC0RA_1LD0RB_1LE0LF_0LA0LB_0RB---".
Definition tm' := TM_from_str "1RB0LC_0RC0RA_1LD0RB_1LE1LF_0LA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2453.

Module TM2454.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA0LA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2454.

Module TM2455.
Definition tm := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA1RA_0LA0RF".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA1RA_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2455.

Module TM2456.
Definition tm := TM_from_str "1RB1RF_0RC0RD_1LD0RA_1LE1LF_---1LA_1RA0LF".
Definition tm' := TM_from_str "1RB1RF_0RC1RE_1LD0RA_1LD1LA_---1RF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2456.

Module TM2457.
Definition tm := TM_from_str "1LB0RA_0LC0LB_1RD1RF_1RE1RD_0RC1RA_0LA---".
Definition tm' := TM_from_str "1LB---_0LC0LB_1RD0RA_1RE1RD_0RC1RF_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2457.

Module TM2458.
Definition tm := TM_from_str "1LB0RA_0LC0LB_1RD1RF_1RE0RB_0RC1RA_0LA---".
Definition tm' := TM_from_str "1LB---_0LC0LB_1RD0RA_1RE0RB_0RC1RF_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2458.

Module TM2459.
Definition tm := TM_from_str "1LB0RA_0LC0LB_1RD0RA_1RE1RF_0RC1RA_1RE---".
Definition tm' := TM_from_str "1LB0RA_0LC0LB_1RD0RA_0LD1RE_1RF---_0RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2459.

Module TM2460.
Definition tm := TM_from_str "1LB0RA_0LC0LB_1RD0RA_1RE0RF_0RC1RA_0LC---".
Definition tm' := TM_from_str "1LB0RA_0LC0LB_1RD0RA_0LD1RE_1RF---_0RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2460.

Module TM2461.
Definition tm := TM_from_str "1LB1RD_0LC0LB_1RD1LB_1RE1RF_0RA0LA_0RD---".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_1RD1LB_1RE1RF_0RA1RE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2461.

Module TM2462.
Definition tm := TM_from_str "1LB0RB_0LC1RF_1RD1LD_1RE0LB_0RA0LA_0LD---".
Definition tm' := TM_from_str "1LB0RB_0LC1RF_1RD1LD_1RE0LB_0RA1RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2462.

Module TM2463.
Definition tm := TM_from_str "1LB0RB_0LC0LF_1RD0LD_1RE1RA_---0RA_1LC0RB".
Definition tm' := TM_from_str "1LB0RB_0LC0LF_1RD0LD_1RE1RA_---0RA_1LC1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2463.

Module TM2464.
Definition tm := TM_from_str "1LB0RB_0LC0LF_1RD1LB_1RE1RA_---0RA_1LC0RB".
Definition tm' := TM_from_str "1LB0RB_0LC0LF_1RD1LB_1RE1RA_---0RA_1LC1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2464.

Module TM2465.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA1RE".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2465.

Module TM2466.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF0RA_1RA0RC".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LA_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2466.

Module TM2467.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA1RB".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2467.

Module TM2468.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2468.

Module TM2469.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2469.

Module TM2470.
Definition tm := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA0LA_0LA0RF".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA1RA_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2470.

Module TM2471.
Definition tm := TM_from_str "1LB1LA_0LC1RE_1RD1LC_1LE0RF_---1RF_0RE0RA".
Definition tm' := TM_from_str "1LB1LA_0LC1RE_1RD1LC_0RA0RF_---1RF_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2471.

Module TM2472.
Definition tm := TM_from_str "1RB0LC_0RC0RD_1LD1LA_1RE0LE_1RA0LF_---1LA".
Definition tm' := TM_from_str "1RB0LC_0RC0RD_1LD1LA_1RE0LE_1RA1LF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2472.

Module TM2473.
Definition tm := TM_from_str "1RB1LD_0RC0RE_1LD---_1RE1LA_1RF0LD_0RA0RD".
Definition tm' := TM_from_str "1RB1LE_0RC0RF_1LD---_0RA0RE_1RF1LA_1RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2473.

Module TM2474.
Definition tm := TM_from_str "1LB1RD_0LC0LD_1RD0LA_1LE0RF_0LC1LC_---0RA".
Definition tm' := TM_from_str "1LB0RE_0LC0LD_1RD0LA_1LE0RF_0LC1LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2474.

Module TM2475.
Definition tm := TM_from_str "1LB0RE_0LC1LE_0LD0LE_1RA---_0RF1LA_0LA1RF".
Definition tm' := TM_from_str "1LB0RE_0LC1LE_1LD0LE_1LE---_0RF1LA_0LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2475.

Module TM2476.
Definition tm := TM_from_str "1LB0LF_0LC1RE_0LD1RF_1RA---_1RB0RE_1LA0LE".
Definition tm' := TM_from_str "1LB0LF_0LC1RE_1LD1RF_1RE---_1RB0RE_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2476.

Module TM2477.
Definition tm := TM_from_str "1RB1LF_0RC1LE_0RD0RA_1LD0RE_---1RA_1RA0LF".
Definition tm' := TM_from_str "1RB1LF_0RC1LF_0RD0RA_1LD0RE_---1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2477.

Module TM2478.
Definition tm := TM_from_str "1RB1LF_0RC1LC_0RD0RA_1LD0RE_---1RA_1RA0LF".
Definition tm' := TM_from_str "1RB1LF_0RC1LF_0RD0RA_1LD0RE_---1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2478.

Module TM2479.
Definition tm := TM_from_str "1LB0RF_0LC0LA_0LD0LE_1RD0RE_1LA0RE_1LD---".
Definition tm' := TM_from_str "1LB1RF_0LC0LA_0LD0LE_1RD0RE_1LA0RE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2479.

Module TM2480.
Definition tm := TM_from_str "1LB0RF_0LC0LA_0LD0LE_1RD0RE_1LA0RE_1LD---".
Definition tm' := TM_from_str "1LB1RF_0LC0LA_0LD0LE_1RD0RE_1LA0RE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2480.

Module TM2481.
Definition tm := TM_from_str "1RB1LD_0RC---_0RD0LA_0LE1RF_1LC1RB_1RE0LA".
Definition tm' := TM_from_str "1RB1LB_0LC1RF_1LE1RD_0RE---_0RB0LA_1RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2481.

Module TM2482.
Definition tm := TM_from_str "1LB0RF_0LC1RA_0LD0LE_0RE0LF_1RA---_0RA0RB".
Definition tm' := TM_from_str "1LB0RF_0LC1RA_0LD1LE_0RE0LF_1RA---_0RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2482.

Module TM2483.
Definition tm := TM_from_str "1LB0RF_0LC1RA_0LD0LE_0RE1LB_1RA---_0RA0RB".
Definition tm' := TM_from_str "1LB0RF_0LC1RA_0LD1LE_0RE1LB_1RA---_0RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2483.

Module TM2484.
Definition tm := TM_from_str "1LB1LE_0LC1LA_0LD---_0LE0RD_1RF0RB_1RA0RF".
Definition tm' := TM_from_str "1LB1LE_0LC1LA_0LD---_0LE1RF_1RF0RB_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2484.

Module TM2485.
Definition tm := TM_from_str "1RB1RE_0RC1RB_0RD0LD_0RE---_0RF0LF_1LF1LA".
Definition tm' := TM_from_str "1RB1RE_0RC1RB_0RD0RF_0RE---_0RF0LF_1LF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2485.

Module TM2486.
Definition tm := TM_from_str "1RB1RE_0RC1RB_0RD0RF_0RE---_1LB0LF_1LF1LA".
Definition tm' := TM_from_str "1RB1RE_0RC1RB_0RD0RF_0RE---_0RF0LF_1LF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2486.

Module TM2487.
Definition tm := TM_from_str "1RB1LD_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE".
Definition tm' := TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2487.

Module TM2488.
Definition tm := TM_from_str "1LB0RC_0LC0LA_0LD---_1RE0LA_0RE0RF_1LF1LB".
Definition tm' := TM_from_str "1LB1RE_0LC0LA_0LD---_1RE0LA_0RE0RF_1LF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2488.

Module TM2489.
Definition tm := TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LE---_0LC0RC_1RA0LA".
Definition tm' := TM_from_str "1RB1LA_1LB1RC_0LD0RD_0RE0LF_1LC---_1RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2489.

Module TM2490.
Definition tm := TM_from_str "1RB1LC_0RC0RF_0RD0LA_1LE0RE_0LC1RA_---1LC".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_0RD0LA_1LE0RE_0LC1RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2490.

Module TM2491.
Definition tm := TM_from_str "1RB---_0RC0LE_0RD1RF_1LE0LA_1LB0LD_1LC0RD".
Definition tm' := TM_from_str "1RB---_0RC0LE_0RD1RF_1LE0LA_1LB0LD_0RD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2491.

Module TM2492.
Definition tm := TM_from_str "1RB---_0RC0LE_0RD1RF_1LE0LA_1LB0LD_0RD0LC".
Definition tm' := TM_from_str "1RB---_0RC0LE_0RD1RF_1LE0LA_1LB0LD_0RD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2492.

Module TM2493.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0RD0RA_1LE0LF_1LA0LF_1LE---".
Definition tm' := TM_from_str "1RB0LE_0RC0RA_0RD0RA_1LE0LD_1LA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2493.

Module TM2494.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0RD1LC_1LE0RF_1LA0LD_1RE---".
Definition tm' := TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE0RF_1LA0LD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2494.

Module TM2495.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0RD1RF_1LE0LD_1LA0LD_0LB---".
Definition tm' := TM_from_str "1RB---_0RC0RF_0RD0RA_1LE0LD_1LF0LD_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2495.

Module TM2496.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0RD1RF_1LE0LD_1LA1LC_0LB---".
Definition tm' := TM_from_str "1RB---_0RC0RF_0RD0RA_1LE0LD_1LF1LC_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2496.

Module TM2497.
Definition tm := TM_from_str "1LB0RE_0LC0LA_0RD0LF_1RA0RC_1RD---_1LB0RB".
Definition tm' := TM_from_str "1LB0RE_0LC0LA_0RD0LF_1RA0RC_1RD---_1LB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2497.

Module TM2498.
Definition tm := TM_from_str "1LB0RE_0LC0LF_0RD0LA_1RA1RC_0RC---_1RA1LB".
Definition tm' := TM_from_str "1LB0RE_0LC1LF_0RD0LA_1RA1RC_0RC---_1LF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2498.

Module TM2499.
Definition tm := TM_from_str "1RB1LD_0RC0LD_0LD0RE_1LA1RB_---0RF_0LB0RB".
Definition tm' := TM_from_str "1RB1LD_0RC0LD_0LD0RE_1LA1RB_---0RF_0LD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2499.

Module TM2500.
Definition tm := TM_from_str "1LB1RA_0LC1RD_0RD0LE_1RA0RA_1LF1RE_---1LB".
Definition tm' := TM_from_str "1LB1RA_0LC1RD_1RD0LE_1LD0RA_1LF1RE_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2500.

Module TM2501.
Definition tm := TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0LF_1RD---_0RB0RF".
Definition tm' := TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0LA_0RF---_1LC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2501.

Module TM2502.
Definition tm := TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_0RD---".
Definition tm' := TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0LE1RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2502.

Module TM2503.
Definition tm := TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_0LC---".
Definition tm' := TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0LE1RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2503.

Module TM2504.
Definition tm := TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD0RF_0RC---".
Definition tm' := TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2504.

Module TM2505.
Definition tm := TM_from_str "1LB0RA_0LC0LF_0RD1LE_1RA0RC_1LB1LD_0LE---".
Definition tm' := TM_from_str "1LB0RA_0RC1LE_1RA1LD_0LB0LF_1LD1LC_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2505.

Module TM2506.
Definition tm := TM_from_str "1LB0RA_0LC0LF_0RD1LE_1RA1LB_1LB1LD_0LE---".
Definition tm' := TM_from_str "1LB0RA_0RC1LE_1RA1LD_0LB0LF_1LD1LC_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2506.

Module TM2507.
Definition tm := TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB---_1RD1RF_1RF1RE".
Definition tm' := TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB---_1RD1RF_1LF1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2507.

Module TM2508.
Definition tm := TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB---_1RB1RF_1RF1RD".
Definition tm' := TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB---_0LC1RF_1RF1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2508.

Module TM2509.
Definition tm := TM_from_str "1LB0LF_0LC0RD_0RD1LA_1RB1RE_1RE1RD_---0LA".
Definition tm' := TM_from_str "1LB0LF_0LC0RD_0RD1LA_1RB1RE_1LE1RD_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2509.

Module TM2510.
Definition tm := TM_from_str "1LB0LA_0LC0RD_0RD1LA_1RB1RE_1RF1RD_1RE---".
Definition tm' := TM_from_str "1LB0LA_0LC0RD_0RD1LA_1RB1RE_1RF1RD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2510.

Module TM2511.
Definition tm := TM_from_str "1LB0LA_0LC0RD_0RD1LA_1RB0LE_0RF---_1RF1RD".
Definition tm' := TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB---_0LC1RF_1RF1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2511.

Module TM2512.
Definition tm := TM_from_str "1LB0RC_0LC---_0RD1LE_1LC1RD_0LC0LF_1LC0LA".
Definition tm' := TM_from_str "1LB0RC_0RC---_0RE1LD_0LC0LF_1LC1RE_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2512.

Module TM2513.
Definition tm := TM_from_str "1LB0RA_0LC0LE_0RD1LF_0RD1RA_1RF---_1RA0LF".
Definition tm' := TM_from_str "1LB0RA_0LC1LE_0RD1LF_0RD1RA_1RD---_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2513.

Module TM2514.
Definition tm := TM_from_str "1RB0LA_0RC0RB_0LD1LA_1LD1LE_1LF1RA_0LA---".
Definition tm' := TM_from_str "1RB0LA_0RC0RB_0LD1LA_1LD1LE_1LF1RA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2514.

Module TM2515.
Definition tm := TM_from_str "1RB---_0RC0RB_0LD1LF_1LD1LE_1RC1RF_1LA0LF".
Definition tm' := TM_from_str "1RB---_0RC0RB_0LD1LF_1LD1LE_0LF1RF_1LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2515.

Module TM2516.
Definition tm := TM_from_str "1LB0RF_0LC0LB_0RD1RE_1RD0RE_1LB0RA_---1LC".
Definition tm' := TM_from_str "1LB0RF_0LC0LB_0RD1RE_1RD0RE_1LB0RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2516.

Module TM2517.
Definition tm := TM_from_str "1LB0RE_0LC0LB_0RD1RE_1RD0RA_1RA0RF_---0RE".
Definition tm' := TM_from_str "1LB0RE_0LC0LB_0RD1RE_1RD0RA_1RA1RF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2517.

Module TM2518.
Definition tm := TM_from_str "1RB1LD_0RC0RB_0LD0LF_0LE---_1LA1LD_1LF1LE".
Definition tm' := TM_from_str "1RB1RF_0RC0RB_0LD0LF_0LE---_1LA1LD_1LF1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2518.

Module TM2519.
Definition tm := TM_from_str "1RB1LC_0RC0RB_0LD0RE_1LE0RF_1LA0LF_0LB---".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_0LD0RE_1RC1LE_1LA0LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2519.

Module TM2520.
Definition tm := TM_from_str "1RB1LC_0RC0RB_0LD0RE_1LE1LE_1LA0LF_0LB---".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_0LD0RE_1RC1LE_1LA0LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2520.

Module TM2521.
Definition tm := TM_from_str "1RB1LC_0RC0RB_0LD0RE_1LE0RC_1LA0LF_0LB---".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_0LD0RE_1RC1LE_1LA0LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2521.

Module TM2522.
Definition tm := TM_from_str "1LB1RF_0LC0LB_0RD1LB_1RE---_0RA1RE_1RE1RC".
Definition tm' := TM_from_str "1LB1RF_0LC0LB_0RD1LB_1RE---_0RA1RE_1LE1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2522.

Module TM2523.
Definition tm := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE0RF_0RA1RE_1RD---".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE0RF_0RA1RE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2523.

Module TM2524.
Definition tm := TM_from_str "1RB1LC_0RC0RA_0LD1RB_1LE1LC_1RF1LD_---1RE".
Definition tm' := TM_from_str "1LB1LC_0RC0RA_0LD1RB_1LE1LC_1RF1LD_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2524.

Module TM2525.
Definition tm := TM_from_str "1RB0RC_0RC1RA_0LD1LC_1LE1LA_1RF1RC_---0RE".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_0LD1LC_1LE1LA_1RF1RC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2525.

Module TM2526.
Definition tm := TM_from_str "1RB0RC_0RC1RA_0LD1LC_1LE1LA_1RF1LC_---0RE".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_0LD1LC_1LE1LA_1RF1LC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2526.

Module TM2527.
Definition tm := TM_from_str "1RB0LB_0RC1RC_0LD1RD_1LE1RF_---1LA_0RB0RA".
Definition tm' := TM_from_str "1RB0LD_0RC1RC_0LD1RD_1LE1RF_---1LA_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2527.

Module TM2528.
Definition tm := TM_from_str "1LB1RF_0LC0LB_0RD1LB_1RE---_0RA0LA_1RE1RC".
Definition tm' := TM_from_str "1LB1RF_0LC0LB_0RD1LB_1RE---_0RA1RE_1LE1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2528.

Module TM2529.
Definition tm := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE1RF_0RA0LA_0RD---".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE1RF_0RA1RE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2529.

Module TM2530.
Definition tm := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE0RF_0RA0LA_1LE---".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE0RF_0RA1RE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2530.

Module TM2531.
Definition tm := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE0RF_0RA0LA_1RD---".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE0RF_0RA1RE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2531.

Module TM2532.
Definition tm := TM_from_str "1LB1RE_0LC0LB_0RD0RA_1LE---_1RF1RC_1RA1LF".
Definition tm' := TM_from_str "1LB1RF_0LC0LB_1RD0RA_1LE---_1RA1LE_1RE1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2532.

Module TM2533.
Definition tm := TM_from_str "1LB1RC_0LC0LB_0RD0RA_1LE---_1RF1LA_1LB1RE".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD0RF_1RE---_1RA1LF_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2533.

Module TM2534.
Definition tm := TM_from_str "1LB1RC_0LC0LB_0RD0RA_1LE---_1RF0RA_1LB1RE".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD0RF_1RE---_1RA1LF_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2534.

Module TM2535.
Definition tm := TM_from_str "1LB0RC_0LC0LB_0RD0LA_1LE---_1RF0RC_1LC0RE".
Definition tm' := TM_from_str "1LB0RC_0LC0LB_1RD0LA_0RE---_1RF0RC_1LC0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2535.

Module TM2536.
Definition tm := TM_from_str "1RB1LF_0RC1RB_0LD0LA_1RE---_1LA0RE_1RE1LC".
Definition tm' := TM_from_str "1RB1LE_0RC1RB_1LD0LA_1LE---_1RF1LC_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2536.

Module TM2537.
Definition tm := TM_from_str "1LB0RE_0LC0LA_0RD0LD_1LE1LF_1RA0RC_0LC---".
Definition tm' := TM_from_str "1LB0RF_0RC0LA_1LF1LD_0LE---_0RC0LC_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2537.

Module TM2538.
Definition tm := TM_from_str "1LB0RE_0LC0LA_0RD0LD_1LE0LF_1RA0RC_0RA---".
Definition tm' := TM_from_str "1LB0RF_0RC0LA_1LF1LD_0LE---_0RC0LC_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2538.

Module TM2539.
Definition tm := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA1LF".
Definition tm' := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1RF---_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2539.

Module TM2540.
Definition tm := TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RE0RA_0LF1LA_---1LB".
Definition tm' := TM_from_str "1LB1RD_0LC0LE_1RD0RA_1RE0RA_0LF1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2540.

Module TM2541.
Definition tm := TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RF0RE_0RB0RC_---0LC".
Definition tm' := TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RF0RE_0RB0LE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2541.

Module TM2542.
Definition tm := TM_from_str "1RB1LD_0RC0RF_1LC1RA_1LE0LA_---1LD_1RD1RF".
Definition tm' := TM_from_str "1RB1LE_0RC0RD_0LD1RA_1RE1RD_1LF0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2542.

Module TM2543.
Definition tm := TM_from_str "1LB0RD_0LC0RA_1RC1LA_1RF1LE_1RB---_0LD0RF".
Definition tm' := TM_from_str "1LB0RE_0LC0RA_1RD1LA_1RB---_1RF1LD_0LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2543.

Module TM2544.
Definition tm := TM_from_str "1RB0RA_0RC0RB_1LC0LD_1LE1RB_1RA0LF_0LA---".
Definition tm' := TM_from_str "1RB0RA_0RC0RB_1LC0LD_1LE0RF_1RA0LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2544.

Module TM2545.
Definition tm := TM_from_str "1RB0LF_0RC0RB_1LC0LD_1LE0RA_1LA0LD_0RC---".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LE0RA_1LA0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2545.

Module TM2546.
Definition tm := TM_from_str "1RB1RB_0RC---_1LC0LD_0LE0LD_0RA0RF_1RF1RA".
Definition tm' := TM_from_str "1RB0LF_0RC---_1LC0LD_0LE0LD_0RA0RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2546.

Module TM2547.
Definition tm := TM_from_str "1RB1RA_0RC---_1LC0LD_0LE0LD_0RA0RF_1RF1LA".
Definition tm' := TM_from_str "1RB1RA_0RC---_1LC0LD_0LE0LD_0RA0RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2547.

Module TM2548.
Definition tm := TM_from_str "1RB0RF_0RC1LE_1LC0LD_1RA1LD_1LC1RE_---0RC".
Definition tm' := TM_from_str "1RB0RF_0RC1RE_1LC0LD_1RA1LD_1LC1RE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2548.

Module TM2549.
Definition tm := TM_from_str "1LB0RF_0LC0LA_1RC1RD_0LE0RB_---1RA_0RE0LC".
Definition tm' := TM_from_str "1LB0RB_0LC0LD_1RC1RA_1LB0RE_0RF0LC_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2549.

Module TM2550.
Definition tm := TM_from_str "1LB1LF_0LC0RA_1RC1LD_1LA0RE_0LA0RD_0LA---".
Definition tm' := TM_from_str "1LB1LF_0LC0LA_1RC1LD_1LA0RE_0LA0RD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2550.

Module TM2551.
Definition tm := TM_from_str "1LB1LE_0LC0RA_1RC1LD_1RE0RD_0LA1LF_---1LA".
Definition tm' := TM_from_str "1LB1LE_0LC0LA_1RC1LD_1RE0RD_0LA1LF_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2551.

Module TM2552.
Definition tm := TM_from_str "1LB1RE_0LC0LB_1RC1LD_1RC0RA_1RF---_1RA0LC".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RC1LD_0RA0RC_1RF---_1RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2552.

Module TM2553.
Definition tm := TM_from_str "1LB1RE_0LC0LB_1RC1LD_0RA0RA_1RF---_1RA0LC".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RC1LD_0RA0RC_1RF---_1RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2553.

Module TM2554.
Definition tm := TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RB_0LF---_0LA0LE".
Definition tm' := TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2554.

Module TM2555.
Definition tm := TM_from_str "1RB---_0RC1RF_1LB1LD_0LE1LE_1RF0LD_0RB0RA".
Definition tm' := TM_from_str "1RB---_0RC1RF_1LD1LD_0LE1LE_1RF0LD_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2555.

Module TM2556.
Definition tm := TM_from_str "1RB---_0RC0RD_1LB1LD_0LE1LE_1RF0LD_0RB0RA".
Definition tm' := TM_from_str "1RB---_0RC1RF_1LD1LD_0LE1LE_1RF0LD_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2556.

Module TM2557.
Definition tm := TM_from_str "1LB0RD_0LC---_1RB1LD_1LE1RE_1RF0LC_1RB0RA".
Definition tm' := TM_from_str "1LB0RD_0LC---_1LD1LD_1LE1RE_1RF0LC_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2557.

Module TM2558.
Definition tm := TM_from_str "1LB0RD_0LC---_1RB1LD_1LE1RE_1RF0LC_0RB0RA".
Definition tm' := TM_from_str "1LB0RD_0LC---_1LD1LD_1LE1RE_1RF0LC_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2558.

Module TM2559.
Definition tm := TM_from_str "1LB1RD_0LC0RA_1RA0LE_0RA1RD_1LF1RE_---0LD".
Definition tm' := TM_from_str "1LB1RA_0LC1RD_1RD0LE_1LD0RA_1LF1RE_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2559.

Module TM2560.
Definition tm := TM_from_str "1LB1RD_0LC1LC_1RA1LF_1LE1RA_---0LD_0LB0RA".
Definition tm' := TM_from_str "1LB1RD_0LC1LC_1RA1LF_1LE0RB_---0LD_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2560.

Module TM2561.
Definition tm := TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF1LE_0RF1LA_---1RB".
Definition tm' := TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF1LE_0RF0LB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2561.

Module TM2562.
Definition tm := TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LE1LE_0RF1LA_---1RB".
Definition tm' := TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LE1LE_0RF0LB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2562.

Module TM2563.
Definition tm := TM_from_str "1LB0LC_0LC0RD_1RA0LE_0RA1RD_1LF1RE_---0LD".
Definition tm' := TM_from_str "1LB1RA_0LC1RD_1RD0LE_1LD0RA_1LF1RE_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2563.

Module TM2564.
Definition tm := TM_from_str "1RB1LC_0RC0RD_1LA0LE_1RC1LA_0LF0RB_0LC---".
Definition tm' := TM_from_str "1RB1LC_0RC0RD_1LA0LE_1RC0LB_0LF0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2564.

Module TM2565.
Definition tm := TM_from_str "1LB1RC_0LC1RD_1RA0RE_---0RA_0LA1RF_0RA0RD".
Definition tm' := TM_from_str "1LB0RE_0LC1RE_1RD0RF_1LB1RC_---0RD_0LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2565.

Module TM2566.
Definition tm := TM_from_str "1RB0LE_0RC1RD_1LA0RB_0RE1RA_1LF1LA_0LA---".
Definition tm' := TM_from_str "1RB0LE_0RC1RD_1LD0RB_0RE1RA_1LF1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2566.

Module TM2567.
Definition tm := TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LC---_1LF0RE_0LF0LA".
Definition tm' := TM_from_str "1RB1RE_0RC1RD_1LA1RC_1RC---_1LF0RE_0LF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2567.

Module TM2568.
Definition tm := TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LC---_1LF1RE_0LA0LF".
Definition tm' := TM_from_str "1RB0RE_0RC1RD_1LA1RC_1RC---_1LF1RE_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2568.

Module TM2569.
Definition tm := TM_from_str "1RB1LD_1LC0RB_1RF1RD_1LE0LA_1LF---_1LA1RF".
Definition tm' := TM_from_str "1RB1LD_0LC0RB_1RE1LD_1LE0LA_1LF---_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2569.

Module TM2570.
Definition tm := TM_from_str "1RB1LD_1LC1LB_0RE1RD_1RC0LA_1LA0RF_---0LD".
Definition tm' := TM_from_str "1RB1LD_1LC1LB_0RE1RD_1RC0LA_1LA1RF_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2570.

Module TM2571.
Definition tm := TM_from_str "1LB1RB_1RC0LE_0RD1LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD1LD_1RA0RE_1RB1RB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2571.

Module TM2572.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0LD1RD_1LE0LA_1RB1LF_0RB---".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1RB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2572.

Module TM2573.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0LD1RD_1LE0LA_1RB1LF_0RB---".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1LB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2573.

Module TM2574.
Definition tm := TM_from_str "1RB0LD_1LC1RF_0RE1RD_1LE1LA_1RA1RE_0RC---".
Definition tm' := TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RA1RD_0RF---_0RD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2574.

Module TM2575.
Definition tm := TM_from_str "1RB1LA_1LC1RC_1LE1RD_0RF0RB_0LA1LE_---1RE".
Definition tm' := TM_from_str "1RB1LA_1LC1RC_1LE1RD_0RE0RB_---1RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2575.

Module TM2576.
Definition tm := TM_from_str "1LB0LB_1RC1LA_1RA1LD_1RE0RC_0RF0RD_0LC---".
Definition tm' := TM_from_str "1LB0LB_1RC1LA_1RA1LD_1RE0RC_1RF0RD_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2576.

Module TM2577.
Definition tm := TM_from_str "1LB0LD_1RC---_1RE1LD_0LF0LC_1RF0LF_1LA0RC".
Definition tm' := TM_from_str "1LB0LF_0LC---_1RD1LF_1RE0LE_1LA0RC_0LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2577.

Module TM2578.
Definition tm := TM_from_str "1RB---_1LC1RC_1RA1RD_1RE0RD_1LF0LE_1RB1LE".
Definition tm' := TM_from_str "1RB1LD_0RC1RE_1RD0RC_1LA0LD_1RF1RC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2578.

Module TM2579.
Definition tm := TM_from_str "1RB0LE_1LC1RF_0RD1RD_0RA1LD_1LA0LE_0RC---".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE---_0RF1RF_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2579.

Module TM2580.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RE1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1RD_1RB1LF_1LC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2580.

Module TM2581.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RE1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LE_1LC0RB_1RD1RD_1LA1RD_1LF0LA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2581.

Module TM2582.
Definition tm := TM_from_str "1LB1RE_1RC0LB_0LD1LD_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2582.

Module TM2583.
Definition tm := TM_from_str "1LB1RE_1RC0LB_0LD1LD_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1RD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2583.

Module TM2584.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_0LD1RC_1LA1RD_1LF0LA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2584.

Module TM2585.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_0LC1RD_1LA1RC_1LF0LA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2585.

Module TM2586.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LF0RE_0LA1LE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2586.

Module TM2587.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LF0LE_1RF1LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2587.

Module TM2588.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LF0LA_1LA1RE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2588.

Module TM2589.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LF0LA_0LE1RC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2589.

Module TM2590.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LA1RE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2590.

Module TM2591.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LA0RD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2591.

Module TM2592.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0RE_1LF0LA_0LB1LB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2592.

Module TM2593.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0RE_1LF0LA_1LE0LA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2593.

Module TM2594.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0RE_1LF0LA_0LB0LA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2594.

Module TM2595.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2595.

Module TM2596.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_0RF---_1LC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2596.

Module TM2597.
Definition tm := TM_from_str "1LB1RE_1RC0LB_0LD1LD_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA1LC_0LE0RA_1RF1RE_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2597.

Module TM2598.
Definition tm := TM_from_str "1LB1RE_1RC0LB_0LD1LD_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA1LC_0RE0RA_1LF---_1RF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2598.

Module TM2599.
Definition tm := TM_from_str "1RB0RC_1LC0RA_---1RD_1RB0LE_1LD1LF_1LE0RD".
Definition tm' := TM_from_str "1RB0RF_0LC0RA_1LE1LD_1LC0RE_1RB0LC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2599.

Module TM2600.
Definition tm := TM_from_str "1LB1LB_1RC1LF_---1LD_1RE0RE_1RF1RD_0LB0LA".
Definition tm' := TM_from_str "1LB1LB_0RC1LE_1RE1RD_1RC0RC_0LF0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2600.

Module TM2601.
Definition tm := TM_from_str "1RB0LE_1LC0RC_0LA1RD_---0RE_1RF0LA_1LA0RF".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2601.

Module TM2602.
Definition tm := TM_from_str "1LB0LA_1RC1LA_1RD1LD_1RA1RE_---0RF_1RC0RA".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1LD_1RE0RA_1RF0RD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2602.

Module TM2603.
Definition tm := TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LE_1LA1RC_0LA0LC".
Definition tm' := TM_from_str "1RB0LF_1LC---_1LE1RD_0RC1RD_0LA0LC_1LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2603.

Module TM2604.
Definition tm := TM_from_str "1LB0RD_1RC1LF_1RA1LD_0LB1RE_---0RB_0LB0LC".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_1RA1LD_0LB1RE_---0RB_0RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2604.

Module TM2605.
Definition tm := TM_from_str "1RB0LC_1LC---_1LA1RD_1LF1RE_0RD1LC_0LA0LD".
Definition tm' := TM_from_str "1RB0LF_1LC---_1LE1RD_0RC1RD_0LA0LC_1LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2605.

Module TM2606.
Definition tm := TM_from_str "1RB0LB_1LC1LD_1RD1LD_0RA0RE_1RF0LD_---1RC".
Definition tm' := TM_from_str "1RB0LB_1LC1LF_1RD1LD_0RA0RE_1RF0LD_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2606.

Module TM2607.
Definition tm := TM_from_str "1RB0LB_1LC1LF_1RD1LD_0RA0RE_1RF1RB_---1RC".
Definition tm' := TM_from_str "1RB0LB_1LC1LF_1RD1LD_0RA0RE_1RF0LD_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2607.

Module TM2608.
Definition tm := TM_from_str "1RB0LB_1LC1LD_1RD1LD_0RA0RE_1RF1RB_---1RC".
Definition tm' := TM_from_str "1RB0LB_1LC1LF_1RD1LD_0RA0RE_1RF0LD_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2608.

Module TM2609.
Definition tm := TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LB_1RD1RF_1RD0LE".
Definition tm' := TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LB_0RE1RF_1RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2609.

Module TM2610.
Definition tm := TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LB_0RE1RF_1LE1RD".
Definition tm' := TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LB_0RE1RF_1RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2610.

Module TM2611.
Definition tm := TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LB_1RD1RF_1LE1RD".
Definition tm' := TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LB_0RE1RF_1RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2611.

Module TM2612.
Definition tm := TM_from_str "1LB1RD_1RC0LE_---1RD_1RA0RF_1LD1LE_1RA1RB".
Definition tm' := TM_from_str "1LB1RE_0RC0LF_---1LD_1RA1RB_1RA0RD_1LE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2612.

Module TM2613.
Definition tm := TM_from_str "1RB1RA_1LC0RE_1LF1LD_1LA0LC_1LC1RE_---0LA".
Definition tm' := TM_from_str "1RB1RA_0LC0RC_1LD1RC_1LF1LE_1LA0LD_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2613.

Module TM2614.
Definition tm := TM_from_str "1RB0LF_1LC0RE_0LC1LD_1LA0RB_0RB0RD_1RB---".
Definition tm' := TM_from_str "1RB1LF_1LC0RE_0LC1LD_1LA0RB_0RB0RD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2614.

Module TM2615.
Definition tm := TM_from_str "1RB1RA_1LC0RE_0RF1LD_1LA0LE_---1LC_1LE1RF".
Definition tm' := TM_from_str "1RB1RA_1LC0RE_0RE1LD_1LA0LF_1LF1RE_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2615.

Module TM2616.
Definition tm := TM_from_str "1RB1LE_1LC1RC_0LE1LD_1LA0RD_0LA0LF_---0RB".
Definition tm' := TM_from_str "1RB1LE_1LC1RC_0LE1LD_1LA0RD_0LA1LF_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2616.

Module TM2617.
Definition tm := TM_from_str "1LB0LA_1RC1LB_1RE1RD_1RA0RC_1RF---_1LA1RF".
Definition tm' := TM_from_str "1LB0LA_1RC1LB_1RE1RD_1RA0RC_1LF---_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2617.

Module TM2618.
Definition tm := TM_from_str "1RB---_1LC0RB_1RD1LD_1LA1LE_1LB0LF_1RA0LE".
Definition tm' := TM_from_str "1RB---_1LC0RB_0LE1LD_1LA1LF_1RA0LF_1LB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2618.

Module TM2619.
Definition tm := TM_from_str "1LB0RA_1RC0LB_0RD1RD_1RA0LE_1LF1LA_---1LC".
Definition tm' := TM_from_str "1LB0RA_1RC0LB_0RD1RD_1RA0LE_1LF1LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2619.

Module TM2620.
Definition tm := TM_from_str "1LB1LA_1RC0LE_---1RD_1LA0RD_0LA0LF_1LB1LC".
Definition tm' := TM_from_str "1LB1LA_1RC0LE_---1RD_1LA0RD_0LA0LF_0RE1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2620.

Module TM2621.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1RA1LD_1RA1RF_1RD0RB_---0LC".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_0RC1LD_1RA1RF_1RD0RB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2621.

Module TM2622.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LA1LD_1RA1RF_1RD0RB_---0LC".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_0RC1LD_1RA1RF_1RD0RB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2622.

Module TM2623.
Definition tm := TM_from_str "1RB0RA_1LC1LA_1RE1LD_0LB0LD_0RF1RC_1LA---".
Definition tm' := TM_from_str "1RB0RA_1LC1LA_1RE1LD_0LB0LD_1RF1RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2623.

Module TM2624.
Definition tm := TM_from_str "1RB0RA_1LC1LA_1RE1LD_0LB0LD_0RF1RC_0RA---".
Definition tm' := TM_from_str "1RB0RA_1LC1LA_1RE1LD_0LB0LD_1RF1RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2624.

Module TM2625.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LB0LE_1LF0RA_0LB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RE_1RE1LD_0LB0LE_1LF0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2625.

Module TM2626.
Definition tm := TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB0RF_0RD0RC_---1LD".
Definition tm' := TM_from_str "1RB0RA_1LC1RE_1RA1LD_0LB1RF_0RD0RC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2626.

Module TM2627.
Definition tm := TM_from_str "1RB0LE_1LC1RA_0LF1LD_0RB0LC_---0RC_1RD1LA".
Definition tm' := TM_from_str "1RB0LE_1LC1RA_0LF1LD_0RB0LC_---1RD_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2627.

Module TM2628.
Definition tm := TM_from_str "1RB1LE_1LC0LF_1RE1LD_1LB0LC_1LA0RE_---1RA".
Definition tm' := TM_from_str "1RB1LE_1LC0LF_1RE1LD_1LB0LC_1LA0RF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2628.

Module TM2629.
Definition tm := TM_from_str "1LB1LB_1RC1LE_0LE1RD_1RB0RC_0LF1LA_---1LE".
Definition tm' := TM_from_str "1LB0RE_1RC1LE_0LE1RD_1RB0RC_0LF1LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2629.

Module TM2630.
Definition tm := TM_from_str "1LB1RF_1RC0LE_1RA1RD_1RB0RD_0LD1RA_---1RE".
Definition tm' := TM_from_str "1LB1RE_1RC0LF_1LE1RD_1RB0RD_---1RF_0LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2630.

Module TM2631.
Definition tm := TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA0LC".
Definition tm' := TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2631.

Module TM2632.
Definition tm := TM_from_str "1LB0LE_1RC0RB_1RE1RD_1LB0RF_0LD1LA_1LC---".
Definition tm' := TM_from_str "1LB0LE_1RC0RB_1RE1RD_1LB1RF_0LD1LA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2632.

Module TM2633.
Definition tm := TM_from_str "1LB0RE_1RC1LB_0LB1RD_0RC0RA_1RF0LC_0RC---".
Definition tm' := TM_from_str "1LB0RE_1RC1LB_0LB1RD_0RC0RA_1RF0LC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2633.

Module TM2634.
Definition tm := TM_from_str "1LB0LC_1RC1LE_1LA1RD_0RC0RA_0LF1LC_---1RA".
Definition tm' := TM_from_str "1LB0LC_1RC1LE_1LA1RD_0RC0RA_1LF1LC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2634.

Module TM2635.
Definition tm := TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RA_---1RA".
Definition tm' := TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2635.

Module TM2636.
Definition tm := TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_0RF1RA_---1LA".
Definition tm' := TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RA_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2636.

Module TM2637.
Definition tm := TM_from_str "1LB0LC_1RC1LE_1LA1RD_0RC0RA_0LF0RA_---1RA".
Definition tm' := TM_from_str "1LB0LC_1RC1LE_1LA1RD_0RC0RA_1LF0RA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2637.

Module TM2638.
Definition tm := TM_from_str "1RB---_1LC0RE_1RA1LD_0LC1LF_0RD1RB_0RE1LB".
Definition tm' := TM_from_str "1RB---_1LC0RE_1RA1LD_0LC1LF_0RD1RB_1RF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2638.

Module TM2639.
Definition tm := TM_from_str "1LB0LE_1RC1RE_1RA1RD_0RC---_1RF1LA_0RB0LB".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA1RD_0RC---_1RF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2639.

Module TM2640.
Definition tm := TM_from_str "1LB0RE_1RC1LB_0LA1RD_0RC0RA_1RF0LC_0LC---".
Definition tm' := TM_from_str "1LB0RE_1RC1LB_0LB1RD_0RC0RA_1RF0LC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2640.

Module TM2641.
Definition tm := TM_from_str "1LB0RE_1RC1LB_0LA1RD_0RC0RA_1RF0LC_0RC---".
Definition tm' := TM_from_str "1LB0RE_1RC1LB_0LB1RD_0RC0RA_1RF0LC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2641.

Module TM2642.
Definition tm := TM_from_str "1LB1LE_1RC0RF_0LA1RD_1RC0RC_---0LB_1LC1LA".
Definition tm' := TM_from_str "1LB1LE_1RC1LB_0LA1RD_1RC0RC_---1LF_1RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2642.

Module TM2643.
Definition tm := TM_from_str "1LB0RC_1RC1LE_1RA1RD_1LD1RE_0RF0LB_---1LA".
Definition tm' := TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LB1RE_0RF0LB_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2643.

Module TM2644.
Definition tm := TM_from_str "1RB0RB_1LC0RA_0LF1LD_1RD0LE_1LC1LC_1RA---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_0LF1LD_0RD0LE_1LC1LC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2644.

Module TM2645.
Definition tm := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1LF0RD_1RB1RA".
Definition tm' := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1LF1LF_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2645.

Module TM2646.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF0LF_0RB1LF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF1RC_0RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2646.

Module TM2647.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF0LF_0RB1LF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF0LF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2647.

Module TM2648.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF0LF_0RB1LF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF1RC_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2648.

Module TM2649.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF0LF_0RB1LF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LB1RD_0RE---_0RF0LF_0RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2649.

Module TM2650.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1LF1RD_0RE---_0RF0LF_0RB1LF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1LB1RD_0RE---_0RF1RC_0RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2650.

Module TM2651.
Definition tm := TM_from_str "1LB1RE_1RC1LE_1LF1RD_0RE---_0RF1RF_0RB0LA".
Definition tm' := TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RE_0RB0LF_1LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2651.

Module TM2652.
Definition tm := TM_from_str "1LB0LA_1RC1LD_---1RD_0RE0RA_1LE1RF_1RC1LF".
Definition tm' := TM_from_str "1LB0LA_0RC1LE_1RD1LC_---1RE_0RF0RA_1LF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2652.

Module TM2653.
Definition tm := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1RD1LF_1RB1RA".
Definition tm' := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1LF1LF_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2653.

Module TM2654.
Definition tm := TM_from_str "1LB0RC_1RC0LA_1LA1RD_0RE1RA_1LC1RF_---0RC".
Definition tm' := TM_from_str "1LB0RC_1RC0LA_1LA1RD_0RE1RA_1LC1RF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2654.

Module TM2655.
Definition tm := TM_from_str "1LB0RC_1RC0LA_1LA1RD_0RE1RA_1LC0RF_---1LB".
Definition tm' := TM_from_str "1LB0RF_1RC0LA_---1RD_0RE1RA_1LF1RC_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2655.

Module TM2656.
Definition tm := TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE0RA_1RC---_0LB1LA".
Definition tm' := TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE0RA_0RF---_0LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2656.

Module TM2657.
Definition tm := TM_from_str "1RB0RA_1LC1RC_1RA1LD_0LE0LC_1LB0LF_---1RA".
Definition tm' := TM_from_str "1RB0RA_1LC1RC_1RA1LD_0LE0LC_1LB1LF_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2657.

Module TM2658.
Definition tm := TM_from_str "1LB1LA_1RC0RD_---1RD_0RE0LE_1LA1RF_1RD0RB".
Definition tm' := TM_from_str "1LB1LA_0RC0RE_---1LD_1RE0RB_0RF0LF_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2658.

Module TM2659.
Definition tm := TM_from_str "1RB0LA_1LC1RE_1RD1LD_0RE1RA_0RB0RF_---0LC".
Definition tm' := TM_from_str "1RB0LA_1LC1RE_1RD1LD_0RE1RA_0RB1RF_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2659.

Module TM2660.
Definition tm := TM_from_str "1LB1RF_1RC0LB_1RD1RD_0LE---_1RA1LE_1RE0RA".
Definition tm' := TM_from_str "1LB1RF_1RC0LB_0LF1RD_0LE---_1RA1LE_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2660.

Module TM2661.
Definition tm := TM_from_str "1RB1LF_1LC0RB_0RC1LD_0RE---_1LA1RE_1LE0LA".
Definition tm' := TM_from_str "1RB1LF_1LC0RB_0RE1LD_0RE---_1LA1RE_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2661.

Module TM2662.
Definition tm := TM_from_str "1LB1RD_1RC0LA_---1RD_0LE1RF_1RA1LE_0RD0RB".
Definition tm' := TM_from_str "1LB1RE_0RC0LA_---1LD_1RA1LD_0LD1RF_0RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2662.

Module TM2663.
Definition tm := TM_from_str "1RB0LF_1LC0RA_1RA1LD_1LE---_1RF1LB_1LA0RF".
Definition tm' := TM_from_str "1RB1LC_1LA0RF_1LD---_1RE1LB_1LF0RE_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2663.

Module TM2664.
Definition tm := TM_from_str "1RB1RF_1LC0LA_---1LD_1LE0LB_1RF0LB_0RA1RA".
Definition tm' := TM_from_str "1RB1RF_1LC0LA_---1LD_1LE0LB_1RF1RC_0RA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2664.

Module TM2665.
Definition tm := TM_from_str "1LB1LF_1RC0RA_---1RD_1RE0RB_1RF0RB_0LA1LA".
Definition tm' := TM_from_str "1LB1LF_1RC0RA_---1RD_1RE0RB_1RF1LC_0LA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2665.

Module TM2666.
Definition tm := TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LE0LC_0RF1RC_---1RA".
Definition tm' := TM_from_str "1RB0RE_1LC0LF_1RA1LD_1LE0LC_0RF1RC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2666.

Module TM2667.
Definition tm := TM_from_str "1RB0RE_1LC0RA_0RC1LD_1LE---_0RF0LB_0LD1LA".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LE---_0RF0LB_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2667.

Module TM2668.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_0LC0RF".
Definition tm' := TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LE0LC_1LB---_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2668.

Module TM2669.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_1LA0RF".
Definition tm' := TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LE0LC_1LB---_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2669.

Module TM2670.
Definition tm := TM_from_str "1RB0RF_1LC1LF_1LA1LD_1LE---_0LB1LE_1RE1RA".
Definition tm' := TM_from_str "1RB0RE_1LC1LE_1LA1LD_0RB---_1RF1RA_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2670.

Module TM2671.
Definition tm := TM_from_str "1RB1LA_1LC0RA_0RA1LD_1LE1LF_0LB0LD_---0RE".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2671.

Module TM2672.
Definition tm := TM_from_str "1RB1LA_1LC0RA_0RA1LD_1LE0LF_0LB0LD_---1LE".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2672.

Module TM2673.
Definition tm := TM_from_str "1RB0LC_1LC1RC_1RE1LD_1LE0LA_0RA1LF_---1RA".
Definition tm' := TM_from_str "1RB0LF_1LC1RF_---1LD_1LE0LA_0RA0LC_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2673.

Module TM2674.
Definition tm := TM_from_str "1LB0RB_1RC1LF_0LF1RD_1RE0RA_0LA---_0LB1LA".
Definition tm' := TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE0RA_0RF---_0LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2674.

Module TM2675.
Definition tm := TM_from_str "1LB0RC_1RC0LE_---1RD_1LE0RD_1RC1LF_1LA1RB".
Definition tm' := TM_from_str "1LB1RC_1RA0LD_1LB0RC_---1LE_1LF1RB_1LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2675.

Module TM2676.
Definition tm := TM_from_str "1RB0RF_1LC1LF_1LA1LD_1RE---_0LB1LE_1RE1RA".
Definition tm' := TM_from_str "1RB0RE_1LC1LE_1LA1LD_0RB---_1RF1RA_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2676.

Module TM2677.
Definition tm := TM_from_str "1LB0RA_1RC0LC_---1RD_1LE1RF_1LA0LE_1RE0LD".
Definition tm' := TM_from_str "1LB0RA_1RC0LC_---1RD_1LE1RF_1LA0LE_1RE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2677.

Module TM2678.
Definition tm := TM_from_str "1LB1LF_1RC0RB_0LC1RD_1LE0RB_1LA0LE_---0LD".
Definition tm' := TM_from_str "1LB1LF_1RC0RB_1LE1RD_1LE0RB_1LA0LE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2678.

Module TM2679.
Definition tm := TM_from_str "1LB0RF_1RC1LA_0RF1RD_1LE1RC_---0LD_1RD1RA".
Definition tm' := TM_from_str "1LB0RF_1RC1LA_1LF1RD_1LE1RC_---0LD_1RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2679.

Module TM2680.
Definition tm := TM_from_str "1LB0LC_1RC0LF_1LD1RD_1LE0RD_1LA0LC_---1LB".
Definition tm' := TM_from_str "1LB1RE_1RC0LF_1LD1RD_1LE0RD_1LA0LC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2680.

Module TM2681.
Definition tm := TM_from_str "1LB0LE_1RC0LD_0RA1RD_1LE1RC_0RF1LA_1RC---".
Definition tm' := TM_from_str "1LB0LF_1RC0LD_0RA1RD_1LE1RC_---1LA_0RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2681.

Module TM2682.
Definition tm := TM_from_str "1LB0LE_1RC0LC_0LF1RD_1LE1RC_1RD1LA_---0RE".
Definition tm' := TM_from_str "1LB0LE_1RC0LC_1LF1RD_1LE1RC_1RD1LA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2682.

Module TM2683.
Definition tm := TM_from_str "1RB1RB_1LC1RF_---1LD_1RE0LB_0LC1RA_0RE0RD".
Definition tm' := TM_from_str "1RB0LE_1LC1RF_---1LD_1RE0LB_0LC1RA_0RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2683.

Module TM2684.
Definition tm := TM_from_str "1LB1LB_1RC1LF_---1RD_1LE0RB_0RB1LA_0LE0LD".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_---1RD_1LE0RB_0RB1LA_0LE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2684.

Module TM2685.
Definition tm := TM_from_str "1RB0RB_1LC1RF_1LE1LD_1RE0LC_---1RA_1RA1RB".
Definition tm' := TM_from_str "1RB0RB_1LC1RF_1LE1LD_1RE0LC_---1RA_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2685.

Module TM2686.
Definition tm := TM_from_str "1LB1LA_1RC0LA_1RF1RD_1LE0LF_---1RA_1LD0RC".
Definition tm' := TM_from_str "1LB1LA_1RC0LA_1RF1RD_1LE0LF_---1LA_1LD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2686.

Module TM2687.
Definition tm := TM_from_str "1LB1LF_1RC0RE_1LA0LD_0LC1RA_1RC1RE_---1LD".
Definition tm' := TM_from_str "1LB1LE_0RC0RC_1RD1RC_1LA0LF_---1LF_0LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2687.

Module TM2688.
Definition tm := TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1RA".
Definition tm' := TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1LC_0RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2688.

Module TM2689.
Definition tm := TM_from_str "1RB0LE_1LC1RD_1LA0RD_0RC0RB_1LB0LF_1RE---".
Definition tm' := TM_from_str "1RB0LE_1LC1RD_1LA0RD_0RC0RB_1LB1LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2689.

Module TM2690.
Definition tm := TM_from_str "1LB0LE_1RC0RB_1LE0LD_---1RB_1RB1LF_1LC1LA".
Definition tm' := TM_from_str "1LB0LE_1RC0RB_1LE1LD_---0RA_1RB1LF_1LC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2690.

Module TM2691.
Definition tm := TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC1LF_---0RB".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LF0RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2691.

Module TM2692.
Definition tm := TM_from_str "1LB1LF_1RC0RE_0RE0LD_1LA1RC_1LE0RC_0LA---".
Definition tm' := TM_from_str "1LB1LF_1RB0RC_1LC0RD_0RC0LE_1LA---_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2692.

Module TM2693.
Definition tm := TM_from_str "1RB1RB_1LC0RA_1LE0RD_0LC1RC_1RB1LF_0LB---".
Definition tm' := TM_from_str "1RB1RB_1LC0RA_1LE0RD_0LD1RC_1RB1LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2693.

Module TM2694.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LF0RD_0RD0LE_1LB---_1LA1LD".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA1LE_0RE0LF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2694.

Module TM2695.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LF0RD_1RB0LE_1LB---_1LA0LD".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2695.

Module TM2696.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LF0RD_1RB0LE_1LB---_1LA0LD".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2696.

Module TM2697.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LF0RD_1RB0LE_1LB---_1LA0LD".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LF0RD_1LB1LE_0RF---_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2697.

Module TM2698.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0RE0RD_1LA0LE_1LB1LF_0LD---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2698.

Module TM2699.
Definition tm := TM_from_str "1RB---_1LC0RF_0LD0RD_1LF0LE_1LB1LA_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2699.

Module TM2700.
Definition tm := TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0RC_0RB---".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1LA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2700.

Module TM2701.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0RD---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LF0RD_1RB0LE_1LB---_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2701.

Module TM2702.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0LD---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0RE0RD_1LA0LE_1LB1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2702.

Module TM2703.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_1LC---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2703.

Module TM2704.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0RB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2704.

Module TM2705.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1LA---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2705.

Module TM2706.
Definition tm := TM_from_str "1LB---_1RC1RE_1RA0LD_1LB0LE_1RF1LD_0RB0LB".
Definition tm' := TM_from_str "1LB---_1RC1RE_1RA0LD_1LB0LE_1RF1LD_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2706.

Module TM2707.
Definition tm := TM_from_str "1LB1LA_1RC0RF_---0LD_1LA1RE_1RF0RB_0RD0LD".
Definition tm' := TM_from_str "1LB1LA_0RC0RE_---1LD_1RE0RB_0RF0LF_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2707.

Module TM2708.
Definition tm := TM_from_str "1RB0LF_1LC---_0LA0RD_1RB1RE_0RF1RC_1LC1LF".
Definition tm' := TM_from_str "1RB0LB_1LC1LB_0LA0RD_0RE0LD_1RF---_0RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2708.

Module TM2709.
Definition tm := TM_from_str "1RB0LF_1LC---_0LA0RD_1RB1RE_0RF1RC_1LC1LB".
Definition tm' := TM_from_str "1RB0LF_1LC---_0LA0RD_1RF1RE_0RF1RC_1LC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2709.

Module TM2710.
Definition tm := TM_from_str "1RB0LB_1LC1LB_0LA0RD_0RF1RE_0RB1RC_0LA---".
Definition tm' := TM_from_str "1RB0LB_1LC1LB_0LA0RD_0RE0LD_1RF---_0RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2710.

Module TM2711.
Definition tm := TM_from_str "1RB0RE_1LC1LE_1LA0LD_0RA---_1RF1RA_0LB1LF".
Definition tm' := TM_from_str "1RB0RE_1LC1LE_1LA1LD_0RE---_1RF1RA_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2711.

Module TM2712.
Definition tm := TM_from_str "1LB0LE_1RC1RE_0RA0RD_0LA---_1LF1LA_0RB1RF".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_0RA1RD_0LE---_1LF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2712.

Module TM2713.
Definition tm := TM_from_str "1LB1RE_1RC1LA_0LB0RD_0LA0LB_---0RF_0RC0RE".
Definition tm' := TM_from_str "1LB1RF_1RC1LA_0LB0RD_0LA0LE_0RC0RF_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2713.

Module TM2714.
Definition tm := TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA---_0LF1LA_0LC0RA".
Definition tm' := TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA---_0LF1LA_0LC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2714.

Module TM2715.
Definition tm := TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA---_0LF1LA_0LC0RA".
Definition tm' := TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA---_0LF1LA_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2715.

Module TM2716.
Definition tm := TM_from_str "1RB0LC_1LC1RE_1RF0LD_1LA0LD_0RA0RC_0RA---".
Definition tm' := TM_from_str "1RB0LC_1LC1RE_1RF0LD_1LA0LD_0RA0RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2716.

Module TM2717.
Definition tm := TM_from_str "1RB0RC_1LC1RE_0LF0LD_1LA1LB_0LA0RE_0RD---".
Definition tm' := TM_from_str "1RB0RC_1LC1RE_1LF0LD_1LA1LB_0LA0RE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2717.

Module TM2718.
Definition tm := TM_from_str "1RB0RC_1LC1LE_1RA0LD_1LA1LE_1LF1RA_---1LC".
Definition tm' := TM_from_str "1RB0RC_1LC1LE_1RA0LD_1LA1LE_1LF0RF_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2718.

Module TM2719.
Definition tm := TM_from_str "1LB0RD_1RC0LE_---0RD_1RA1RB_1LF0LF_1RA1LD".
Definition tm' := TM_from_str "1LB0RE_0RC0LF_---1LD_1RA1LE_1RA1RB_1LD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2719.

Module TM2720.
Definition tm := TM_from_str "1RB0LD_1LC0RE_---0LD_1LA1LF_1RF1RB_1LD0LB".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_---1RD_1LA1LF_1RF1RB_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2720.

Module TM2721.
Definition tm := TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA1LB_0RF1RB_---1LC".
Definition tm' := TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA1LB_1RF1RB_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2721.

Module TM2722.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA---_0LE1LF_1RF0LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA---_0LE1LF_1RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2722.

Module TM2723.
Definition tm := TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA---_0RE1RF_1LE0RA".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_0RE1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2723.

Module TM2724.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_0RE1RF_0RA0LE".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_0RE1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2724.

Module TM2725.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_0RE1RF_0RA0RA".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_0RE1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2725.

Module TM2726.
Definition tm := TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA---_0RE1RF_0RA0LE".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_0RE1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2726.

Module TM2727.
Definition tm := TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA---_0RE1RF_0RA0RA".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_0RE1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2727.

Module TM2728.
Definition tm := TM_from_str "1RB0RB_1LC0RE_0LA0LD_1LA0LE_0RB0LF_1LA---".
Definition tm' := TM_from_str "1RB0RB_1LC0RE_0LA0LD_1LA0LE_0RB1LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2728.

Module TM2729.
Definition tm := TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA1LB_1RA0RF_0LA---".
Definition tm' := TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA1LB_1RA1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2729.

Module TM2730.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA---_1LA1LF_1RF0LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA---_1LA1LF_1RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2730.

Module TM2731.
Definition tm := TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA---_1RA1RF_1LE0RA".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_1RA1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2731.

Module TM2732.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_1RA1RF_0RA0LE".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_1RA1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2732.

Module TM2733.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_1RA1RF_0RA0RA".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_1RA1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2733.

Module TM2734.
Definition tm := TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA---_1RA1RF_0RA0LE".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_1RA1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2734.

Module TM2735.
Definition tm := TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA---_1RA1RF_0RA0RA".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA---_1RA1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2735.

Module TM2736.
Definition tm := TM_from_str "1LB0RB_1RC0LE_0RC0RD_1RA1RC_1LA0LF_1RA---".
Definition tm' := TM_from_str "1LB0RB_1RC0LE_0RC0RD_1RA1RC_1LA1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2736.

Module TM2737.
Definition tm := TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LA1LE_1LF0RF_---1LC".
Definition tm' := TM_from_str "1RB0RC_1LC1LE_1RA0LD_1LA1LE_1LF0RF_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2737.

Module TM2738.
Definition tm := TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LA1LE_1LF1RB_---1LC".
Definition tm' := TM_from_str "1RB0RC_1LC1LE_1RA0LD_1LA1LE_1LF0RF_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2738.

Module TM2739.
Definition tm := TM_from_str "1LB0RF_1RC0LB_0RE0RD_1RA0RA_0LA1RD_1LC---".
Definition tm' := TM_from_str "1LB0RF_1RC0LB_0RE0RD_1RA0RA_0LA1RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2739.

Module TM2740.
Definition tm := TM_from_str "1LB0LE_1RC1LA_0RA0RD_1RA1LB_0LF0RC_0LA---".
Definition tm' := TM_from_str "1LB0LE_1RC1LA_0RA0RD_1RA0LC_0LF0RC_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2740.

Module TM2741.
Definition tm := TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF---_1LE1LD".
Definition tm' := TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF---_0RD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2741.

Module TM2742.
Definition tm := TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF---_1LD0LE".
Definition tm' := TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF---_0RD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2742.

Module TM2743.
Definition tm := TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF---_1LD1LD".
Definition tm' := TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF---_0RD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2743.

Module TM2744.
Definition tm := TM_from_str "1RB0RA_1LC0LE_0LE0LD_1RA---_1RD1LF_1LF1LB".
Definition tm' := TM_from_str "1RB0RA_1LC0LE_1RF0LD_1RA---_1RD1LF_1LF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2744.

Module TM2745.
Definition tm := TM_from_str "1RB0RA_1LC0RD_0LF0LD_1RA1LE_0RE0LB_0RD---".
Definition tm' := TM_from_str "1RB0RA_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2745.

Module TM2746.
Definition tm := TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_0LF0LB_---1RD".
Definition tm' := TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2746.

Module TM2747.
Definition tm := TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_---1LE".
Definition tm' := TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2747.

Module TM2748.
Definition tm := TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_---0LA".
Definition tm' := TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2748.

Module TM2749.
Definition tm := TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_0LF0LB_---1RD".
Definition tm' := TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2749.

Module TM2750.
Definition tm := TM_from_str "1RB0LF_1LC1RA_1LA0LD_1RA1LE_1RE1LC_---0RA".
Definition tm' := TM_from_str "1RB0LF_1LC1RA_1LA0RD_1RA1LE_0LD1LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2750.

Module TM2751.
Definition tm := TM_from_str "1RB0LE_1LC0RF_1RE0LD_0LB0RC_0RA1RC_1LD---".
Definition tm' := TM_from_str "1LB1RC_0RA1RD_1LD0RF_1RB0LE_0LC0RD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2751.

Module TM2752.
Definition tm := TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LB0RC_0RA1RC_1LD---".
Definition tm' := TM_from_str "1LB1RC_0RA1RD_1LD0RF_1RB0LE_0LC0RD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2752.

Module TM2753.
Definition tm := TM_from_str "1LB0RB_1RC0LF_1RE0RD_0RB0RF_0RF---_1LA1RD".
Definition tm' := TM_from_str "1LB0RB_1RC0LF_1RE0RD_0RB0RF_1LF---_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2753.

Module TM2754.
Definition tm := TM_from_str "1RB1LC_1LC0LB_0LE0LD_0LB---_1LF0RF_1RE0RA".
Definition tm' := TM_from_str "1RB1LC_1LC0LB_0LE1LD_1RB---_1LF0RF_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2754.

Module TM2755.
Definition tm := TM_from_str "1RB1LF_1LC1LE_0LE0LD_0LB1RD_1RA0RE_---0LA".
Definition tm' := TM_from_str "1RB1LF_1LC1LE_0LE0LD_0LB1LE_1RA0RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2755.

Module TM2756.
Definition tm := TM_from_str "1RB---_1LC1LF_1RD0LD_0LB0RE_1RC1LF_0RD0LA".
Definition tm' := TM_from_str "1RB---_1LC1LF_1RD0LD_0LB0RE_1RC0RE_0RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2756.

Module TM2757.
Definition tm := TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RB1RF_1LA1LC_---1RA".
Definition tm' := TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RB1RF_0RE1LC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2757.

Module TM2758.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1LE0LD_0RB---_0RF0LB_0LC1LA".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LE---_0RF0LB_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2758.

Module TM2759.
Definition tm := TM_from_str "1RB1LF_1LC0RB_0RE0LD_0RB---_1LA1RE_1LE0LA".
Definition tm' := TM_from_str "1RB1LF_1LC0RB_0RE1LD_0RE---_1LA1RE_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2759.

Module TM2760.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LA0LD_0RB0LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1RA0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2760.

Module TM2761.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1LE0LD_1LB0LF_1RA0LA_1RC---".
Definition tm' := TM_from_str "1RB0RA_1LC0RE_1LE0LD_1LB1LF_1RA0LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2761.

Module TM2762.
Definition tm := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB0RE_1RB1LF_1RD0LA".
Definition tm' := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB1RE_0LC1LF_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2762.

Module TM2763.
Definition tm := TM_from_str "1LB0LF_1RC1LC_0LE0RD_1RB0RB_0LA0RE_0RE---".
Definition tm' := TM_from_str "1LB---_1RC1LC_0LE0RD_1RB0RB_0LF0RE_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2763.

Module TM2764.
Definition tm := TM_from_str "1LB0LF_1RC1LC_0LE0RD_1RB0RB_0LA0RE_1RC---".
Definition tm' := TM_from_str "1LB---_1RC1LC_0LE0RD_1RB0RB_0LF0RE_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2764.

Module TM2765.
Definition tm := TM_from_str "1LB---_1RC1LC_0LE0RD_1RB0RB_0LF1LB_1RC0LA".
Definition tm' := TM_from_str "1LB---_1RC1LC_0LE0RD_1RB0RB_0LF0RE_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2765.

Module TM2766.
Definition tm := TM_from_str "1LB---_1RC1LC_0LE0RD_1RB0RB_0LF1LB_1LB0LA".
Definition tm' := TM_from_str "1LB---_1RC1LC_0LE0RD_1RB0RB_0LF0RE_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2766.

Module TM2767.
Definition tm := TM_from_str "1LB0LF_1RC1LC_0LE0RD_1RB0RB_0LA1LB_0RE---".
Definition tm' := TM_from_str "1LB---_1RC1LC_0LE0RD_1RB0RB_0LF0RE_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2767.

Module TM2768.
Definition tm := TM_from_str "1LB0LF_1RC1LC_0LE0RD_1RB0RB_0LA1LB_1RC---".
Definition tm' := TM_from_str "1LB---_1RC1LC_0LE0RD_1RB0RB_0LF0RE_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2768.

Module TM2769.
Definition tm := TM_from_str "1LB0LA_1RC0RE_0LD0RD_1RB1LA_---1RF_1RF1RB".
Definition tm' := TM_from_str "1LB0LA_1RC0RE_0LD0RD_1RB1LA_---1RF_1RF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2769.

Module TM2770.
Definition tm := TM_from_str "1LB---_1RC0RF_1LC0RD_1RB0LE_1LF0RA_1RD0LA".
Definition tm' := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB1RE_0LC1LF_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2770.

Module TM2771.
Definition tm := TM_from_str "1LB1LE_1RC0LF_1LA0RD_1RB1RD_---0LD_0LA1LB".
Definition tm' := TM_from_str "1LB1LE_1RC0LF_1LA0RD_1RB1RD_---0LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2771.

Module TM2772.
Definition tm := TM_from_str "1LB0LE_1RC1LB_1LA0RD_1RB1RD_---0LF_1RA0LB".
Definition tm' := TM_from_str "1LB0LE_1RC1LB_1LA0RD_1RB1RD_---0LF_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2772.

Module TM2773.
Definition tm := TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LB1LC_0RA0RF_0LA---".
Definition tm' := TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LB1LC_0RA1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2773.

Module TM2774.
Definition tm := TM_from_str "1RB0RE_1LC1LE_1LA0LD_1LB---_1LF1RA_0LB0RB".
Definition tm' := TM_from_str "1RB0RE_1LC1LE_1LA0LD_1LB---_1LF1RA_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2774.

Module TM2775.
Definition tm := TM_from_str "1LB1RA_1RC0LE_1RA0RD_1RB1RC_1LF1LB_---1LA".
Definition tm' := TM_from_str "1LB1RA_1RC0LE_1LA0RD_1RB1RC_1LF1LB_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2775.

Module TM2776.
Definition tm := TM_from_str "1LB0LD_1RC0RC_1LE0RD_0RC1LF_0LB0LA_0RE---".
Definition tm' := TM_from_str "1LB---_1RC0RC_1LE0RD_0RC0LA_0LB0LF_1LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2776.

Module TM2777.
Definition tm := TM_from_str "1RB0LC_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD".
Definition tm' := TM_from_str "1RB0LC_1LC1RF_1RA0LD_0LC1RE_1LA---_0RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2777.

Module TM2778.
Definition tm := TM_from_str "1LB1LA_1RC0LE_1LA0RD_0RC1RC_0LA0LF_0LC---".
Definition tm' := TM_from_str "1LB0LD_1RC0LE_1LA0RD_0RC1RC_0LA0LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2778.

Module TM2779.
Definition tm := TM_from_str "1LB0LB_1RC1LE_0RE0RD_0LC0RC_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RB_1RC1LE_0RE0RD_0LC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2779.

Module TM2780.
Definition tm := TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RC0RC_0LA0RA_0LD---".
Definition tm' := TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RC0RC_0LA1LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2780.

Module TM2781.
Definition tm := TM_from_str "1RB0LA_1LC0RF_1LE0LD_1LC---_1RB1LA_0LE0RB".
Definition tm' := TM_from_str "1RB0LA_1LC0RF_1LE0LD_1LC---_0RE1LA_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2781.

Module TM2782.
Definition tm := TM_from_str "1LB0LA_1RC1LA_1RE0RD_1RC0RA_1RA1RF_---0LD".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1LD_1RE0RA_1RF0RD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2782.

Module TM2783.
Definition tm := TM_from_str "1LB0LA_1RC1LA_1RE0RD_1RC0RA_1RA1RF_---0RD".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1LD_1RE0RA_1RF0RD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2783.

Module TM2784.
Definition tm := TM_from_str "1LB0LA_1RC1LA_1RE0RD_1RC0RA_1RA0RF_---1LD".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1LD_1RE0RA_1RF0RD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2784.

Module TM2785.
Definition tm := TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LA_1LA0LF_---0LA".
Definition tm' := TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LA_1LA1LF_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2785.

Module TM2786.
Definition tm := TM_from_str "1LB0LF_1RC1LB_0LE0RD_1RC0RD_0LA1LE_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC1LB_0LC1LD_0LA1RE_1RC0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2786.

Module TM2787.
Definition tm := TM_from_str "1RB0RB_1LC1RE_0LE0LD_1LC0LC_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LB_1LC1RE_0LE0LD_1LC0LC_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2787.

Module TM2788.
Definition tm := TM_from_str "1LB---_1RC1LF_0RE0RD_1RC1RA_1RA0RF_0LB0LA".
Definition tm' := TM_from_str "1LB---_1RC1LF_0RE0RD_1RC0LC_1RA0RF_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2788.

Module TM2789.
Definition tm := TM_from_str "1LB1LF_1RC1LA_0RE0RD_1RC0LD_1RA1RE_---1LD".
Definition tm' := TM_from_str "1LB1LC_0RC1LA_---1LD_1RE0LD_0RF0RD_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2789.

Module TM2790.
Definition tm := TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1RD_0RA0RF_1RA---".
Definition tm' := TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2790.

Module TM2791.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0LB0RD_1RC0RD_0LA0LF_1LE---".
Definition tm' := TM_from_str "1LB0RF_0RC1LE_1RD1LC_0LB0RD_0LA0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2791.

Module TM2792.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0RB0LD_1LC0LD_0RA1RF_0RE---".
Definition tm' := TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2792.

Module TM2793.
Definition tm := TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC1RE_0RC0RF_0RA---".
Definition tm' := TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC1RE_0RC1RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2793.

Module TM2794.
Definition tm := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1RC---_1RF1LA_0RB0LB".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1RC---_1RF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2794.

Module TM2795.
Definition tm := TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RC0RD_1LF---_0LA0LE".
Definition tm' := TM_from_str "1LB1RC_1RC1LE_1LD0RC_0RA0RB_0LA0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2795.

Module TM2796.
Definition tm := TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RC0RD_1LF---_0LA0LE".
Definition tm' := TM_from_str "1LB1RC_1RC1LE_1LD0RC_0RA0LA_1RD0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2796.

Module TM2797.
Definition tm := TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RC0RD_1LF---_0LA0LE".
Definition tm' := TM_from_str "1LB1RC_1RC1LE_1LD0RC_0RA0LA_0LA0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2797.

Module TM2798.
Definition tm := TM_from_str "1RB1RA_1LC1RF_1RE0LD_1RC1LC_---1RA_1LD0RE".
Definition tm' := TM_from_str "1LB0RE_0RC1LD_1LD1RA_1RE0LB_---1RF_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2798.

Module TM2799.
Definition tm := TM_from_str "1LB1LE_1RC0LF_1LA0RD_1LC1RC_0LC0RC_1RC---".
Definition tm' := TM_from_str "1LB1LE_1RC1LF_1LA0RD_1LC1RC_0LC0RC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2799.

Module TM2800.
Definition tm := TM_from_str "1RB0RE_1LC1LE_1LA0LD_1RC---_1RF1RA_0LB1LF".
Definition tm' := TM_from_str "1RB0RE_1LC1LE_1LA1LD_0RE---_1RF1RA_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2800.
