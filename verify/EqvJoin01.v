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

Module TM1.
Definition tm := TM_from_str "1RB0LA_0LB0RC_1LD0RD_1LA1RE_---1RF_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_0LB0RC_1LD0RD_1LE1RF_1RB0LE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM1.

Module TM2.
Definition tm := TM_from_str "1RB1RC_1LB1RA_0RB0LD_1RB1LE_0LF1LC_---0LC".
Definition tm' := TM_from_str "1RB1LE_1LB1RC_1RB1RD_0RB0LA_0LF1LD_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CBDAEF") 1%N 1%N. Qed.
End TM2.

Module TM3.
Definition tm := TM_from_str "1RB0LB_0LC0RE_1LA1RD_0LE---_1RF1RC_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_0LC0RE_1LF1RD_0LE---_1RA1RC_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM3.

Module TM4.
Definition tm := TM_from_str "1RB0RA_0LC0RF_1LE1RD_1LE---_1RB0LB_1RA1RC".
Definition tm' := TM_from_str "1RB0LB_0LC0RE_1LA1RD_1LA---_1RF1RC_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM4.

Module TM5.
Definition tm := TM_from_str "1RB0LF_0LC0RC_1RB1RD_1RE---_1LF0RA_1LA0LA".
Definition tm' := TM_from_str "1RB1RC_0LA0RA_1RD---_1LE0RF_1LF0LF_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM5.

Module TM6.
Definition tm := TM_from_str "1RB1RC_0LC0RC_1RA1LD_0RB0LE_1RB0LF_---0LC".
Definition tm' := TM_from_str "1RB0LF_0LC0RC_1RE1LD_0RB0LA_1RB1RC_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM6.

Module TM7.
Definition tm := TM_from_str "1RB0LF_0LC0RE_0LA1LD_1RB1LB_1RD0RD_1RB---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LF1LD_1RB1LB_1RD0RD_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM7.

Module TM8.
Definition tm := TM_from_str "1RB0RB_0LC0RE_1LE1LD_1LC---_1LA0RF_1RB1LB".
Definition tm' := TM_from_str "1RB1LB_0LC0RE_1LE1LD_1LC---_1LF0RA_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM8.

Module TM9.
Definition tm := TM_from_str "1RB1LB_0LC0RF_1LE1LD_0LE---_1LA0LC_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_0LC0RA_1LE1LD_0LE---_1LF0LC_1RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM9.

Module TM10.
Definition tm := TM_from_str "1RB0LA_0LC1RC_1RB1LD_0LE1LF_1LA0RE_---1LE".
Definition tm' := TM_from_str "1RB1LC_0LA1RA_0LD1LF_1LE0RD_1RB0LE_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM10.

Module TM11.
Definition tm := TM_from_str "1RB0RC_0LC0RA_1RB1LD_0LE1RC_1LA1LF_1LC---".
Definition tm' := TM_from_str "1RB1LC_0LA0RE_0LD1RA_1LE1LF_1RB0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM11.

Module TM12.
Definition tm := TM_from_str "1RB0LD_0LC1RF_1LC1LD_1LE0LA_1RB---_0RB0RF".
Definition tm' := TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM12.

Module TM13.
Definition tm := TM_from_str "1RB0LA_0LC1RF_1LC1LD_1LE0LA_1RB---_0RB0RF".
Definition tm' := TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM13.

Module TM14.
Definition tm := TM_from_str "1RB1RF_0LC0RA_---1LD_1LE0LF_0RA0LB_1RB1RE".
Definition tm' := TM_from_str "1RB1RE_0LC0RF_---1LD_1LE0LA_0RF0LB_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM14.

Module TM15.
Definition tm := TM_from_str "1RB1LF_0LC0RD_1LE0RD_1LB0RC_1LA---_1RB0LF".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1LE0RD_1LB0RC_1LF---_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM15.

Module TM16.
Definition tm := TM_from_str "1RB1LE_0LC0RC_1LA0RD_1LB0RF_1RB0LE_---0RC".
Definition tm' := TM_from_str "1RB0LA_0LC0RC_1LE0RD_1LB0RF_1RB1LA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM16.

Module TM17.
Definition tm := TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LC1RF_1RB1RC_---0RB".
Definition tm' := TM_from_str "1RB1RC_0LC0RA_1LE0RD_1LC1RF_1RB0LC_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM17.

Module TM18.
Definition tm := TM_from_str "1RB1LE_0LC0RF_1LA0RD_1LE---_0LC0LD_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_0LC0RA_1LF0RD_1LE---_0LC0LD_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM18.

Module TM19.
Definition tm := TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_1RB0RC".
Definition tm' := TM_from_str "1RB0RC_0LC1LB_1RE0LD_1LB0RC_0RF---_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM19.

Module TM20.
Definition tm := TM_from_str "1RB0RE_0LC1RD_1RB1LC_0RB0RA_1RF0LB_0RB---".
Definition tm' := TM_from_str "1RB1LA_0LA1RC_0RB0RD_1RB0RE_1RF0LB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM20.

Module TM21.
Definition tm := TM_from_str "1RB0RE_0LC1RD_1RB1LC_0RB0RA_1RF0LB_0LB---".
Definition tm' := TM_from_str "1RB1LA_0LA1RC_0RB0RD_1RB0RE_1RF0LB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM21.

Module TM22.
Definition tm := TM_from_str "1RB0RD_0LC1RA_1RB1LC_0RB1RE_0RF0LE_0LD---".
Definition tm' := TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RB1RE_0RF0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CBADEF") 1%N 1%N. Qed.
End TM22.

Module TM23.
Definition tm := TM_from_str "1RB0RD_0LC1RA_1RB1LC_0RB1RE_0RF0LE_0LC---".
Definition tm' := TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RB1RE_0RF0LE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CBADEF") 1%N 1%N. Qed.
End TM23.

Module TM24.
Definition tm := TM_from_str "1RB0RD_0LC1RA_1RB1LC_0RB1RE_0RF0LE_0LA---".
Definition tm' := TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RB1RE_0RF0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CBADEF") 1%N 1%N. Qed.
End TM24.

Module TM25.
Definition tm := TM_from_str "1RB0RF_0LC0RE_0LD1LC_1LA0LE_1RB1RD_---0RA".
Definition tm' := TM_from_str "1RB1RD_0LC0RA_0LD1LC_1LE0LA_1RB0RF_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM25.

Module TM26.
Definition tm := TM_from_str "1RB0RE_0LC0RA_0LD1LC_1LA0LA_0RF0RF_1RB---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LD1LC_1LE0LE_1RB0RF_0RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM26.

Module TM27.
Definition tm := TM_from_str "1RB0RE_0LC0RA_0LD1LC_1LA0LA_0RA0RF_1RB---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LD1LC_1LE0LE_1RB0RF_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM27.

Module TM28.
Definition tm := TM_from_str "1RB1LF_0LC---_0RD1LC_1RB1RE_1RD1RF_0RA0LA".
Definition tm' := TM_from_str "1RB1RD_0LC---_0RA1LC_1RA1RE_0RF0LF_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 1%N 1%N. Qed.
End TM28.

Module TM29.
Definition tm := TM_from_str "1RB1LD_0LC0RE_1LD1LC_1RB0LC_0RF1LE_---1RA".
Definition tm' := TM_from_str "1RB0LC_0LC0RD_1LA1LC_0RE1LD_---1RF_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 1%N 1%N. Qed.
End TM29.

Module TM30.
Definition tm := TM_from_str "1RB1LD_0LC0RE_1LD1LC_1RB0LC_1RF1RA_---1LB".
Definition tm' := TM_from_str "1RB0LC_0LC0RD_1LA1LC_1RF1RE_1RB1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM30.

Module TM31.
Definition tm := TM_from_str "1RB1LD_0LC0RE_1LD1LC_1RB0LC_0RF1RA_---1RA".
Definition tm' := TM_from_str "1RB0LC_0LC0RD_1LA1LC_0RF1RE_1RB1LA_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM31.

Module TM32.
Definition tm := TM_from_str "1RB0RF_0LC0RE_1LD1LC_1RB0LB_0RD1RA_0LC---".
Definition tm' := TM_from_str "1RB0LB_0LC0RD_1LA1LC_0RA1RE_1RB0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM32.

Module TM33.
Definition tm := TM_from_str "1RB---_0LC0RD_1RD1LC_1RB1RE_1RD0RF_0RA0LB".
Definition tm' := TM_from_str "1RB1RD_0LC0RA_1RA1LC_1RA0RE_0RF0LB_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 1%N 1%N. Qed.
End TM33.

Module TM34.
Definition tm := TM_from_str "1RB0RB_0LC0RF_1RD1LC_1RE0LD_1RA---_1RB0RA".
Definition tm' := TM_from_str "1RB0RF_0LC0RA_1RD1LC_1RE0LD_1RF---_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM34.

Module TM35.
Definition tm := TM_from_str "1RB1LB_0LC0RE_0LD0RC_1LA0LF_1RA0RA_1RB---".
Definition tm' := TM_from_str "1RB---_0LC0RF_0LD0RC_1LE0LA_1RB1LB_1RE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM35.

Module TM36.
Definition tm := TM_from_str "1RB0RE_0LC0RA_1LD0LC_1RB1LC_---1RF_1LC0LB".
Definition tm' := TM_from_str "1RB1LC_0LC0RD_1LA0LC_1RB0RE_---1RF_1LC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM36.

Module TM37.
Definition tm := TM_from_str "1RB0RE_0LC0RA_1LD0LC_1RB1LC_---0RF_1LB1RB".
Definition tm' := TM_from_str "1RB1LC_0LC0RD_1LA0LC_1RB0RE_---0RF_1LB1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM37.

Module TM38.
Definition tm := TM_from_str "1RB0RD_0LC0RE_1LD0LC_1RA0LB_0RF---_1RB1RC".
Definition tm' := TM_from_str "1RB1RC_0LC0RF_1LD0LC_1RE0LB_1RB0RD_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM38.

Module TM39.
Definition tm := TM_from_str "1RB0LE_0LC0RD_---1LA_1RE1LE_1RB0RF_1LF0LB".
Definition tm' := TM_from_str "1RB0RF_0LC0RE_---1LD_1RB0LA_1RA1LA_1LF0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM39.

Module TM40.
Definition tm := TM_from_str "1RB0LE_0LC0RD_---1LA_1RE1LA_1RB0RF_1LF0LB".
Definition tm' := TM_from_str "1RB0RF_0LC0RE_---1LD_1RB0LA_1RA1LD_1LF0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM40.

Module TM41.
Definition tm := TM_from_str "1RB1LB_0LC0RD_0LE1LA_1RA0RA_1RB0LF_0LD---".
Definition tm' := TM_from_str "1RB0LF_0LC0RE_0LA1LD_1RB1LB_1RD0RD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM41.

Module TM42.
Definition tm := TM_from_str "1RB1LB_0LC0RD_0LE1LA_1RA0RA_1RB0LF_0RC---".
Definition tm' := TM_from_str "1RB0LF_0LC0RE_0LA1LD_1RB1LB_1RD0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM42.

Module TM43.
Definition tm := TM_from_str "1RB1LB_0LC0RD_0LE1LA_1RA0RA_1RB0LF_1RB---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LF1LD_1RB1LB_1RD0RD_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM43.

Module TM44.
Definition tm := TM_from_str "1RB1LB_0LC0RD_0LE1LA_1RA0RA_1RB0LF_1LA---".
Definition tm' := TM_from_str "1RB0LF_0LC0RE_0LA1LD_1RB1LB_1RD0RD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM44.

Module TM45.
Definition tm := TM_from_str "1RB1LB_0LC0RD_0LE1LA_1RA0RA_1LA0LF_1RB---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LF1LD_1RB1LB_1RD0RD_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM45.

Module TM46.
Definition tm := TM_from_str "1RB1LF_0RC0LD_1RD1RE_1LB0LD_1RA---_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_0RC0LD_1RD1RE_1LB0LD_1RF---_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM46.

Module TM47.
Definition tm := TM_from_str "1RB0LC_0RC---_1RD0LA_0LD1RE_1LA1RF_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_0RC---_1RD0LF_0LD1RE_1LF1RA_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM47.

Module TM48.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD0LE_1LE1RB_1RB0LF_1LC0LF".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1RD0LA_1LA1RB_1LC0LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM48.

Module TM49.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD0LD_1LE0RB_1RB0LF_1LC1LC".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1RD0LD_1LA0RB_1LC1LC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM49.

Module TM50.
Definition tm := TM_from_str "1RB0LE_0RC0RF_1RD0LA_1LE1RB_1LC0LE_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RA_1RD0LF_1LE1RB_1LC0LE_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM50.

Module TM51.
Definition tm := TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RA_1RD0LA_1LE1RB_0LF0LE_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM51.

Module TM52.
Definition tm := TM_from_str "1RB1RD_0RC0RF_1RD0LA_1LE1RB_0LA0LE_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RA_1RD0LF_1LE1RB_0LF0LE_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM52.

Module TM53.
Definition tm := TM_from_str "1RB---_0RC1RF_1RD0RC_1LE0LD_1RB1LD_1RA1RC".
Definition tm' := TM_from_str "1RB1LD_0RC1RE_1RD0RC_1LA0LD_1RF1RC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM53.

Module TM54.
Definition tm := TM_from_str "1RB---_0RC0LC_1RD0RF_1LE0LD_1RB0LD_1RE1RA".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM54.

Module TM55.
Definition tm := TM_from_str "1RB---_0RC0LC_1RD0RF_1LE0LD_1RB0LD_1RE0RA".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM55.

Module TM56.
Definition tm := TM_from_str "1RB0LC_0RC1RA_1RD0RF_1LE1RD_0RB0LD_1RB---".
Definition tm' := TM_from_str "1RB---_0RC1RF_1RD0RA_1LE1RD_0RB0LD_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM56.

Module TM57.
Definition tm := TM_from_str "1RB1RF_0RC0LC_1RD1RA_1LE0LE_0RA0LD_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0LC_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM57.

Module TM58.
Definition tm := TM_from_str "1RB1RF_0RC1RB_1RD1RA_1LE0LE_0RA0LD_1RB---".
Definition tm' := TM_from_str "1RB---_0RC1RB_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM58.

Module TM59.
Definition tm := TM_from_str "1RB1RF_0RC0LA_1RD1RA_1LE0LE_0RA0LD_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0LF_1RD1RF_1LE0LE_0RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM59.

Module TM60.
Definition tm := TM_from_str "1RB0RA_0RC---_1RD0LE_1LE1RF_1RB0LC_1RF1RA".
Definition tm' := TM_from_str "1RB0LC_0RC---_1RD0LA_1LA1RE_1RE1RF_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM60.

Module TM61.
Definition tm := TM_from_str "1RB0RA_0RC---_1RD0LE_1LE1RF_1RB0LC_1LE1RA".
Definition tm' := TM_from_str "1RB0LC_0RC---_1RD0LA_1LA1RE_1LA1RF_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM61.

Module TM62.
Definition tm := TM_from_str "1RB0LD_0RC0LB_1RD---_1RE1LA_1LD0RF_1RB1LD".
Definition tm' := TM_from_str "1RB1LD_0RC0LB_1RD---_1RE1LF_1LD0RA_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM62.

Module TM63.
Definition tm := TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RB_1RD0LE_1RE0RF_1LC0LE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM63.

Module TM64.
Definition tm := TM_from_str "1RB1RE_0RC1RD_1RD1LA_1RE0RF_1LC0LE_1RB---".
Definition tm' := TM_from_str "1RB---_0RC1RD_1RD1LF_1RE0RA_1LC0LE_1RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM64.

Module TM65.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD1RF_1RE1LE_1LA1LC_1RB0RD".
Definition tm' := TM_from_str "1RB0RD_0RC---_1RD1RA_1RE1LE_1LF1LC_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM65.

Module TM66.
Definition tm := TM_from_str "1RB0LF_0RC0RB_1LD0RD_1RC0LE_1LE1LA_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RB_1LD0RD_1RC0LE_1LE1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM66.

Module TM67.
Definition tm := TM_from_str "1RB1RA_0RC0LE_1LD1RA_1LD1LB_---0LF_1RB1LF".
Definition tm' := TM_from_str "1RB1LA_0RC0LF_1LD1RE_1LD1LB_1RB1RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM67.

Module TM68.
Definition tm := TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0LE_1RB1LF_1LE---".
Definition tm' := TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LA_1LA---_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM68.

Module TM69.
Definition tm := TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0RB_1RB1LF_1LE---".
Definition tm' := TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0RB_1LA---_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM69.

Module TM70.
Definition tm := TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0LA_1RB1LF_1LE---".
Definition tm' := TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LF_1LA---_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM70.

Module TM71.
Definition tm := TM_from_str "1RB0RD_0RC0RA_1LD1RE_0LE---_1RB0LF_1LE0LE".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_1LA0LA_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM71.

Module TM72.
Definition tm := TM_from_str "1RB---_0RC0LF_1LD0RE_0LE1LB_1RB1RE_1LA1LD".
Definition tm' := TM_from_str "1RB1RA_0RC0LE_1LD0RA_0LA1LB_1LF1LD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM72.

Module TM73.
Definition tm := TM_from_str "1RB1RD_0RC0RB_1LD1RF_0LE---_0LA1LE_1RB0RA".
Definition tm' := TM_from_str "1RB0RF_0RC0RB_1LD1RA_0LE---_0LF1LE_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM73.

Module TM74.
Definition tm := TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LE---_1LA0LE_1RB0RD".
Definition tm' := TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LF0LE_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM74.

Module TM75.
Definition tm := TM_from_str "1RB1RF_0RC0LC_1LD1RA_0LE0LD_1RB1LD_0RA---".
Definition tm' := TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0LD_1RB1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM75.

Module TM76.
Definition tm := TM_from_str "1RB1RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA---".
Definition tm' := TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1RB1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM76.

Module TM77.
Definition tm := TM_from_str "1RB0RB_0RC1RF_1LD0LF_0LE---_1RB0LC_1RA1LC".
Definition tm' := TM_from_str "1RB0LC_0RC1RE_1LD0LE_0LA---_1RF1LC_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM77.

Module TM78.
Definition tm := TM_from_str "1RB---_0RC1RD_1LD1LC_0LE0RF_1RB0LC_0RA0LF".
Definition tm' := TM_from_str "1RB0LC_0RC1RD_1LD1LC_0LA0RE_0RF0LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM78.

Module TM79.
Definition tm := TM_from_str "1RB---_0RC1RD_1LD1LC_0LE0RF_1RB0LC_0RA1RB".
Definition tm' := TM_from_str "1RB0LC_0RC1RD_1LD1LC_0LA0RE_0RF1RB_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM79.

Module TM80.
Definition tm := TM_from_str "1RB1RF_0RC0RE_1LD1RB_0LE0LC_1RA0LC_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RE_1LD1RB_0LE0LC_1RF0LC_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM80.

Module TM81.
Definition tm := TM_from_str "1RB---_0RC0LF_1LD0RE_0LE1LB_1RB1RA_1LE1LD".
Definition tm' := TM_from_str "1RB1RE_0RC0LF_1LD0RA_0LA1LB_1RB---_1LA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM81.

Module TM82.
Definition tm := TM_from_str "1RB---_0RC0LF_1LD0RE_0LE1LB_1RB1RA_1LA1LD".
Definition tm' := TM_from_str "1RB1RE_0RC0LF_1LD0RA_0LA1LB_1RB---_1LE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM82.

Module TM83.
Definition tm := TM_from_str "1RB1RD_0RC---_1LD0RA_0RE0LF_1RB1LC_0LD0RB".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM83.

Module TM84.
Definition tm := TM_from_str "1RB1RC_0RC1RF_1LD0RC_1LE0RA_1RB0LE_---1RD".
Definition tm' := TM_from_str "1RB0LA_0RC1RE_1LD0RC_1LA0RF_---1RD_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM84.

Module TM85.
Definition tm := TM_from_str "1RB0LC_0RC1RE_1LD0LF_1LE0RA_0LA0LD_1RB---".
Definition tm' := TM_from_str "1RB---_0RC1RE_1LD0LA_1LE0RF_0LF0LD_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM85.

Module TM86.
Definition tm := TM_from_str "1RB1LA_0RC1RD_1LD0LA_1LE0LF_1RB1LC_---0RB".
Definition tm' := TM_from_str "1RB1LC_0RC1RD_1LD0LF_1LA0LE_---0RB_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM86.

Module TM87.
Definition tm := TM_from_str "1RB0LD_0RC1RB_1LD0LF_1LE---_1RB1LC_0RA1LF".
Definition tm' := TM_from_str "1RB1LC_0RC1RB_1LD0LE_1LA---_0RF1LE_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM87.

Module TM88.
Definition tm := TM_from_str "1RB0RB_0RC0LF_1LD0RB_1LE0LB_0LA0LC_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0LB_0LF0LC_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM88.

Module TM89.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1RB0LB".
Definition tm' := TM_from_str "1RB0LB_0RC0RB_1LD0LF_1LE---_1LA1RF_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM89.

Module TM90.
Definition tm := TM_from_str "1RB0LA_0RC0RB_1LD0LF_1LE1LD_0LC1LA_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RB_1LD0LA_1LE1LD_0LC1LF_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM90.

Module TM91.
Definition tm := TM_from_str "1RB0LA_0RC0RB_1LD0LF_1LE0LB_0LC1LA_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RB_1LD0LA_1LE0LB_0LC1LF_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM91.

Module TM92.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1RB0LB".
Definition tm' := TM_from_str "1RB0LB_0RC0RB_1LD0LF_1LE---_1LA0LF_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM92.

Module TM93.
Definition tm := TM_from_str "1RB---_0RC1RF_1LD0RB_1RE0LD_1RB1LE_1RA1RC".
Definition tm' := TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1RF1RC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM93.

Module TM94.
Definition tm := TM_from_str "1RB0LA_0RC1RF_0RD---_0LD1LE_1LA0RB_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_0RC1RA_0RD---_0LD1LE_1LF0RB_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM94.

Module TM95.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE0LD_1LA0LD_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RF_0RD0RA_1LE0LD_1LF0LD_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM95.

Module TM96.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE0LD_1LA1LC_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RF_0RD0RA_1LE0LD_1LF1LC_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM96.

Module TM97.
Definition tm := TM_from_str "1RB1LA_0RC0RD_0LD0RB_1LD1LE_0LA1LF_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0RD_0LD0RB_1LD1LE_0LF1LA_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM97.

Module TM98.
Definition tm := TM_from_str "1RB0LD_0RC0RE_0LD0RA_1LE0LC_1RB0LF_1LD---".
Definition tm' := TM_from_str "1RB0LE_0RC0RA_0LD0RF_1LA0LC_1LD---_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM98.

Module TM99.
Definition tm := TM_from_str "1RB0LB_0RC0RE_0LD0RA_1LE0LC_1RB0LF_1LD---".
Definition tm' := TM_from_str "1RB0LE_0RC0RA_0LD0RF_1LA0LC_1LD---_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM99.

Module TM100.
Definition tm := TM_from_str "1RB---_0RC1RD_0LD1RF_1LE0RB_1RB0LE_0RD0RA".
Definition tm' := TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM100.

Module TM101.
Definition tm := TM_from_str "1RB1RD_0RC0RF_0LD1RA_1LE0LC_1RB0LE_0RA---".
Definition tm' := TM_from_str "1RB0LA_0RC0RF_0LD1RE_1LA0LC_1RB1RD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM101.

Module TM102.
Definition tm := TM_from_str "1RB1RD_0RC0RF_0LD1RA_1LE1RB_1RB0LE_0RA---".
Definition tm' := TM_from_str "1RB0LA_0RC0RF_0LD1RE_1LA1RB_1RB1RD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM102.

Module TM103.
Definition tm := TM_from_str "1RB1RD_0RC0RF_0LD1RA_1LE0RB_1RB0LE_0RA---".
Definition tm' := TM_from_str "1RB0LA_0RC0RF_0LD1RE_1LA0RB_1RB1RD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM103.

Module TM104.
Definition tm := TM_from_str "1RB0RA_0RC0RA_0LD0LF_1LE0RF_1RB1LC_1LC---".
Definition tm' := TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0RF_1RB0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM104.

Module TM105.
Definition tm := TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_---0LD".
Definition tm' := TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB0RE_1RF0RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM105.

Module TM106.
Definition tm := TM_from_str "1RB0RD_0RC0RE_1LC1LD_1RB0LD_0RB1RF_---1RA".
Definition tm' := TM_from_str "1RB0LA_0RC0RD_1LC1LA_0RB1RE_---1RF_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 1%N 1%N. Qed.
End TM106.

Module TM107.
Definition tm := TM_from_str "1RB0LE_0RC0RA_1LC1LD_1RB0LB_0LF0RC_---1LA".
Definition tm' := TM_from_str "1RB0LB_0RC0RD_1LC1LA_1RB0LE_0LF0RC_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM107.

Module TM108.
Definition tm := TM_from_str "1RB1RA_0RC0LE_1LC1LD_0RA0LE_---0LF_1RB1LF".
Definition tm' := TM_from_str "1RB1LA_0RC0LF_1LC1LD_0RE0LF_1RB1RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM108.

Module TM109.
Definition tm := TM_from_str "1RB0LA_0RC1RF_1LC1RD_1RE1LA_1RB0RE_---0RB".
Definition tm' := TM_from_str "1RB0RA_0RC1RF_1LC1RD_1RA1LE_1RB0LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM109.

Module TM110.
Definition tm := TM_from_str "1RB0LD_0RC1LF_1LC1RD_1RE0LA_1RB0RB_1LD---".
Definition tm' := TM_from_str "1RB0RB_0RC1LF_1LC1RD_1RA0LE_1RB0LD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM110.

Module TM111.
Definition tm := TM_from_str "1RB0LD_0RC0LF_1LC1RD_1RE0LA_1RB0RB_0LE---".
Definition tm' := TM_from_str "1RB0RB_0RC0LF_1LC1RD_1RA0LE_1RB0LD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM111.

Module TM112.
Definition tm := TM_from_str "1RB---_0RC0LD_1LA0RF_1LA1LE_0LF1LB_1RB1RF".
Definition tm' := TM_from_str "1RB1RA_0RC0LE_1LD0RA_1RB---_1LD1LF_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM112.

Module TM113.
Definition tm := TM_from_str "1RB---_0RC0LD_1LA0RF_1LF1LE_0LF1LB_1RB1RA".
Definition tm' := TM_from_str "1RB1RD_0RC0LE_1LD0RA_1RB---_1LA1LF_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM113.

Module TM114.
Definition tm := TM_from_str "1RB---_0RC0LD_1LA0RF_1LA1LE_0LF1LB_1RB1RA".
Definition tm' := TM_from_str "1RB1RD_0RC0LE_1LD0RA_1RB---_1LD1LF_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM114.

Module TM115.
Definition tm := TM_from_str "1RB1RF_0RC0LD_1LA0RA_1LF1LE_0LA1LB_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0LE_1LD0RD_1RB1RA_1LA1LF_0LD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM115.

Module TM116.
Definition tm := TM_from_str "1RB1RF_0RC0LD_1LA0RA_1LA1LE_0LA1LB_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0LE_1LD0RD_1RB1RA_1LD1LF_0LD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM116.

Module TM117.
Definition tm := TM_from_str "1RB1RA_0RC0LD_1LA0RA_1LF1LE_0LA1LB_1RB---".
Definition tm' := TM_from_str "1RB---_0RC0LE_1LD0RD_1RB1RD_1LA1LF_0LD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM117.

Module TM118.
Definition tm := TM_from_str "1RB1RF_0RC0LD_1LA1RA_0LE1LD_1RB0RE_0RB---".
Definition tm' := TM_from_str "1RB0RA_0RC0LE_1LD1RD_1RB1RF_0LA1LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM118.

Module TM119.
Definition tm := TM_from_str "1RB1RF_0RC0LD_1LA1RA_0LE1LD_1RB0RA_0RB---".
Definition tm' := TM_from_str "1RB0RD_0RC0LE_1LD1RD_1RB1RF_0LA1LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM119.

Module TM120.
Definition tm := TM_from_str "1RB0RE_0RC0LD_1LA1RE_0LA1LD_1RB1RF_0RB---".
Definition tm' := TM_from_str "1RB1RF_0RC0LE_1LD1RA_1RB0RA_0LD1LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM120.

Module TM121.
Definition tm := TM_from_str "1RB0RA_0RC0LD_1LA1RE_0LA1LD_1RB1RF_0RB---".
Definition tm' := TM_from_str "1RB1RF_0RC0LE_1LD1RA_1RB0RD_0LD1LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM121.

Module TM122.
Definition tm := TM_from_str "1RB0LF_0RC0LD_1LA1RE_1RB1LB_1RC1RF_---0LD".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM122.

Module TM123.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LA1RE_1RB1LB_1RC1RF_---0LD".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM123.

Module TM124.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LA1RE_1RB1LB_1RC0RF_---1LD".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC0RF_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM124.

Module TM125.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LA1RE_1RB1LB_1RC0RF_---0LB".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC0RF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM125.

Module TM126.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LA1RE_1RB1LB_1RC0RF_---1LA".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC0RF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM126.

Module TM127.
Definition tm := TM_from_str "1RB0LE_0RC1LD_1LA1RC_---1LE_0LD0LF_1RB1RF".
Definition tm' := TM_from_str "1RB1RA_0RC1LE_1LD1RC_1RB0LF_---1LF_0LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM127.

Module TM128.
Definition tm := TM_from_str "1RB0LE_0RC1LD_1LA1RC_---1LE_0LD0LF_1RB1RA".
Definition tm' := TM_from_str "1RB1RD_0RC1LE_1LD1RC_1RB0LF_---1LF_0LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM128.

Module TM129.
Definition tm := TM_from_str "1RB1LC_0RC1LD_1LA0LE_---0LA_0RF1LF_1RB0LD".
Definition tm' := TM_from_str "1RB0LE_0RC1LE_1LD0LF_1RB1LC_---0LD_0RA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM129.

Module TM130.
Definition tm := TM_from_str "1RB1LC_0RC1LD_1LA0LE_---0LA_0RA1LF_1RB0LD".
Definition tm' := TM_from_str "1RB0LE_0RC1LE_1LD0LF_1RB1LC_---0LD_0RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM130.

Module TM131.
Definition tm := TM_from_str "1RB1LE_1LC1RC_1RF1RD_1RE0RD_1LA0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1LC1RC_1RA1RD_1RE0RD_1LF0LE_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM131.

Module TM132.
Definition tm := TM_from_str "1RB0LA_1LC1RF_1RB1RD_1LE0RD_1LA0RC_---1RE".
Definition tm' := TM_from_str "1RB1RC_1LA1RF_1LD0RC_1LE0RA_1RB0LE_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM132.

Module TM133.
Definition tm := TM_from_str "1RB1LF_1LC0RA_0LD1RD_1LA0LE_1RB1LB_0RB---".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0LD1RD_1LE0LA_1RB1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM133.

Module TM134.
Definition tm := TM_from_str "1RB0RA_1LC0LE_1RA1LD_0LB0LA_0LF0RC_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0LF_1RE1LD_0LB0LE_1RB0RE_0LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM134.

Module TM135.
Definition tm := TM_from_str "1RB0LF_1LC0RE_1LA1LD_0LB0RB_1LB1RB_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_1LE1LD_0LB0RB_1RB0LA_1LB1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM135.

Module TM136.
Definition tm := TM_from_str "1RB0LF_1LC1RE_---1LD_0RB0LA_0RF1RA_1RB0LB".
Definition tm' := TM_from_str "1RB0LB_1LC1RE_---1LD_0RB0LF_0RA1RF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM136.

Module TM137.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LB---_1RB0RF_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM137.

Module TM138.
Definition tm := TM_from_str "1RB1LC_1LC0RE_1RB1LD_1LB1LF_1RA0LF_0LB---".
Definition tm' := TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RF0LE_0LB---_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM138.

Module TM139.
Definition tm := TM_from_str "1RB0RB_1LC1RA_1RB1LD_1LB0LE_0LF1RE_---1LC".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LB0LE_1RB0RB_0LF1RE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM139.

Module TM140.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LB0LE_1RB0RA_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LB0LA_1RB1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM140.

Module TM141.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LB0LA_1RB0RA_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LB0LE_1RB1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM141.

Module TM142.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_1LB0RA_1RB0LE".
Definition tm' := TM_from_str "1RB0LF_1LC0RF_1LE1LD_1LB---_1RB0RA_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM142.

Module TM143.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_1LD0RA_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_1LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM143.

Module TM144.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_0RD0RA_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_0RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM144.

Module TM145.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_1RC0RA_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_1RC0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM145.

Module TM146.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_1RB0RA_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM146.

Module TM147.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_1LB0RA_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM147.

Module TM148.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_0LB0RA_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_1LE1LD_1LB---_1RB0RA_0LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM148.

Module TM149.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC1LF_1RB0RE_0LA---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1LE1LD_0LC1LF_1RB1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM149.

Module TM150.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA1LD_0LC0LF_0RD0LB_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RE_1LE1LD_0LC0LA_1RB1RF_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM150.

Module TM151.
Definition tm := TM_from_str "1RB0RA_1LC1RE_1RB1LD_1LC0LF_0RA0LA_1LE---".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LF_0RE0LE_1RB0RE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM151.

Module TM152.
Definition tm := TM_from_str "1RB0RB_1LC1RA_1RB1LD_1LC0LE_0LF1LC_---0LA".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LE_1RB0RB_0LF1LA_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM152.

Module TM153.
Definition tm := TM_from_str "1RB1RF_1LC0RA_---1LD_0LE1LB_1RD1LA_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1RD1LF_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM153.

Module TM154.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1RB1LD_0LE0LF_1LC0RF_1LD---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA0RF_1RB0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM154.

Module TM155.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1RB1LD_0LE1LF_0LB1LE_0RD---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_0LD1LF_0LB1LD_1RB1RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM155.

Module TM156.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1RB1LD_0LE---_0LB1LC_1RE0RC".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_0LD---_0LB1LA_1RB0RF_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM156.

Module TM157.
Definition tm := TM_from_str "1RB1RB_1LC1RF_---1LD_0LE1LC_1LA0LF_1RB0RA".
Definition tm' := TM_from_str "1RB0RF_1LC1RA_---1LD_0LE1LC_1LF0LA_1RB1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM157.

Module TM158.
Definition tm := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1LA1LF_1RB1RA".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_---1LD_0LE1LB_1LF1LA_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM158.

Module TM159.
Definition tm := TM_from_str "1RB1RF_1LC0RA_---1LD_0LE0LF_1LA1LD_1RB0LB".
Definition tm' := TM_from_str "1RB0LB_1LC0RF_---1LD_0LE0LA_1LF1LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM159.

Module TM160.
Definition tm := TM_from_str "1RB1RF_1LC0RA_---1LD_0LE1LB_1LA0RD_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1LF0RD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM160.

Module TM161.
Definition tm := TM_from_str "1RB1RF_1LC0RA_---1LD_0LE1LB_1LA1LA_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1LF1LF_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM161.

Module TM162.
Definition tm := TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE---_1RF1LB_1LA0RF".
Definition tm' := TM_from_str "1RB1LC_1LA0RF_1LD---_1RE1LB_1LF0RE_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM162.

Module TM163.
Definition tm := TM_from_str "1RB1LF_1LC0RA_---1LD_1LE0LA_1RE1RC_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_---1LD_1LE0LF_1RE1RC_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM163.

Module TM164.
Definition tm := TM_from_str "1RB---_1LC0RF_0LC1LD_1LE0RB_1RB0LA_0RB0RD".
Definition tm' := TM_from_str "1RB0LF_1LC0RE_0LC1LD_1LA0RB_0RB0RD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM164.

Module TM165.
Definition tm := TM_from_str "1RB0LC_1LC1RE_1RB1LD_1LE0LF_1LA0RE_---0LA".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LD0LF_1LE0RD_1RB0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM165.

Module TM166.
Definition tm := TM_from_str "1RB1RD_1LC1RA_1RB1LD_1RE0RA_---0LF_1LC1LF".
Definition tm' := TM_from_str "1RB1LC_1LA1RF_1RD0RF_---0LE_1LA1LE_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM166.

Module TM167.
Definition tm := TM_from_str "1RB1RC_1LC0RF_---1LD_1RE0LD_1RB1RE_0RE0RA".
Definition tm' := TM_from_str "1RB1RA_1LC0RE_---1LD_1RA0LD_0RA0RF_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM167.

Module TM168.
Definition tm := TM_from_str "1RB1RF_1LC1RE_0LD1LD_1RE0LC_0RA1RD_1RB---".
Definition tm' := TM_from_str "1RB---_1LC1RE_0LD1LD_1RE0LC_0RF1RD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM168.

Module TM169.
Definition tm := TM_from_str "1RB1RF_1LC0LE_0LD1LD_1RE0LC_0RA1RD_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0LE_0LD1LD_1RE0LC_0RF1RD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM169.

Module TM170.
Definition tm := TM_from_str "1RB1RF_1LC0RC_0LD1LD_1RE0LC_0RA1RD_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RC_0LD1LD_1RE0LC_0RF1RD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM170.

Module TM171.
Definition tm := TM_from_str "1RB0RB_1LC0RF_1RB1LD_1RE0LC_---1RA_1LF0RD".
Definition tm' := TM_from_str "1RB1LC_1LA0RF_1RD0LA_---1RE_1RB0RB_1LF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM171.

Module TM172.
Definition tm := TM_from_str "1RB1LF_1LC0RE_0LD0RD_1LA1LB_1RB0RB_0LE---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_0LD0RD_1LE1LB_1RB1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM172.

Module TM173.
Definition tm := TM_from_str "1RB---_1LC0LE_1RB0RD_1RF1LB_0LA1LD_0RE0RF".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_1RE1LB_0LF1LC_0RD0RE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM173.

Module TM174.
Definition tm := TM_from_str "1RB1LE_1LC0RF_1LA0RD_0LD1RC_0LB---_1RB1RB".
Definition tm' := TM_from_str "1RB1RB_1LC0RA_1LE0RD_0LD1RC_1RB1LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM174.

Module TM175.
Definition tm := TM_from_str "1RB1LE_1LC0RF_1LA0RD_0LC1RC_0LB---_1RB1RB".
Definition tm' := TM_from_str "1RB1RB_1LC0RA_1LE0RD_0LC1RC_1RB1LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM175.

Module TM176.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_0LD0RD_1LF0LE_1LB1LA_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM176.

Module TM177.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_0LD0RD_1LF0LE_1LB0LA_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM177.

Module TM178.
Definition tm := TM_from_str "1RB---_1LC0LE_1RB0RD_1RA1RE_1LF1RC_0LD0LF".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM178.

Module TM179.
Definition tm := TM_from_str "1RB---_1LC1RB_1RB0RD_1RA1RE_1LF1RC_0LD0LF".
Definition tm' := TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM179.

Module TM180.
Definition tm := TM_from_str "1RB1RE_1LC0RD_1RB0LD_1RA0LC_0RF---_1RD0RA".
Definition tm' := TM_from_str "1RB0LC_1LA0RC_1RD0LA_1RB1RE_0RF---_1RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM180.

Module TM181.
Definition tm := TM_from_str "1RB1RD_1LC1RE_1RB0LD_0LB1LF_0RF---_0LC0RA".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_0LB1LE_0RE---_0LA0RF_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM181.

Module TM182.
Definition tm := TM_from_str "1RB0RC_1LC0RE_1RB0LD_0RB0LC_0RF0LF_1RA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_0RB0LA_0RE0LE_1RF---_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM182.

Module TM183.
Definition tm := TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB0LF_0RE0RA_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RC_1RE0LD_1LB0LA_0RE0RF_1RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM183.

Module TM184.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1LC1RC_0RE0LD_1LB0LB_0RF0LE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM184.

Module TM185.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA1RB_1RB---".
Definition tm' := TM_from_str "1RB---_1LC1RC_0RE0LD_1LB0LB_0RF1RB_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM185.

Module TM186.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RE_1LE0LD_1LB0LA_1RB1RF_0RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM186.

Module TM187.
Definition tm := TM_from_str "1RB0RD_1LC0LC_1RE0LD_0LC0RF_0RB0RA_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0LC_1RE0LD_0LC0RA_0RB0RF_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM187.

Module TM188.
Definition tm := TM_from_str "1RB0RE_1LC1RF_1RA0LD_0RC1LF_0RD---_1RB0LF".
Definition tm' := TM_from_str "1RB0LA_1LC1RA_1RE0LD_0RC1LA_1RB0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM188.

Module TM189.
Definition tm := TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LA_1RD1RA_1RB---".
Definition tm' := TM_from_str "1RB---_1LC1RE_1RE0LD_1LC0LF_1RD1RF_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM189.

Module TM190.
Definition tm := TM_from_str "1RB0RD_1LC1RE_1RB0LD_1LC1RB_1RB1RF_---0RA".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RB1RE_---0RF_1RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM190.

Module TM191.
Definition tm := TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LC0LD_0RA0RF_1RE---".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE0RF_1RB0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM191.

Module TM192.
Definition tm := TM_from_str "1RB1RE_1LC1RA_1RB0LD_1LC1RB_---0RF_1RB0RD".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RB1RE_---0RF_1RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM192.

Module TM193.
Definition tm := TM_from_str "1RB0RE_1LC0LC_1RA0LD_1LC0LF_0RC---_1RB1LF".
Definition tm' := TM_from_str "1RB1LA_1LC0LC_1RE0LD_1LC0LA_1RB0RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM193.

Module TM194.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LA0LD_1LC---_0LF0RB_1RB0LF".
Definition tm' := TM_from_str "1RB0LA_1LC0RF_1LE0LD_1LC---_1RB1LA_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM194.

Module TM195.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LA0LD_1LC---_0LA0RB_1RB0LF".
Definition tm' := TM_from_str "1RB0LA_1LC0RF_1LE0LD_1LC---_1RB1LA_0LE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM195.

Module TM196.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA0LD_1LC---_1LB0RA_1RB0LE".
Definition tm' := TM_from_str "1RB0LF_1LC0RF_1LE0LD_1LC---_1RB0RA_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM196.

Module TM197.
Definition tm := TM_from_str "1RB1RC_1LC1RF_1RA0LD_1RC0LE_1RB1LA_0RD---".
Definition tm' := TM_from_str "1RB1LE_1LC1RF_1RE0LD_1RC0LA_1RB1RC_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM197.

Module TM198.
Definition tm := TM_from_str "1RB1RA_1LC0RB_0LF0LD_0LE0LA_1RE0RA_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RB_0LA0LD_0LE0LF_1RE0RF_1RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM198.

Module TM199.
Definition tm := TM_from_str "1RB0RB_1LC0RF_1RE0LD_0LE---_1LB0RA_1RB1LD".
Definition tm' := TM_from_str "1RB1LD_1LC0RA_1RE0LD_0LE---_1LB0RF_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM199.

Module TM200.
Definition tm := TM_from_str "1RB0RA_1LC1RF_1RB0LD_0LE---_1LB1LE_1LA0LA".
Definition tm' := TM_from_str "1RB0LC_1LA1RE_0LD---_1LB1LD_1LF0LF_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM200.

Module TM201.
Definition tm := TM_from_str "1RB0RA_1LC0RF_1RB0LD_0LE---_1LB1LE_0RA0LF".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_0LD---_1LB1LD_0RF0LE_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM201.

Module TM202.
Definition tm := TM_from_str "1RB0RA_1LC0RF_1RB0LD_0LE---_1LB1LE_0RA1RB".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_0LD---_1LB1LD_0RF1RB_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM202.

Module TM203.
Definition tm := TM_from_str "1RB0LB_1LC0RF_1LE0LD_0LE---_1LA1RE_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE---_1LF1RE_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM203.

Module TM204.
Definition tm := TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LF_0RE0LB_0LE---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD1LF_0RD0LB_1RB1RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM204.

Module TM205.
Definition tm := TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE0LF_0RE0LB_0LB---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0LF_0RD0LB_1RB1RA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM205.

Module TM206.
Definition tm := TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE0LF_0RE0LB_0LB---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0LF_0RD0LB_1RB1RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM206.

Module TM207.
Definition tm := TM_from_str "1RB---_1LC1RF_1LA0LD_1LE1LB_1RB0RC_0LE0RF".
Definition tm' := TM_from_str "1RB0RC_1LC1RE_1LF0LD_1LA1LB_0LA0RE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM207.

Module TM208.
Definition tm := TM_from_str "1RB0LF_1LC0RE_---0LD_1LE0RB_1RB1RA_---1LD".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_---0LD_1LA0RB_1RB0LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM208.

Module TM209.
Definition tm := TM_from_str "1RB0LA_1LC0RD_---0LD_1LE0RF_1RB1LA_0LE0RB".
Definition tm' := TM_from_str "1RB1LF_1LC0RD_---0LD_1LA0RE_0LA0RB_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM209.

Module TM210.
Definition tm := TM_from_str "1RB0LA_1LC0RD_---0LD_1LE0RF_1RB1LA_0LA0RB".
Definition tm' := TM_from_str "1RB1LF_1LC0RD_---0LD_1LA0RE_0LF0RB_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM210.

Module TM211.
Definition tm := TM_from_str "1RB---_1LC0RC_0RE0LD_1LE1LD_1RB1RF_1RA0LC".
Definition tm' := TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LA1LD_1RF0LC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM211.

Module TM212.
Definition tm := TM_from_str "1RB1RF_1LC1RB_---0LD_1LE1LF_1RB0LB_1LD0RA".
Definition tm' := TM_from_str "1RB0LB_1LC1RB_---0LD_1LA1LE_1LD0RF_1RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM212.

Module TM213.
Definition tm := TM_from_str "1RB1LD_1LC0RB_1RE0LD_1LE0LA_1RB0LF_---1RC".
Definition tm' := TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA0LF_---1RC_1RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM213.

Module TM214.
Definition tm := TM_from_str "1RB1RF_1LC1RA_---0LD_1LE1LD_1RB1LF_1RC0RA".
Definition tm' := TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1LD_1RB1RF_1RC0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM214.

Module TM215.
Definition tm := TM_from_str "1RB0RC_1LC1RA_1RF0LD_1LE1LD_1RB0LA_---1RB".
Definition tm' := TM_from_str "1RB0LE_1LC1RE_1RF0LD_1LA1LD_1RB0RC_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM215.

Module TM216.
Definition tm := TM_from_str "1RB0RC_1LC1RA_1RF0LD_1LE1LD_1RB0LA_---0LB".
Definition tm' := TM_from_str "1RB0LE_1LC1RE_1RF0LD_1LA1LD_1RB0RC_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM216.

Module TM217.
Definition tm := TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1RB1LF_1LB0RD".
Definition tm' := TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LE_1RB1RE_1LB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM217.

Module TM218.
Definition tm := TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1RB1LF_1LB0LD".
Definition tm' := TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LE_1RB1RE_1LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM218.

Module TM219.
Definition tm := TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1RB1LF_1LB1RC".
Definition tm' := TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LE_1RB1RE_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM219.

Module TM220.
Definition tm := TM_from_str "1RB1RF_1LC0RA_---0LD_1LE0LF_1RB0LE_1LA0LB".
Definition tm' := TM_from_str "1RB0LA_1LC0RE_---0LD_1LA0LF_1RB1RF_1LE0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM220.

Module TM221.
Definition tm := TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE0LA_1RB1LC_---0RA".
Definition tm' := TM_from_str "1RB1LC_1LC0RE_1LF0LD_1LA0LE_1RB1RE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM221.

Module TM222.
Definition tm := TM_from_str "1RB0RF_1LC0LF_1RB0LD_1LE---_0LB0RC_0RA1RF".
Definition tm' := TM_from_str "1RB0LC_1LA0LE_1LD---_0LB0RA_0RF1RE_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM222.

Module TM223.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_1LF0LD_1LE0LA_0LB0LE_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM223.

Module TM224.
Definition tm := TM_from_str "1RB1RF_1LC0RC_1RB0LD_1LE1LC_1RA0RC_1RA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RA_1LD1LA_1RE0RA_1RB1RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM224.

Module TM225.
Definition tm := TM_from_str "1RB1RE_1LC0RF_---0LD_1LE1LF_1RA0RC_1RB0LD".
Definition tm' := TM_from_str "1RB0LD_1LC0RA_---0LD_1LE1LA_1RF0RC_1RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM225.

Module TM226.
Definition tm := TM_from_str "1RB1RE_1LC0RC_1RB0LD_1LE1LC_1RA1RF_---1LB".
Definition tm' := TM_from_str "1RB0LC_1LA0RA_1LD1LA_1RE1RF_1RB1RD_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM226.

Module TM227.
Definition tm := TM_from_str "1RB1RE_1LC0RC_1RB0LD_1LE1LC_1RA0RF_---0LD".
Definition tm' := TM_from_str "1RB0LC_1LA0RA_1LD1LA_1RE0RF_1RB1RD_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM227.

Module TM228.
Definition tm := TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE---_1LA1LF_0RA1LB".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD---_1LE1LF_1RB0RA_0RE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBACDF") 1%N 1%N. Qed.
End TM228.

Module TM229.
Definition tm := TM_from_str "1RB0RB_1LC1RA_1RB0LD_1RE1LE_1LF0LC_---0RB".
Definition tm' := TM_from_str "1RB0LC_1LA1RF_1RD1LD_1LE0LA_---0RB_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM229.

Module TM230.
Definition tm := TM_from_str "1RB1RD_1LC1RF_1RA0LD_1RE0LB_0RC---_1RB0RA".
Definition tm' := TM_from_str "1RB0RF_1LC1RA_1RF0LD_1RE0LB_0RC---_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM230.

Module TM231.
Definition tm := TM_from_str "1RB---_1LC0RD_1LD0LD_1RE0LC_1RB0RF_1RE1RA".
Definition tm' := TM_from_str "1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM231.

Module TM232.
Definition tm := TM_from_str "1RB0RA_1LC1RC_1RA0LD_1RE1LD_1RB0LF_---0LE".
Definition tm' := TM_from_str "1RB0LF_1LC1RC_1RE0LD_1RA1LD_1RB0RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM232.

Module TM233.
Definition tm := TM_from_str "1RB---_1LC0RC_0LF0LD_1RE0LB_1RB1RA_0RD1LF".
Definition tm' := TM_from_str "1RB1RF_1LC0RC_0LE0LD_1RA0LB_0RD1LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM233.

Module TM234.
Definition tm := TM_from_str "1RB0RC_1LC0RB_1LD0LD_1RE0LB_1RB0RF_---0RA".
Definition tm' := TM_from_str "1RB0RE_1LC0RB_1LD0LD_1RA0LB_---0RF_1RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM234.

Module TM235.
Definition tm := TM_from_str "1RB0LF_1LC0RB_0RA0LD_1RE0LC_1RA---_1RB0RD".
Definition tm' := TM_from_str "1RB0RD_1LC0RB_0RF0LD_1RE0LC_1RF---_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM235.

Module TM236.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RB0LA_1RF0RC_---1RD".
Definition tm' := TM_from_str "1RB0LD_1LC1RE_1LA1RC_1RB1LD_1RF0RC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM236.

Module TM237.
Definition tm := TM_from_str "1RB1LE_1LC0RD_1RB1LC_1LA1RD_1LF0LC_---0LD".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_1LF0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM237.

Module TM238.
Definition tm := TM_from_str "1RB1LE_1LC0RD_1RB1LC_1LA1RD_1LF0LC_---1LA".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_1LF0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM238.

Module TM239.
Definition tm := TM_from_str "1RB1LE_1LC0RD_1RB1LC_1LA1RD_0LF0LC_---0LD".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_0LF0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM239.

Module TM240.
Definition tm := TM_from_str "1RB1LE_1LC0RD_1RB1LC_1LA1RD_0LF0LC_---1LA".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_0LF0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBACEF") 1%N 1%N. Qed.
End TM240.

Module TM241.
Definition tm := TM_from_str "1RB---_1LC0LD_1RB1LC_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB1LA_1LA0LC_0LF1LD_1RE1LB_0RC0RE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM241.

Module TM242.
Definition tm := TM_from_str "1RB1LF_1LC0RE_0LD1LC_1LA1LD_1RB0RB_0LE---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_0LD1LC_1LE1LD_1RB1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM242.

Module TM243.
Definition tm := TM_from_str "1RB1LF_1LC0RE_0LD1LC_1LA1LB_1RB0RB_0LE---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_0LD1LC_1LE1LB_1RB1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM243.

Module TM244.
Definition tm := TM_from_str "1RB1LF_1LC0RA_0LD0LC_1LE0RB_1LA0LB_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_0LD0LC_1LE0RB_1LF0LB_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM244.

Module TM245.
Definition tm := TM_from_str "1RB1LB_1LC0RF_1LD0LC_1LE1RC_1LA---_1RB0RB".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LD0LC_1LE1RC_1LF---_1RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM245.

Module TM246.
Definition tm := TM_from_str "1RB---_1LC1RE_1LD0LC_1RB0LE_1RF1LD_1RB0RA".
Definition tm' := TM_from_str "1RB0LD_1LC1RD_1LA0LC_1RE1LA_1RB0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 1%N 1%N. Qed.
End TM246.

Module TM247.
Definition tm := TM_from_str "1RB0RF_1LC1RE_1LD0LC_1RB0LE_1RA1LD_1RB---".
Definition tm' := TM_from_str "1RB0LD_1LC1RD_1LA0LC_1RE1LA_1RB0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM247.

Module TM248.
Definition tm := TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RB0LE_1RA0RF_0LC---".
Definition tm' := TM_from_str "1RB0LD_1LC1RD_1LA0LC_1RE0RF_1RB0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM248.

Module TM249.
Definition tm := TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RB0LE_1RA0RF_0LC---".
Definition tm' := TM_from_str "1RB0LD_1LC1RD_1LA0LC_1RE0RF_1RB0RE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM249.

Module TM250.
Definition tm := TM_from_str "1RB0LF_1LC1RE_1LD0LC_1RB0LC_0RA0RF_1RE---".
Definition tm' := TM_from_str "1RB0LC_1LC1RD_1LA0LC_0RE0RF_1RB0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM250.

Module TM251.
Definition tm := TM_from_str "1RB0RB_1LC1RE_1LD0LC_1RB0LF_0RA1LF_---1RB".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_1LA0LC_0RE1LF_1RB0RB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM251.

Module TM252.
Definition tm := TM_from_str "1RB0RB_1LC1RE_1LD0LC_1RB1LF_0RA1RE_---0LC".
Definition tm' := TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE1RD_1RB0RB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM252.

Module TM253.
Definition tm := TM_from_str "1RB0RB_1LC1RE_1LD0LC_1RB0LF_0RA1RE_---1RB".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_1LA0LC_0RE1RD_1RB0RB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM253.

Module TM254.
Definition tm := TM_from_str "1RB1RE_1LC0RD_1LD0LC_1RB1RA_0RF---_0LB0RB".
Definition tm' := TM_from_str "1RB1RD_1LC0RA_1LA0LC_1RB1RE_0RF---_0LB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM254.

Module TM255.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB1LE_0LD0LF_0LA---".
Definition tm' := TM_from_str "1RB1LE_1LC0RD_1LA0LC_1RB0RD_0LA0LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM255.

Module TM256.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1LD0LC_1RB0LA_0LB1LF_1RC---".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB1LE_0LB1LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM256.

Module TM257.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1LD0LC_1RB0LA_0LB0LF_0LC---".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB1LE_0LB0LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM257.

Module TM258.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_0RD0RF_0RC---".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_0RA0RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM258.

Module TM259.
Definition tm := TM_from_str "1RB0LE_1LC0RA_1LD0LC_1RB0LA_0RC0LF_0RD---".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0LE_0RC0LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM259.

Module TM260.
Definition tm := TM_from_str "1RB0LE_1LC0RA_1LD0LC_1RB0LA_0RC0LF_1LB---".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0LE_0RC0LF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM260.

Module TM261.
Definition tm := TM_from_str "1RB0LE_1LC0RA_1LD0LC_1RB0LA_0RC0LF_0RA---".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0LE_0RC0LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM261.

Module TM262.
Definition tm := TM_from_str "1RB1RA_1LC0LE_1LD0LC_0RA1LE_0LB0RF_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0LF_1LD0LC_0RE1LF_1RB1RE_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM262.

Module TM263.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RD0LC_0RE0RC_0LB1RA_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RD_1RD0LC_0RE0RC_0LB1RF_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM263.

Module TM264.
Definition tm := TM_from_str "1RB1LD_1LC0RC_1RD0LC_0LE0RF_---1LA_1RB1RC".
Definition tm' := TM_from_str "1RB1RC_1LC0RC_1RD0LC_0LE0RA_---1LF_1RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM264.

Module TM265.
Definition tm := TM_from_str "1RB0LA_1LC1RE_1LD1LB_1RB---_0RF0RE_1LF0LA".
Definition tm' := TM_from_str "1RB---_1LC1RD_1LA1LB_0RE0RD_1LE0LF_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 1%N 1%N. Qed.
End TM265.

Module TM266.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LD1LB_1RB1RD_0LA1RE_---0LB".
Definition tm' := TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM266.

Module TM267.
Definition tm := TM_from_str "1RB0LB_1LC0RD_1LD1LB_1RB0RE_---1RF_1LA0RA".
Definition tm' := TM_from_str "1RB0RD_1LC0RA_1LA1LB_---1RE_1LF0RF_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 1%N 1%N. Qed.
End TM267.

Module TM268.
Definition tm := TM_from_str "1RB1RC_1LC0RA_1LD1LB_1RB1LE_0LB0LF_1LA---".
Definition tm' := TM_from_str "1RB1LE_1LC0RD_1LA1LB_1RB1RC_0LB0LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM268.

Module TM269.
Definition tm := TM_from_str "1RB1LE_1LC1RC_1LD0RB_---1LA_1RB0LF_0RF0LB".
Definition tm' := TM_from_str "1RB0LF_1LC1RC_1LD0RB_---1LE_1RB1LA_0RF0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM269.

Module TM270.
Definition tm := TM_from_str "1RB---_1LC0LD_1RB0LB_1LB0RE_1RD1RF_0RD1RA".
Definition tm' := TM_from_str "1RB0LB_1LA0LC_1LB0RD_1RC1RE_0RC1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBACDE") 1%N 1%N. Qed.
End TM270.

Module TM271.
Definition tm := TM_from_str "1RB0RE_1LC0RF_0LD0LB_1RE0LD_1RA---_1RB1RE".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_0LD0LB_1RE0LD_1RF---_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM271.

Module TM272.
Definition tm := TM_from_str "1RB0RE_1LC0RF_0LD0LB_1RE0LD_1RA---_1RB0RC".
Definition tm' := TM_from_str "1RB0RC_1LC0RA_0LD0LB_1RE0LD_1RF---_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM272.

Module TM273.
Definition tm := TM_from_str "1RB1LF_1LC0RF_0RD0LB_1RB1LE_1LA---_0LD0RD".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_0RA0LB_1LE---_1RB1LF_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM273.

Module TM274.
Definition tm := TM_from_str "1RB0RB_1LC0RA_1LD0LB_0LE0LF_1RE1RC_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LA_1RE1RC_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM274.

Module TM275.
Definition tm := TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LC_1RA1LA_1RB0RD".
Definition tm' := TM_from_str "1RB0RD_1LC0RA_1LD0LB_0LE0LC_1RF1LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM275.

Module TM276.
Definition tm := TM_from_str "1RB0RD_1LC0RA_1LD0LB_0LE0LC_1RA1LF_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LC_1RF1LA_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM276.

Module TM277.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RB1LF_1RA0LD_0LC---".
Definition tm' := TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RE0LA_1RB0RE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM277.

Module TM278.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LD0LB_1RB1LE_0LA0RA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1LC0RD_1LA0LB_0LE0RE_1RB1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM278.

Module TM279.
Definition tm := TM_from_str "1RB0LF_1LC0RE_1LD0LB_1RB1LE_0LA0RA_0RB---".
Definition tm' := TM_from_str "1RB1LD_1LC0RD_1LA0LB_0LE0RE_1RB0LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM279.

Module TM280.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RB1LF_1RA0LA_0LC---".
Definition tm' := TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RE0LE_1RB0RE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM280.

Module TM281.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA0LC_1RB0LF_---1LE".
Definition tm' := TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LE0LC_1RB1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM281.

Module TM282.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LD0LB_0RA1LF_1RB0RC_0LC---".
Definition tm' := TM_from_str "1RB0RC_1LC0RE_1LD0LB_0RE1LF_1RB1RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM282.

Module TM283.
Definition tm := TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_1RD---_1RB0LA".
Definition tm' := TM_from_str "1RB0LF_1LC0LA_1RD0LB_1RF1RE_1RD---_1RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM283.

Module TM284.
Definition tm := TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RB1RE_0RA0RC_1RD---".
Definition tm' := TM_from_str "1RB1RD_1LC1LD_1RA0LB_0RE0RC_1RB1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM284.

Module TM285.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1RD0LB_1RB1LE_0LA0RA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1LC0RD_1RA0LB_0LE0RE_1RB1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM285.

Module TM286.
Definition tm := TM_from_str "1RB0LA_1LC0LA_1RD0LB_1RB0RE_0RC1RF_1RD---".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_0RC1RF_1RB0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 1%N. Qed.
End TM286.

Module TM287.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1RD0LB_1LA0LD_1RC0RF_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0LD_1RB0RE_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM287.

Module TM288.
Definition tm := TM_from_str "1RB1RF_1LC0LE_1RD0LB_0RE0RC_0LA0RA_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0LE_1RD0LB_0RE0RC_0LF0RF_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM288.

Module TM289.
Definition tm := TM_from_str "1RB1RF_1LC1LE_1RD0LB_---0RA_1LC0LF_1RB0RC".
Definition tm' := TM_from_str "1RB0RC_1LC1LF_1RD0LB_---0RE_1RB1RA_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM289.

Module TM290.
Definition tm := TM_from_str "1RB1RF_1LC1LE_1RD0LB_---0RA_1LB0RA_1RB0RC".
Definition tm' := TM_from_str "1RB0RC_1LC1LF_1RD0LB_---0RE_1RB1RA_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM290.

Module TM291.
Definition tm := TM_from_str "1RB1RE_1LC0LE_1RD0LB_1RB0RA_1RF0RC_1LE---".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB1RE_1RF0RC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM291.

Module TM292.
Definition tm := TM_from_str "1RB1RE_1LC0LE_1RD0LB_1RB0RA_0RF0RC_0LB---".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB1RE_0RF0RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM292.

Module TM293.
Definition tm := TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RB0RA_1LB0RC_---1LC".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB1RF_1LB0RC_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM293.

Module TM294.
Definition tm := TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RB0RA_1LB0RC_---1RB".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB1RF_1LB0RC_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM294.

Module TM295.
Definition tm := TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RB0RA_1LB0RC_---0LD".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB0RF_1LB0RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM295.

Module TM296.
Definition tm := TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RB0RA_1LB0RC_---1LC".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB0RF_1LB0RC_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM296.

Module TM297.
Definition tm := TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RB0RA_1LB0RC_---0LC".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB0RF_1LB0RC_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM297.

Module TM298.
Definition tm := TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RB0RA_1LB0RC_---0LA".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB0RF_1LB0RC_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM298.

Module TM299.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0LB_1RD0LB_0RE0LE_1RB0RF_1RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM299.

Module TM300.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_1RB---".
Definition tm' := TM_from_str "1RB---_1LC0LB_1RD0LB_0RE0LE_1RB0RF_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM300.

Module TM301.
Definition tm := TM_from_str "1RB1LA_1LC1LD_1RE1RA_1RF0LB_---0RC_1RB1RD".
Definition tm' := TM_from_str "1RB1RE_1LC1LE_1RF1RD_1RB1LD_1RA0LB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM301.

Module TM302.
Definition tm := TM_from_str "1RB1LD_1LC0RF_---1RA_1LB0LE_1LA0LF_1RB1RF".
Definition tm' := TM_from_str "1RB1RA_1LC0RA_---1RD_1RB1LE_1LB0LF_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM302.

Module TM303.
Definition tm := TM_from_str "1RB1LE_1LC0LB_1LD1LA_0RA1RF_1RF---_1RB0RD".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1LE1LD_1RB1LF_0RD1RA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM303.

Module TM304.
Definition tm := TM_from_str "1RB0LE_1LC0LB_1LD1LA_0RA1RF_1RC---_1RB0RD".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1LE1LD_1RB0LF_0RD1RA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM304.

Module TM305.
Definition tm := TM_from_str "1RB---_1LC0LB_0LD1LA_1LE0RE_1RD0RF_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_1LC0LB_0LE1LD_1RB---_1LF0RF_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM305.

Module TM306.
Definition tm := TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_---0RE".
Definition tm' := TM_from_str "1RB0RF_1LC0RC_1RA1LD_1RB1LE_1LD0LE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM306.

Module TM307.
Definition tm := TM_from_str "1RB0LA_1LC0RD_---1LA_0RA1RE_1RF1RB_1RB1RC".
Definition tm' := TM_from_str "1RB1RC_1LC0RE_---1LD_1RB0LD_0RD1RF_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM307.

Module TM308.
Definition tm := TM_from_str "1RB0LE_1LC0RD_---1LA_1RB1RE_1LA1RF_1LC0RB".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_---1LD_1RB0LE_1LD1RF_1LC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM308.

Module TM309.
Definition tm := TM_from_str "1RB1LF_1LC0RD_1RB1LA_0RC0LE_1RC---_1LD0LC".
Definition tm' := TM_from_str "1RB1LC_1LA0RD_1RB1LF_0RA0LE_1RA---_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CBADEF") 1%N 1%N. Qed.
End TM309.

Module TM310.
Definition tm := TM_from_str "1RB1LF_1LC0RD_1RB1LA_0RC0LE_1RA---_1LD0LC".
Definition tm' := TM_from_str "1RB1LC_1LA0RD_1RB1LF_0RA0LE_1RC---_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CBADEF") 1%N 1%N. Qed.
End TM310.

Module TM311.
Definition tm := TM_from_str "1RB1LF_1LC0RD_---1LA_1RE1RD_1RB0RF_1LA0LB".
Definition tm' := TM_from_str "1RB0RF_1LC0RE_---1LD_1RB1LF_1RA1RE_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM311.

Module TM312.
Definition tm := TM_from_str "1RB1LE_1LC0RD_1RE1LA_0RF1RC_1RB0LA_---1RB".
Definition tm' := TM_from_str "1RB0LD_1LC0RE_1RA1LD_1RB1LA_0RF1RC_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM312.

Module TM313.
Definition tm := TM_from_str "1RB1LF_1LC1LD_1RD1LA_---0RE_1RB1RA_1LA0LB".
Definition tm' := TM_from_str "1RB1RD_1LC1LE_1RE1LD_1RB1LF_---0RA_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM313.

Module TM314.
Definition tm := TM_from_str "1RB0LB_1LC1RD_1LA0RA_1LF0RE_1RF---_1RB0RC".
Definition tm' := TM_from_str "1RB0RC_1LC1RE_1LD0RD_1RB0LB_1LA0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM314.

Module TM315.
Definition tm := TM_from_str "1RB1RC_1LC1LA_1LD0RA_1RB0LE_0LF---_0RB1LB".
Definition tm' := TM_from_str "1RB0LE_1LC1LD_1LA0RD_1RB1RC_0LF---_0RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM315.

Module TM316.
Definition tm := TM_from_str "1RB1RC_1LC1LE_1LD0RA_1RB0LB_1LF1RE_---1RC".
Definition tm' := TM_from_str "1RB0LB_1LC1LE_1LA0RD_1RB1RC_1LF1RE_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM316.

Module TM317.
Definition tm := TM_from_str "1RB0LD_1LC0RF_0LE0RA_1LB---_1LF0LA_1RB0RF".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LF0RD_1RB0LE_1LB---_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM317.

Module TM318.
Definition tm := TM_from_str "1RB0RD_1LC1LD_1LF0RA_1LE1RA_0LB1LE_1RB---".
Definition tm' := TM_from_str "1RB---_1LC1LE_1LA0RD_1RB0RE_1LF1RD_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM318.

Module TM319.
Definition tm := TM_from_str "1RB0RD_1LC1LD_1LF0RA_1LE1RA_0LB0RB_1RB---".
Definition tm' := TM_from_str "1RB---_1LC1LE_1LA0RD_1RB0RE_1LF1RD_0LB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM319.

Module TM320.
Definition tm := TM_from_str "1RB1LD_1LC1LE_1RE0RA_1LA0LB_---0RF_1RB1RA".
Definition tm' := TM_from_str "1RB1RD_1LC1LF_1RF0RD_1RB1LE_1LD0LB_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM320.

Module TM321.
Definition tm := TM_from_str "1RB1LD_1LC0RE_---0RA_1LA0LB_1RF1RE_1RB0RD".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_---0RD_1RB1LE_1LD0LB_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM321.

Module TM322.
Definition tm := TM_from_str "1RB1RD_1LC---_0LF0RA_0RE1RC_1LC1LE_1RB0LE".
Definition tm' := TM_from_str "1RB0LF_1LC---_0LA0RD_1RB1RE_0RF1RC_1LC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM322.

Module TM323.
Definition tm := TM_from_str "1RB1RD_1LC---_0LF0RA_0RE1RC_1LC1LB_1RB0LE".
Definition tm' := TM_from_str "1RB0LF_1LC---_0LA0RD_1RB1RE_0RF1RC_1LC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM323.

Module TM324.
Definition tm := TM_from_str "1RB1RD_1LC1LF_0LE0RA_0RB1RC_1RB0LB_1LC---".
Definition tm' := TM_from_str "1RB0LB_1LC1LF_0LA0RD_1RB1RE_0RB1RC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM324.

Module TM325.
Definition tm := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LD_1RD0RF_1LB1LE_0LB0RE_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM325.

Module TM326.
Definition tm := TM_from_str "1RB1LE_1RC0LA_1RD0RA_1LB1RF_0LE0LD_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LE_1RD0RE_1LB1RA_1RB1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM326.

Module TM327.
Definition tm := TM_from_str "1RB0LD_1RC0LA_1RD1RF_1LB0LE_1LB0RF_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1RB0LD_1LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM327.

Module TM328.
Definition tm := TM_from_str "1RB0LD_1RC0LA_1RD1RF_1LB0LE_1LB0RA_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1RB0LD_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM328.

Module TM329.
Definition tm := TM_from_str "1RB1LF_1RC1RF_1RD1LC_1LD0LE_---1LA_1RB0RC".
Definition tm' := TM_from_str "1RB0RC_1RC1RA_1RD1LC_1LD0LE_---1LF_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM329.

Module TM330.
Definition tm := TM_from_str "1RB1LD_1RC0LA_1RD0RB_0LE1LA_1RB1LF_---0LB".
Definition tm' := TM_from_str "1RB1LE_1RC0LF_1RD0RB_0LA1LF_---0LB_1RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM330.

Module TM331.
Definition tm := TM_from_str "1RB0LA_1RC0LA_1RD0RD_0LE0RF_1RB1LE_---0RC".
Definition tm' := TM_from_str "1RB1LA_1RC0LE_1RD0RD_0LA0RF_1RB0LE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM331.

Module TM332.
Definition tm := TM_from_str "1RB---_1RC1RA_1RD0RE_1LE0LF_1RB0LD_1RD0LC".
Definition tm' := TM_from_str "1RB0LD_1RC1RF_1RD0RA_1LA0LE_1RD0LC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM332.

Module TM333.
Definition tm := TM_from_str "1RB0RF_1RC0RA_1RD1RA_1LE0LE_0RC0LD_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RF_1RD1RF_1LE0LE_0RC0LD_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM333.

Module TM334.
Definition tm := TM_from_str "1RB0LA_1RC1RB_1RD0RF_1LE0RC_1RA0LD_1RB---".
Definition tm' := TM_from_str "1RB---_1RC1RB_1RD0RA_1LE0RC_1RF0LD_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM334.

Module TM335.
Definition tm := TM_from_str "1RB0LE_1RC0RA_1RD1RF_1LE0RC_1LB1LA_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RF_1RD1RA_1LE0RC_1LB1LF_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM335.

Module TM336.
Definition tm := TM_from_str "1RB1LB_1RC0RC_1RD0LE_1LE0RF_1RB1LA_0RE---".
Definition tm' := TM_from_str "1RB1LE_1RC0RC_1RD0LA_1LA0RF_1RB1LB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM336.

Module TM337.
Definition tm := TM_from_str "1RB0RF_1RC0LD_1LD0RE_1LB0LB_1RA0RE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LD_1LD0RE_1LB0LB_1RF0RE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM337.

Module TM338.
Definition tm := TM_from_str "1RB1LC_1RC1LE_1LD0RF_---1LB_0LA0LE_1RB1RC".
Definition tm' := TM_from_str "1RB1RC_1RC1LE_1LD0RA_---1LB_0LF0LE_1RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM338.

Module TM339.
Definition tm := TM_from_str "1RB1RF_1RC0RD_1LD0RE_1LB0LC_1LD1RA_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RD_1LD0RE_1LB0LC_1LD1RF_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM339.

Module TM340.
Definition tm := TM_from_str "1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0RB_1RE0LC_1RF0LE_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM340.

Module TM341.
Definition tm := TM_from_str "1RB0RF_1RC0RF_1LD0RB_0LE0LC_0LA0LC_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RA_1LD0RB_0LE0LC_0LF0LC_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM341.

Module TM342.
Definition tm := TM_from_str "1RB0RA_1RC0RF_1LD0RB_0LE0LC_0LA0LC_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RA_1LD0RB_0LE0LC_0LF0LC_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM342.

Module TM343.
Definition tm := TM_from_str "1RB1RF_1RC0RE_1LD0RB_1LB0LC_1RA0LD_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0RB_1LB0LC_1RF0LD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM343.

Module TM344.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LD1LF_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RB_1LD0RE_0LE0LC_1RB1LF_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM344.

Module TM345.
Definition tm := TM_from_str "1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RB0RC_---0LD".
Definition tm' := TM_from_str "1RB0RC_1RC0RF_1LD1RE_1LB1LD_1RB1RA_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM345.

Module TM346.
Definition tm := TM_from_str "1RB0LE_1RC0RF_1LD---_1RA1LD_1LA1LE_1RB0RD".
Definition tm' := TM_from_str "1RB0RD_1RC0RA_1LD---_1RE1LD_1RB0LF_1LE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 1%N 1%N. Qed.
End TM346.

Module TM347.
Definition tm := TM_from_str "1RB0RA_1RC0LC_1LD1LF_---0LE_1RB0LF_0LB1RA".
Definition tm' := TM_from_str "1RB0LE_1RC0LC_1LD1LE_---0LA_0LB1RF_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM347.

Module TM348.
Definition tm := TM_from_str "1RB0RD_1RC0RF_1LD0RB_---0LE_1LA0RE_1RB0LC".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_1LD0RB_---0LE_1LF0RE_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM348.

Module TM349.
Definition tm := TM_from_str "1RB0RD_1RC1RF_1LD0RD_1RC0LE_1LA1LD_1RB---".
Definition tm' := TM_from_str "1RB---_1RC1RA_1LD0RD_1RC0LE_1LF1LD_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM349.

Module TM350.
Definition tm := TM_from_str "1RB---_1RC0LF_1LD0RF_1RF0LE_1RB0LD_0RE1RA".
Definition tm' := TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RE0LA_0RA1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM350.

Module TM351.
Definition tm := TM_from_str "1RB1RF_1RC0RA_1LD0RE_1LE0LE_1RB0LD_1RC---".
Definition tm' := TM_from_str "1RB0LD_1RC0RE_1LD0RA_1LA0LA_1RB1RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM351.

Module TM352.
Definition tm := TM_from_str "1RB0RF_1RC0RA_1LD0RE_1LE0LE_1RB0LD_0LE---".
Definition tm' := TM_from_str "1RB0LD_1RC0RE_1LD0RA_1LA0LA_1RB0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM352.

Module TM353.
Definition tm := TM_from_str "1RB0RF_1RC0RA_1LD0RE_1LE0LE_1RB0LD_0LA---".
Definition tm' := TM_from_str "1RB0LD_1RC0RE_1LD0RA_1LA0LA_1RB0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM353.

Module TM354.
Definition tm := TM_from_str "1RB1RF_1RC0LA_1LD0RA_1LB0LE_1RB0LD_0RB---".
Definition tm' := TM_from_str "1RB0LD_1RC0LE_1LD0RE_1LB0LA_1RB1RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM354.

Module TM355.
Definition tm := TM_from_str "1RB1LA_1RC0RE_1LD1LF_1RA0LE_1RB0LC_---0RB".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_1LD1LF_1RE0LA_1RB1LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM355.

Module TM356.
Definition tm := TM_from_str "1RB1LA_1RC0RE_1LD1LF_1LA0LE_1RB0LC_---0RB".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_1LD1LF_1LE0LA_1RB1LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM356.

Module TM357.
Definition tm := TM_from_str "1RB---_1RC0RF_1LD1RF_1LD1LE_1RB0LE_0RA0RD".
Definition tm' := TM_from_str "1RB0LA_1RC0RE_1LD1RE_1LD1LA_0RF0RD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM357.

Module TM358.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD1RB_---1LE_1RB1LA_0LE1LC".
Definition tm' := TM_from_str "1RB1LE_1RC0RE_1LD1RB_---1LA_1RB0LF_0LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM358.

Module TM359.
Definition tm := TM_from_str "1RB0RC_1RC1LF_0RD0RA_1LE1RF_1RB1LD_---0LE".
Definition tm' := TM_from_str "1RB1LD_1RC1LE_0RD0RF_1LA1RE_---0LA_1RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 1%N 1%N. Qed.
End TM359.

Module TM360.
Definition tm := TM_from_str "1RB0LE_1RC0LA_0RD---_1LE0RE_0LB0LF_1RB0RD".
Definition tm' := TM_from_str "1RB0RD_1RC0LF_0RD---_1LE0RE_0LB0LA_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM360.

Module TM361.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LE_0RD0LD_1RE0RF_1LB0LE_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM361.

Module TM362.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LE_0RD0LD_1RE0RF_1LB0LE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM362.

Module TM363.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE0RA_1LB0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LE_0RD0LF_1RE0RF_1LB0LE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM363.

Module TM364.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0RB_1RE1RA_1LB0LC_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LE_0RD0RB_1RE1RF_1LB0LC_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM364.

Module TM365.
Definition tm := TM_from_str "1RB0LE_1RC1RF_0RD0LF_1RE---_1LA1LE_1RB0RA".
Definition tm' := TM_from_str "1RB0RF_1RC1RA_0RD0LA_1RE---_1LF1LE_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM365.

Module TM366.
Definition tm := TM_from_str "1RB1LD_1RC0RE_0LD---_1LA0LB_1RD0RF_1RB1RA".
Definition tm' := TM_from_str "1RB1RF_1RC0RE_0LD---_1LF0LB_1RD0RA_1RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM366.

Module TM367.
Definition tm := TM_from_str "1RB---_1RC0RE_0LD1RF_0LE1LD_1RA0LE_1RB0RC".
Definition tm' := TM_from_str "1RB0RC_1RC0RE_0LD1RA_0LE1LD_1RF0LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM367.

Module TM368.
Definition tm := TM_from_str "1RB1RD_1RC0RB_0LD0RA_1LE1RD_0LF0LC_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RB_0LD0RF_1LE1RD_0LA0LC_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM368.

Module TM369.
Definition tm := TM_from_str "1RB1RC_1RC0RB_0LD0RA_1LE1RD_0LF0LC_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RB_0LD0RF_1LE1RD_0LA0LC_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM369.

Module TM370.
Definition tm := TM_from_str "1RB0RF_1RC0RD_0LD0LE_0RA0LE_1LC1LE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RD_0LD0LE_0RF0LE_1LC1LE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM370.

Module TM371.
Definition tm := TM_from_str "1RB0LF_1RC0RF_0LD1RA_0RA1LE_---1LA_1RB1LD".
Definition tm' := TM_from_str "1RB1LD_1RC0RA_0LD1RF_0RF1LE_---1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM371.

Module TM372.
Definition tm := TM_from_str "1RB0LF_1RC0RA_0LD1RA_1LF1LE_---1LA_1RB1LD".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LA1LE_---1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM372.

Module TM373.
Definition tm := TM_from_str "1RB0LF_1RC0RA_0LD1RA_1RD1LE_---1LA_1RB1LD".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_0LD1RF_1RD1LE_---1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM373.

Module TM374.
Definition tm := TM_from_str "1RB0LF_1RC0RA_0LD1RA_1LA1LE_---1LA_1RB1LD".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LF1LE_---1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM374.

Module TM375.
Definition tm := TM_from_str "1RB0LF_1RC0RA_0LD1RA_0RA1LE_---1LA_1RB1LD".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_0LD1RF_0RF1LE_---1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM375.

Module TM376.
Definition tm := TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LF1LE_---0RA_1RB0LA".
Definition tm' := TM_from_str "1RB0LF_1RC0RA_0LD1RA_1LA1LE_---0RF_1RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM376.

Module TM377.
Definition tm := TM_from_str "1RB1RF_1RC0RA_1LC0LD_1RE0LE_1RD1LB_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RF_1LC0LD_1RE0LE_1RD1LB_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM377.

Module TM378.
Definition tm := TM_from_str "1RB1RF_1RC0RA_1LC0LD_1RD0LE_1RD1LB_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RF_1LC0LD_1RD0LE_1RD1LB_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM378.

Module TM379.
Definition tm := TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE0LC_1RB0LA_1RE---".
Definition tm' := TM_from_str "1RB0LE_1RC0LD_1LB0RE_0LA0LC_1RB0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM379.

Module TM380.
Definition tm := TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE0LC_1RB0LA_1RA---".
Definition tm' := TM_from_str "1RB0LE_1RC0LD_1LB0RE_0LA0LC_1RB0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 1%N. Qed.
End TM380.

Module TM381.
Definition tm := TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LF1LB_0RA---_1RB0RB".
Definition tm' := TM_from_str "1RB0RB_1RC0LD_1LB0RE_1LA1LB_0RF---_1RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 1%N. Qed.
End TM381.

Module TM382.
Definition tm := TM_from_str "1RB0LC_1RC1RD_1LA1LD_0RE0RA_1RC1RF_1RB---".
Definition tm' := TM_from_str "1RB---_1RC1RE_1LD1LE_1RB0LC_0RF0RD_1RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM382.

Module TM383.
Definition tm := TM_from_str "1RB0LC_1RC0RE_1LA1LD_0LC1RA_0RA1RF_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RF_1LD1LE_1RB0LC_0LC1RD_0RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM383.

Module TM384.
Definition tm := TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_1LC---".
Definition tm' := TM_from_str "1RB1LF_1RC0RD_1LD0LE_1RB0LC_1LA0RB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM384.

Module TM385.
Definition tm := TM_from_str "1RB0LC_1RC0RE_1LA0LD_1RC0LD_0RA1RF_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RF_1LD0LE_1RB0LC_1RC0LE_0RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM385.

Module TM386.
Definition tm := TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RE_1RB1RF_0RC---".
Definition tm' := TM_from_str "1RB1RF_1RC1RA_1LD0LE_1RB0LC_0RB0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM386.

Module TM387.
Definition tm := TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_0RC---".
Definition tm' := TM_from_str "1RB1RF_1RC1RA_1LD0LE_1RB0LC_0RB0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM387.

Module TM388.
Definition tm := TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RF_0RA0RE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0LC_1RB0LC_1RF0RA_0RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM388.

Module TM389.
Definition tm := TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RC_1RF0RC_1RB---".
Definition tm' := TM_from_str "1RB---_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM389.

Module TM390.
Definition tm := TM_from_str "1RB0LD_1RC0RC_1LA0RF_0RB0LE_0LB0LE_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0RC_1LD0RA_1RB0LE_0RB0LF_0LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM390.

Module TM391.
Definition tm := TM_from_str "1RB0LD_1RC---_1LA1RF_1LE1LD_0LA0RE_1RB1RE".
Definition tm' := TM_from_str "1RB1RF_1RC---_1LD1RA_1RB0LE_1LF1LE_0LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM391.

Module TM392.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA1RC_1RB1LD_1RF0RC_---1RA".
Definition tm' := TM_from_str "1RB1LA_1RC1RE_1LD1RC_1RB0LA_1RF0RC_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM392.

Module TM393.
Definition tm := TM_from_str "1RB0LD_1RC1RA_1LA0RE_1LB1LC_1RB1RF_1LA---".
Definition tm' := TM_from_str "1RB1RF_1RC1RD_1LD0RA_1RB0LE_1LB1LC_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM393.

Module TM394.
Definition tm := TM_from_str "1RB0LD_1RC1RA_1LA0RE_1LB1LC_1RB0RF_0LB---".
Definition tm' := TM_from_str "1RB0RF_1RC1RD_1LD0RA_1RB0LE_1LB1LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM394.

Module TM395.
Definition tm := TM_from_str "1RB0LD_1RC1RA_1LA0RE_0LC1LC_0RF0LC_1RB---".
Definition tm' := TM_from_str "1RB---_1RC1RD_1LD0RF_1RB0LE_0LC1LC_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM395.

Module TM396.
Definition tm := TM_from_str "1RB0LD_1RC0RE_1LA0LF_---0LC_1LB0RF_1RB1RA".
Definition tm' := TM_from_str "1RB1RD_1RC0RF_1LD0LA_1RB0LE_---0LC_1LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM396.

Module TM397.
Definition tm := TM_from_str "1RB0LD_1RC1RA_1LA0RE_1LB0LC_1LD0RF_1RB---".
Definition tm' := TM_from_str "1RB---_1RC1RD_1LD0RF_1RB0LE_1LB0LC_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM397.

Module TM398.
Definition tm := TM_from_str "1RB0LD_1RC0RA_1LA0LE_1LF0LC_1RB1RE_---0LB".
Definition tm' := TM_from_str "1RB1RA_1RC0RD_1LD0LA_1RB0LE_1LF0LC_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM398.

Module TM399.
Definition tm := TM_from_str "1RB0LD_1RC0RA_1LA0LE_1LF0LC_1RB1RA_---0LB".
Definition tm' := TM_from_str "1RB1RD_1RC0RD_1LD0LA_1RB0LE_1LF0LC_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM399.

Module TM400.
Definition tm := TM_from_str "1RB1LD_1RC0LC_1LA0RE_1LB0LB_1RB1RF_---0RA".
Definition tm' := TM_from_str "1RB1RF_1RC0LC_1LD0RA_1RB1LE_1LB0LB_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM400.

Module TM401.
Definition tm := TM_from_str "1RB1LA_1RC1RC_0LA1RD_1RB0RE_0RF0LC_0RB---".
Definition tm' := TM_from_str "1RB0RE_1RC1RC_0LD1RA_1RB1LD_0RF0LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM401.

Module TM402.
Definition tm := TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE---_1RB1RF_1LB1RE".
Definition tm' := TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA---_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM402.

Module TM403.
Definition tm := TM_from_str "1RB1LC_1RC0RD_0LA1RD_1RB0RE_1LC1RF_---0RC".
Definition tm' := TM_from_str "1RB0RE_1RC0RA_0LD1RA_1RB1LC_1LC1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 1%N 1%N. Qed.
End TM403.

Module TM404.
Definition tm := TM_from_str "1RB0LD_1RC0RC_0LA1RE_---1LC_1RB1RF_1LA0RB".
Definition tm' := TM_from_str "1RB1RF_1RC0RC_0LD1RA_1RB0LE_---1LC_1LD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 1%N 1%N. Qed.
End TM404.

Module TM405.
Definition tm := TM_from_str "1RB1LD_1RC0LE_0LA0RA_0LF1LE_0LB0RB_1RB---".
Definition tm' := TM_from_str "1RB---_1RC0LF_0LD0RD_1RB1LE_0LA1LF_0LB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 1%N 1%N. Qed.
End TM405.

Module TM406.
Definition tm := TM_from_str "1RB1LE_0LC0RB_0RA0RD_1LC---_0LF0LD_1LA0RD".
Definition tm' := TM_from_str "1LB---_0RC0RA_1RF1LD_0LE0LA_1LC0RA_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFBADE") 3%N 0%N. Qed.
End TM406.

Module TM407.
Definition tm := TM_from_str "1RB1LE_0LC0RB_0RA0RD_1LC---_0LF0LD_1LA1RB".
Definition tm' := TM_from_str "1LB---_0RC0RA_1RF1LD_0LE0LA_1LC1RF_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFBADE") 3%N 0%N. Qed.
End TM407.

Module TM408.
Definition tm := TM_from_str "1RB1LE_0LC0LD_1LD0RD_1RC0RA_0LF---_1LB0LA".
Definition tm' := TM_from_str "1RB0RC_1LA0RA_1RF1LD_0LE---_1LF0LC_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFBADE") 3%N 0%N. Qed.
End TM408.

Module TM409.
Definition tm := TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0RF---_1RA1LB".
Definition tm' := TM_from_str "1LB0RE_0RC---_1RF1LD_0LE0LA_1LC0RA_1RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 3%N 0%N. Qed.
End TM409.

Module TM410.
Definition tm := TM_from_str "1RB1LF_0LC1LC_1RE0RD_1LE1RA_0RA---_1LA0LB".
Definition tm' := TM_from_str "1LB1RC_0RC---_1RE1LD_1LC0LE_0LF1LF_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEFABD") 3%N 0%N. Qed.
End TM410.

Module TM411.
Definition tm := TM_from_str "1RB1LA_0LC1RF_1LA0RD_1RE0LB_0LB---_0RB0RC".
Definition tm' := TM_from_str "1RB0LC_0LC---_0LE1RD_0RC0RE_1LF0RA_1RC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCEABD") 3%N 0%N. Qed.
End TM411.

Module TM412.
Definition tm := TM_from_str "1RB---_0LC1RF_1LC0LD_1LE1LF_1RD1LA_1LD0RB".
Definition tm' := TM_from_str "1LB1LC_1RA1LF_1LA0RD_0LE1RC_1LE0LA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 3%N 0%N. Qed.
End TM412.

Module TM413.
Definition tm := TM_from_str "1RB---_0LC1RF_1LC0LD_1LE1LF_0RB1LA_1LD0RB".
Definition tm' := TM_from_str "1LB1LD_0RC1LF_0LE1RD_1LA0RC_1LE0LA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCEABD") 3%N 0%N. Qed.
End TM413.

Module TM414.
Definition tm := TM_from_str "1RB0RB_0LC0RA_1RD0LD_1RE0LC_1LD1RF_1LB---".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1RA0LA_1LE---_0LC0RF_1RE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FECABD") 3%N 0%N. Qed.
End TM414.

Module TM415.
Definition tm := TM_from_str "1RB1RD_0LC0RA_1RD0LD_1RE0LC_1LD0RF_0RB---".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1RA0LA_0RE---_0LC0RF_1RE1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FECABD") 3%N 0%N. Qed.
End TM415.

Module TM416.
Definition tm := TM_from_str "1RB0RB_0LC0RA_1RD0LD_1RE0LC_1LD0RF_0RB---".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1RA0LA_0RE---_0LC0RF_1RE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FECABD") 3%N 0%N. Qed.
End TM416.

Module TM417.
Definition tm := TM_from_str "1RB1RD_0LC0RA_1RA1LC_1RA0RE_1RF0LB_0LB---".
Definition tm' := TM_from_str "1RB0LC_0LC---_0LE0RD_1RC1RF_1RD1LE_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFAB") 0%N 3%N. Qed.
End TM417.

Module TM418.
Definition tm := TM_from_str "1RB0RE_0LC0RA_0LD1LC_1LA0LA_1RF1RF_0LB---".
Definition tm' := TM_from_str "1RB1RB_0LC---_0LE0RD_1RC0RA_0LF1LE_1LD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFAB") 0%N 3%N. Qed.
End TM418.

Module TM419.
Definition tm := TM_from_str "1RB0LD_0RC0RB_1RD0LA_1LA0LE_0LA1LF_1LB---".
Definition tm' := TM_from_str "1LB---_0RC0RB_1RE0LD_1RB0LE_1LD0LF_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM419.

Module TM420.
Definition tm := TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LA1RE_---0RF_1LB1RF".
Definition tm' := TM_from_str "1LB1RA_0RC1LC_1RE0LD_1RB1LD_1LD1RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM420.

Module TM421.
Definition tm := TM_from_str "1RB1LC_0RC1LE_1RD0LA_1LB1RC_1LA0LF_---1LD".
Definition tm' := TM_from_str "1LB1RC_0RC1LE_1RA0LD_1RB1LC_1LD0LF_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 0%N 3%N. Qed.
End TM421.

Module TM422.
Definition tm := TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LB0RA_0LF1LC_---1LD".
Definition tm' := TM_from_str "1LB0RD_0RC0LE_1RA0LD_1RB1LD_0LF1LC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 0%N 3%N. Qed.
End TM422.

Module TM423.
Definition tm := TM_from_str "1RB---_0RC0LE_1RD0RA_1LB1RF_0LD1LF_1RC0RB".
Definition tm' := TM_from_str "1LB1RF_0RC0LE_1RA0RD_1RB---_0LA1LF_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 0%N 3%N. Qed.
End TM423.

Module TM424.
Definition tm := TM_from_str "1RB---_0RC0LE_1RD0RA_1LB1RC_0RC1LF_0LC0LB".
Definition tm' := TM_from_str "1LB1RC_0RC0LE_1RA0RD_1RB---_0RC1LF_0LC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 0%N 3%N. Qed.
End TM424.

Module TM425.
Definition tm := TM_from_str "1RB0LF_0RC0LC_1RD0LA_1LB1RE_1LB0RE_---0LC".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1RE0LD_1RB0LF_1LB1RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM425.

Module TM426.
Definition tm := TM_from_str "1RB0LF_0RC0LC_1RD0LA_0LD1RE_1LB0RE_---0LC".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1RE0LD_1RB0LF_0LE1RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM426.

Module TM427.
Definition tm := TM_from_str "1RB---_0RC0LF_1RD0LA_0RE0RF_1RF1RC_1LB0LB".
Definition tm' := TM_from_str "1LB0LB_0RC0LA_1RE0LD_1RB---_0RF0RA_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM427.

Module TM428.
Definition tm := TM_from_str "1RB---_0RC0LF_1RD0LA_0RE0RB_1RF1RC_1LB0LF".
Definition tm' := TM_from_str "1LB0LA_0RC0LA_1RE0LD_1RB---_0RF0RB_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM428.

Module TM429.
Definition tm := TM_from_str "1RB---_0RC0LC_1RD0LA_1LE0LF_1LB1LF_0LD0RB".
Definition tm' := TM_from_str "1LB1LF_0RC0LC_1RE0LD_1RB---_1LA0LF_0LE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM429.

Module TM430.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD0LA_1LE1RB_0RC0LF_1LE0LF".
Definition tm' := TM_from_str "1LB0LA_0RC0LA_1RF0LD_1RE---_0RC0RD_1LB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECFBA") 0%N 3%N. Qed.
End TM430.

Module TM431.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD0LA_1LE1RB_1LF0LE_0RC0LE".
Definition tm' := TM_from_str "1LB0LA_0RC0LA_1RF0LD_1RE---_0RC0RD_1LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECFAB") 0%N 3%N. Qed.
End TM431.

Module TM432.
Definition tm := TM_from_str "1RB0LC_0RC---_1RD0LA_1LE1RF_1LF0LE_0RC0RA".
Definition tm' := TM_from_str "1LB0LA_0RC0RD_1RF0LD_1RE0LC_0RC---_1LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECFAB") 0%N 3%N. Qed.
End TM432.

Module TM433.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD1LE_1LE1RB_0RF0LE_0LD0LA".
Definition tm' := TM_from_str "1LB1RE_0RC0LB_0LA0LD_1RE---_0RF0RD_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 0%N 3%N. Qed.
End TM433.

Module TM434.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD0LA_1LE1RB_0RF0LE_0LD0LA".
Definition tm' := TM_from_str "1LB1RE_0RC0LB_0LA0LD_1RE---_0RF0RD_1RA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 0%N 3%N. Qed.
End TM434.

Module TM435.
Definition tm := TM_from_str "1RB---_0RC0LC_1RD0LA_1LE0LF_1LB1LD_1LD0RA".
Definition tm' := TM_from_str "1LB1LE_0RC0LC_1RE0LD_1RB---_1LA0LF_1LE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM435.

Module TM436.
Definition tm := TM_from_str "1RB0LE_0RC0RE_1RD0LA_1LE1RF_---0LC_1LB0RF".
Definition tm' := TM_from_str "1LB0RA_0RC0RF_1RE0LD_1RB0LF_1LF1RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM436.

Module TM437.
Definition tm := TM_from_str "1RB0LE_0RC0LC_1RD0LA_1LE1RF_---0LC_1LB0RF".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1RE0LD_1RB0LF_1LF1RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM437.

Module TM438.
Definition tm := TM_from_str "1RB0LC_0RC0LA_1RD0LA_1RE---_0LE1RF_1LB0RF".
Definition tm' := TM_from_str "1LB0RA_0RC0LD_1RE0LD_1RB0LC_1RF---_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM438.

Module TM439.
Definition tm := TM_from_str "1RB0LC_0RC1RE_1RD0LA_1RE---_1LC1RF_1LB0RF".
Definition tm' := TM_from_str "1LB0RA_0RC1RF_1RE0LD_1RB0LC_1RF---_1LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM439.

Module TM440.
Definition tm := TM_from_str "1RB0LC_0RC0LA_1RD0LA_1RE---_1LC1RF_1LB0RF".
Definition tm' := TM_from_str "1LB0RA_0RC0LD_1RE0LD_1RB0LC_1RF---_1LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM440.

Module TM441.
Definition tm := TM_from_str "1RB0LC_0RC0LA_1RD0LA_1RE---_1LB1RF_1LB0RF".
Definition tm' := TM_from_str "1LB0RA_0RC0LD_1RE0LD_1RB0LC_1RF---_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM441.

Module TM442.
Definition tm := TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE---_1LB1LF_0RF0LC".
Definition tm' := TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB1RF_0LA---_0RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM442.

Module TM443.
Definition tm := TM_from_str "1RB1RB_0RC1RB_1LD0RA_0LE---_1LB1LF_0RF0LC".
Definition tm' := TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB1RB_0LA---_0RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM443.

Module TM444.
Definition tm := TM_from_str "1RB---_0RC1RE_1LD0RA_0LE0LD_1LB0RF_1RF1RC".
Definition tm' := TM_from_str "1LB0RF_0RC1RA_1LE0RD_1RB---_0LA0LE_1RF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM444.

Module TM445.
Definition tm := TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_0RB1RE".
Definition tm' := TM_from_str "1LB0LE_0RC1RA_0RE0LD_1RC---_1LF0RC_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFAB") 0%N 3%N. Qed.
End TM445.

Module TM446.
Definition tm := TM_from_str "1RB0LC_0RC1RE_0RD0LA_1LA---_1LC1RF_1LB0RF".
Definition tm' := TM_from_str "1LB0RA_0RC1RF_0RE0LD_1RB0LC_1LD---_1LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 0%N 3%N. Qed.
End TM446.

Module TM447.
Definition tm := TM_from_str "1RB0LB_0RC---_0RD0LE_0RE0LA_1LF0LA_1LC0LF".
Definition tm' := TM_from_str "1LB0LA_0RC0LF_0RF0LD_1RE0LE_0RB---_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 0%N 3%N. Qed.
End TM447.

Module TM448.
Definition tm := TM_from_str "1RB---_0RC0LD_0RD0RB_1LE0LA_0LF0RF_1LC0LB".
Definition tm' := TM_from_str "1LB0LE_0RC0RE_1LF0LD_1RE---_0RB0LC_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 0%N 3%N. Qed.
End TM448.

Module TM449.
Definition tm := TM_from_str "1RB0LD_0RC0RB_0RD0RA_1LE0LA_0LF---_1LC0LB".
Definition tm' := TM_from_str "1LB0LE_0RC0RD_1LF0LD_1RE0LC_0RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 0%N 3%N. Qed.
End TM449.

Module TM450.
Definition tm := TM_from_str "1RB0LE_0RC0RB_0LD1LE_1LD0LA_1LA1RF_1RC---".
Definition tm' := TM_from_str "1RB---_0LC1LF_1LC0LD_1RE0LF_0RB0RE_1LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 0%N 3%N. Qed.
End TM450.

Module TM451.
Definition tm := TM_from_str "1RB0LC_0RC---_0LD1RF_1LE0RA_1RC1LE_0RC0RD".
Definition tm' := TM_from_str "1RB1LA_0LC1RF_1LA0RD_1RE0LB_0RB---_0RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCAF") 0%N 3%N. Qed.
End TM451.

Module TM452.
Definition tm := TM_from_str "1RB1RA_0RC0RA_0LD0RA_1LE0LF_1LB0LC_1LE---".
Definition tm' := TM_from_str "1LB0LC_0RC0RD_0LE0RD_1RB1RD_1LA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM452.

Module TM453.
Definition tm := TM_from_str "1RB1RA_0RC0RA_0LD0RA_1LE0LF_1LB0LC_0RC---".
Definition tm' := TM_from_str "1LB0LC_0RC0RD_0LE0RD_1RB1RD_1LA0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 0%N 3%N. Qed.
End TM453.

Module TM454.
Definition tm := TM_from_str "1RB0RA_1LC0LE_1RA1LD_0LB0LA_1LF0RC_0RD---".
Definition tm' := TM_from_str "1LB0RF_0RC---_0LE0LD_1RE0RD_1LF0LA_1RD1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFCAB") 0%N 3%N. Qed.
End TM454.

Module TM455.
Definition tm := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_1RF0RA_0LE0LD".
Definition tm' := TM_from_str "1RB0RC_0LA0LF_1RD0RB_1LE0RA_1LC1LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 0%N 3%N. Qed.
End TM455.

Module TM456.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LE1LD_0LC---_0RB0LF_0RB0LA".
Definition tm' := TM_from_str "1LB1LE_0RC0LF_1LA0RD_1RC1RB_0LA---_0RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 0%N 3%N. Qed.
End TM456.

Module TM457.
Definition tm := TM_from_str "1RB0RA_1LC1RE_0LE1LD_1LC0LF_0RA0LA_1LE---".
Definition tm' := TM_from_str "1LB---_0RC0LC_1RD0RC_1LE1RB_0LB1LF_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 0%N 3%N. Qed.
End TM457.

Module TM458.
Definition tm := TM_from_str "1RB0RA_1LC1RE_1RB1LD_1LC0LF_0RA0LA_1LE---".
Definition tm' := TM_from_str "1LB---_0RC0LC_1RD0RC_1LE1RB_1RD1LF_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 0%N 3%N. Qed.
End TM458.

Module TM459.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1RE1LD_1RC0LD_0LB1RF_---1RD".
Definition tm' := TM_from_str "1RB1LE_0LC1RF_1LA0RD_1RC0RD_1RA0LE_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 0%N 3%N. Qed.
End TM459.

Module TM460.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1RE1LD_1RC0LD_0LA1RF_---1RD".
Definition tm' := TM_from_str "1RB1LE_0LC1RF_1RD0RC_1LA0RC_1RA0LE_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDAEBF") 0%N 3%N. Qed.
End TM460.

Module TM461.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1RE1LD_0LE1LA_0LB0RF_0RA---".
Definition tm' := TM_from_str "1RB1LE_0LC0RF_1LA0RD_1RC1LB_0LB1LD_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 0%N 3%N. Qed.
End TM461.

Module TM462.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1RB1LD_0LE---_0LB1LC_1RE0RC".
Definition tm' := TM_from_str "1RB0RE_0LC1LE_1LE0RD_1RC0RA_1RC1LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFBA") 0%N 3%N. Qed.
End TM462.

Module TM463.
Definition tm := TM_from_str "1RB---_1LC0LA_0LD0RD_1LE1LB_1RF0RF_0LB0RE".
Definition tm' := TM_from_str "1RB0RB_0LC0RA_1LE0LD_1RC---_0LF0RF_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFAB") 0%N 3%N. Qed.
End TM463.

Module TM464.
Definition tm := TM_from_str "1RB1RC_1LC0RA_0RB0LD_1LA1LE_1LA1LF_1LB---".
Definition tm' := TM_from_str "1LB0RC_0RA0LD_1RA1RB_1LC1LE_1LC1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 3%N. Qed.
End TM464.

Module TM465.
Definition tm := TM_from_str "1RB0LB_1LC0RE_0RD0LD_1RA0LA_0RF---_0LC1RF".
Definition tm' := TM_from_str "1LB0RE_0RC0LC_1RD0LD_1RA0LA_0RF---_0LB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 3%N. Qed.
End TM465.

Module TM466.
Definition tm := TM_from_str "1RB---_1LC0RC_1RE0LD_0LB1RD_0LF0LE_1RF0RA".
Definition tm' := TM_from_str "1RB0LF_0LC0LB_1RC0RD_1RE---_1LA0RA_0LE1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEAFBC") 0%N 3%N. Qed.
End TM466.

Module TM467.
Definition tm := TM_from_str "1RB---_1LC0RC_1RE0LD_0LB0RC_0LF0LE_1RF0RA".
Definition tm' := TM_from_str "1RB0LF_0LC0LB_1RC0RD_1RE---_1LA0RA_0LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEAFBC") 0%N 3%N. Qed.
End TM467.

Module TM468.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB1LE_1RD1LF_---0RA".
Definition tm' := TM_from_str "1RB1LF_0LC1LA_1LE0RD_1RC1RA_1LD0LB_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEBAF") 0%N 3%N. Qed.
End TM468.

Module TM469.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB1RF_1RD1LB_0LE---".
Definition tm' := TM_from_str "1RB1LC_0LC1RF_1LE0RD_1RC1RA_1LD0LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEBAF") 0%N 3%N. Qed.
End TM469.

Module TM470.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1RE0LD_1LB1LF_0LB0RC_1LB---".
Definition tm' := TM_from_str "1RB0LE_0LC0RA_1LA0RD_1RC1LB_1LC1LF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 0%N 3%N. Qed.
End TM470.

Module TM471.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1RE0LD_1LB1LF_0LB0RC_1LA---".
Definition tm' := TM_from_str "1RB0LE_0LC0RA_1LA0RD_1RC1LB_1LC1LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 0%N 3%N. Qed.
End TM471.

Module TM472.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1RE0LD_1LB1LF_0LB0RC_0LA---".
Definition tm' := TM_from_str "1RB0LE_0LC0RA_1LA0RD_1RC1LB_1LC1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 0%N 3%N. Qed.
End TM472.

Module TM473.
Definition tm := TM_from_str "1RB0RC_1LC0RF_1RE0LD_1LB0LD_0LE0RA_---0RD".
Definition tm' := TM_from_str "1RB0LE_0LB0RC_1RD0RA_1LA0RF_1LD0LE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDAEBF") 0%N 3%N. Qed.
End TM473.

Module TM474.
Definition tm := TM_from_str "1RB1RE_1LC1LE_0RD0LD_1LB0RA_1LB1RF_---1RC".
Definition tm' := TM_from_str "1LB1LE_0RC0LC_1LA0RD_1RA1RE_1LA1RF_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 3%N. Qed.
End TM474.

Module TM475.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_1LE---".
Definition tm' := TM_from_str "1LB---_0RC0LB_1LE0RD_1RC1RB_1LD0LF_1LC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFBA") 0%N 3%N. Qed.
End TM475.

Module TM476.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_1LE---".
Definition tm' := TM_from_str "1LB---_0RC0LB_1LE0RD_1RC1RB_1LD0LF_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFBA") 0%N 3%N. Qed.
End TM476.

Module TM477.
Definition tm := TM_from_str "1RB0RA_1LC1RA_0RA0LD_1LC0LE_---1LF_1RA0RC".
Definition tm' := TM_from_str "1LB1RC_0RC0LD_1RA0RC_1LB0LE_---1LF_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 3%N. Qed.
End TM477.

Module TM478.
Definition tm := TM_from_str "1RB0RA_1LC1RA_0RA0LD_1LC0LE_---0LF_1RC1LC".
Definition tm' := TM_from_str "1LB1RC_0RC0LD_1RA0RC_1LB0LE_---0LF_1RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 3%N. Qed.
End TM478.

Module TM479.
Definition tm := TM_from_str "1RB0RF_1LC0RA_0RB0LD_0LE---_1LF1RF_1LA0LB".
Definition tm' := TM_from_str "1LB0RC_0RA0LD_1RA0RF_0LE---_1LF1RF_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 3%N. Qed.
End TM479.

Module TM480.
Definition tm := TM_from_str "1RB0RF_1LC0RA_0RB0LD_0LE---_1LF1LC_1LA0LB".
Definition tm' := TM_from_str "1LB0RC_0RA0LD_1RA0RF_0LE---_1LF1LB_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 3%N. Qed.
End TM480.

Module TM481.
Definition tm := TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LE---_1LB0RA_1RD0RB".
Definition tm' := TM_from_str "1RB0RE_0LC---_1LE0RD_1RE1RA_1LF0RC_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBCA") 0%N 3%N. Qed.
End TM481.

Module TM482.
Definition tm := TM_from_str "1RB---_1LC1RB_0LF0LD_0LE0RF_0LB0RA_1RD0LA".
Definition tm' := TM_from_str "1RB0LD_0LC0RA_0LE0RD_1RE---_1LF1RE_0LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBCA") 0%N 3%N. Qed.
End TM482.

Module TM483.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1RE0LD_0RE0LB_0LB1RF_1RD---".
Definition tm' := TM_from_str "1RB0LE_0LC1RF_1LA0RD_1RC0RB_0RB0LC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 0%N 3%N. Qed.
End TM483.

Module TM484.
Definition tm := TM_from_str "1RB0RA_1LC0RF_0LE0LD_1LE---_1LF1LA_0RA0LC".
Definition tm' := TM_from_str "1LB1LC_0RC0LE_1RD0RC_1LE0RB_0LA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 0%N 3%N. Qed.
End TM484.

Module TM485.
Definition tm := TM_from_str "1RB1LC_1LC0RA_0LF0LD_1LE1RA_0RB1RC_---0LC".
Definition tm' := TM_from_str "1LB1RD_0RC1RE_1LE0RD_1RC1LE_0LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEABF") 0%N 3%N. Qed.
End TM485.

Module TM486.
Definition tm := TM_from_str "1RB1RF_1LC0RA_1RC0LD_1LE1LC_0RB0LA_1RE---".
Definition tm' := TM_from_str "1LB1LE_0RC0LD_1LE0RD_1RC1RF_1RE0LA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEABF") 0%N 3%N. Qed.
End TM486.

Module TM487.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1LF_0LB0LE_1RE---".
Definition tm' := TM_from_str "1RB---_0LC0LB_1LE0RD_1RC0RD_1LD0LF_1LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFBA") 0%N 3%N. Qed.
End TM487.

Module TM488.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_1RE---".
Definition tm' := TM_from_str "1RB---_0LC0LB_1LE0RD_1RC0RD_1LD0LF_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFBA") 0%N 3%N. Qed.
End TM488.

Module TM489.
Definition tm := TM_from_str "1RB1RA_1LC0RA_0LE0LD_1RE0LA_1RF---_0LB1LF".
Definition tm' := TM_from_str "1RB---_0LC1LB_1LE0RD_1RC1RD_0LA0LF_1RA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFAB") 0%N 3%N. Qed.
End TM489.

Module TM490.
Definition tm := TM_from_str "1RB0RD_1LC0RB_0RF0LD_1RE0LC_1RF---_1RB0LA".
Definition tm' := TM_from_str "1LB0RA_0RC0LE_1RA0LD_1RA0RE_1RF0LB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABEFC") 0%N 3%N. Qed.
End TM490.

Module TM491.
Definition tm := TM_from_str "1RB0LA_1LC---_0RD1RC_0RE0RA_0RF0LF_1LF0LA".
Definition tm' := TM_from_str "1LB---_0RC1RB_0RE0RD_1RA0LD_0RF0LF_1LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 3%N. Qed.
End TM491.

Module TM492.
Definition tm := TM_from_str "1RB1RE_1LC1LB_1LD1RC_0RE0LB_0RF0RA_---0RB".
Definition tm' := TM_from_str "1LB1RA_0RC0LE_0RF0RD_1RE1RC_1LA1LE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 3%N. Qed.
End TM492.

Module TM493.
Definition tm := TM_from_str "1RB---_1LC0LA_0LD1LC_1LE1LB_1RF0RF_0LB0RE".
Definition tm' := TM_from_str "1RB0RB_0LC0RA_1LE0LD_1RC---_0LF1LE_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFAB") 0%N 3%N. Qed.
End TM493.

Module TM494.
Definition tm := TM_from_str "1RB1LF_1LC0RF_1LD1LC_0RE0LC_---0RA_1RE0LB".
Definition tm' := TM_from_str "1LB1LA_0RC0LA_---0RD_1RE1LF_1LA0RF_1RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 3%N. Qed.
End TM494.

Module TM495.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1LD0LC_1LE1LA_0RA0LF_0LD---".
Definition tm' := TM_from_str "1LB1LC_0RC0LF_1RD0RC_1LE0RB_1LA0LE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 3%N. Qed.
End TM495.

Module TM496.
Definition tm := TM_from_str "1RB0RA_1LC1RD_1LD0LC_0RA0RE_---1RF_1RF1RA".
Definition tm' := TM_from_str "1LB0LA_0RC0RE_1RD0RC_1LA1RB_---1RF_1RF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 0%N 3%N. Qed.
End TM496.

Module TM497.
Definition tm := TM_from_str "1RB---_1LC0RE_0LD1LB_1LA0RA_1RF0LB_0LD1RF".
Definition tm' := TM_from_str "1RB0LE_0LC1RB_1LD0RD_1RE---_1LF0RA_0LC1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFCAB") 0%N 3%N. Qed.
End TM497.

Module TM498.
Definition tm := TM_from_str "1RB0RA_1LC0LF_1LD1LB_1RE---_0RA0LA_1LE1RD".
Definition tm' := TM_from_str "1LB1RF_0RC0LC_1RD0RC_1LE0LA_1LF1LD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 0%N 3%N. Qed.
End TM498.

Module TM499.
Definition tm := TM_from_str "1RB0RC_1LC0LC_1RD1LB_0RF0RE_---0RA_1LD0LA".
Definition tm' := TM_from_str "1LB0LC_0RA0RF_1RD0RE_1LE0LE_1RB1LD_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBFA") 0%N 3%N. Qed.
End TM499.

Module TM500.
Definition tm := TM_from_str "1RB0RD_1LC0RE_0LD0LB_1RA0LB_1RF---_0LF0RA".
Definition tm' := TM_from_str "1RB---_0LB0RC_1RD0RF_1LE0RA_0LF0LD_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 0%N 3%N. Qed.
End TM500.

Module TM501.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1LD0LB_0RA0LC_1RA0LF_1LE---".
Definition tm' := TM_from_str "1LB0LD_0RC0LA_1RD0RC_1LA0RE_1RC0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 0%N 3%N. Qed.
End TM501.

Module TM502.
Definition tm := TM_from_str "1RB0RA_1LC0RD_1LD0LB_0RA0LE_0LF---_1LD1LA".
Definition tm' := TM_from_str "1LB1LC_0RC0LF_1RD0RC_1LE0RB_1LB0LD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBFA") 0%N 3%N. Qed.
End TM502.

Module TM503.
Definition tm := TM_from_str "1RB1LD_1LC0RA_0RB1RA_0LF0LE_0LC1RE_---0LD".
Definition tm' := TM_from_str "1LB0RC_0RA1RC_1RA1LD_0LF0LE_0LB1RE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 3%N. Qed.
End TM503.

Module TM504.
Definition tm := TM_from_str "1RB1LD_1LC0RA_0RB1RA_0LF0LE_0LC1RA_---0LD".
Definition tm' := TM_from_str "1LB0RC_0RA1RC_1RA1LD_0LF0LE_0LB1RC_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 3%N. Qed.
End TM504.

Module TM505.
Definition tm := TM_from_str "1RB1LD_1LC0RA_1LE1RA_0LF0LC_0RB1RD_---0LD".
Definition tm' := TM_from_str "1LB1RD_0RC1RE_1LA0RD_1RC1LE_0LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 0%N 3%N. Qed.
End TM505.

Module TM506.
Definition tm := TM_from_str "1RB0LB_1LC0RB_0LD1LA_1RE1LE_0LF---_0LA0RA".
Definition tm' := TM_from_str "1RB1LB_0LC---_0LD0RD_1RE0LE_1LF0RE_0LA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 0%N 3%N. Qed.
End TM506.

Module TM507.
Definition tm := TM_from_str "1RB0LA_1LC0RD_---1LA_0RA1RE_1RF1RB_1LD1RC".
Definition tm' := TM_from_str "1LB1RE_0RC1RF_1RD0LC_1LE0RB_---1LC_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBFA") 0%N 3%N. Qed.
End TM507.

Module TM508.
Definition tm := TM_from_str "1RB0LA_1LC1RD_0RA1LA_---0RE_0LB1RF_0LF0RC".
Definition tm' := TM_from_str "1LB1RD_0RC1LC_1RA0LC_---0RE_0LA1RF_0LF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 3%N. Qed.
End TM508.

Module TM509.
Definition tm := TM_from_str "1RB1LA_1RC0LD_1RD1RF_0LE0RF_---0LA_1LB0RC".
Definition tm' := TM_from_str "1RB1RF_0LC0RF_---0LD_1RE1LD_1RA0LB_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 3%N. Qed.
End TM509.

Module TM510.
Definition tm := TM_from_str "1RB1LA_1RC0LC_1RD0LF_0LE0RC_---0LA_1LC1LD".
Definition tm' := TM_from_str "1RB0LF_0LC0RA_---0LD_1RE1LD_1RA0LA_1LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 3%N. Qed.
End TM510.

Module TM511.
Definition tm := TM_from_str "1RB---_1RC1RA_1RD0RA_1LE0LF_0RC0LD_0RE0LC".
Definition tm' := TM_from_str "1LB0LF_0RC0LA_1RA0RD_1RE---_1RC1RD_0RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 0%N 3%N. Qed.
End TM511.

Module TM512.
Definition tm := TM_from_str "1RB0RF_1RC---_1RD0RD_1LE0RA_0RE0LA_0LF0LC".
Definition tm' := TM_from_str "1LB0RC_0RB0LC_1RD0RF_1RE---_1RA0RA_0LF0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 3%N. Qed.
End TM512.

Module TM513.
Definition tm := TM_from_str "1RB1LC_1RC1LA_1RD1LE_1RE0RB_0LF1RF_---0LA".
Definition tm' := TM_from_str "1RB0RE_0LC1RC_---0LD_1RE1LF_1RF1LD_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 0%N 3%N. Qed.
End TM513.

Module TM514.
Definition tm := TM_from_str "1RB1LA_1RC0LF_1RD---_1RE0LA_0LD0RB_0RD0LD".
Definition tm' := TM_from_str "1RB0LC_0LA0RD_1RD1LC_1RE0LF_1RA---_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 3%N. Qed.
End TM514.

Module TM515.
Definition tm := TM_from_str "1RB0LB_1RC1LC_1LD1RE_0RF0LA_1RD0RA_---0LA".
Definition tm' := TM_from_str "1LB1RF_0RC0LD_---0LD_1RE0LE_1RA1LA_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABFC") 0%N 3%N. Qed.
End TM515.

Module TM516.
Definition tm := TM_from_str "1RB1RA_1RC0LF_1LD0LE_0RF1LC_0LB1LE_---0RA".
Definition tm' := TM_from_str "1LB0LF_0RC1LA_---0RD_1RE1RD_1RA0LC_0LE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABFC") 0%N 3%N. Qed.
End TM516.

Module TM517.
Definition tm := TM_from_str "1RB0RC_1RC0RA_1LD1LE_---0LE_1RF0LF_0LB1RE".
Definition tm' := TM_from_str "1RB0LB_0LC1RA_1RE0RD_1RC0RE_1LF1LA_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFAB") 0%N 3%N. Qed.
End TM517.

Module TM518.
Definition tm := TM_from_str "1RB---_1RC1RE_1LD1RF_0RF0LE_0LD0LC_0RB0RA".
Definition tm' := TM_from_str "1LB1RC_0RC0LF_0RE0RD_1RE---_1RA1RF_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABFC") 0%N 3%N. Qed.
End TM518.

Module TM519.
Definition tm := TM_from_str "1RB1LF_1RC0LA_1LD0RB_0RB0LE_1LD1LB_---0LD".
Definition tm' := TM_from_str "1LB1LC_0RC0LA_1RE0LD_1RC1LF_1LB0RC_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEBAF") 0%N 3%N. Qed.
End TM519.

Module TM520.
Definition tm := TM_from_str "1RB0LE_1RC0RD_1LD0RC_0RF1LE_0LC0LB_---0RA".
Definition tm' := TM_from_str "1LB0RA_0RC1LF_---0RD_1RE0LF_1RA0RB_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABFC") 0%N 3%N. Qed.
End TM520.

Module TM521.
Definition tm := TM_from_str "1RB0LA_1RC1LE_0RD0RB_1LA0RF_0LA0LB_1RE---".
Definition tm' := TM_from_str "1RB---_0LC0LD_1RD0LC_1RE1LB_0RF0RD_1LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 0%N 3%N. Qed.
End TM521.

Module TM522.
Definition tm := TM_from_str "1RB---_1RC1RD_0RD0LF_1RE0RA_1LC0LF_0LE0RB".
Definition tm' := TM_from_str "1LB0LF_0RC0LF_1RA0RD_1RE---_1RB1RC_0LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCAF") 0%N 3%N. Qed.
End TM522.

Module TM523.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LC---".
Definition tm' := TM_from_str "1LB---_0RC0LC_1RF0RD_1RE1RA_1RB0LF_1LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 0%N 3%N. Qed.
End TM523.

Module TM524.
Definition tm := TM_from_str "1RB1LA_1RC0RE_0LD1RF_0LE0LA_1LD1RE_---1RB".
Definition tm' := TM_from_str "1RB0RE_0LC1RF_0LE0LD_1RA1LD_1LC1RE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 3%N. Qed.
End TM524.

Module TM525.
Definition tm := TM_from_str "1RB1LA_1RC0RE_0LD1RF_1LD0LA_1LD1RE_---1RB".
Definition tm' := TM_from_str "1RB0RE_0LC1RF_1LC0LD_1RA1LD_1LC1RE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 3%N. Qed.
End TM525.

Module TM526.
Definition tm := TM_from_str "1RB0RC_1RC---_0LD1RF_1LE1LD_0RE0LA_1LF0RA".
Definition tm' := TM_from_str "1LB1LA_0RB0LC_1RD0RE_1RE---_0LA1RF_1LF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 3%N. Qed.
End TM526.

Module TM527.
Definition tm := TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LE0RB_0RB1LF_0LA---".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE0RD_1RC0LE_1LD0LA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEABF") 0%N 3%N. Qed.
End TM527.

Module TM528.
Definition tm := TM_from_str "1RB1RD_1RC0RA_1LA0RF_0RE0LD_1LC0RA_1LD---".
Definition tm' := TM_from_str "1LB---_0RC0LB_1LF0RD_1RE1RB_1RF0RD_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBCA") 0%N 3%N. Qed.
End TM528.

Module TM529.
Definition tm := TM_from_str "1RB1LD_1RC1RA_0LA0RA_0RC0LE_1LD0LF_---0LA".
Definition tm' := TM_from_str "1LB0LF_0RC0LA_0LD0RD_1RE1LB_1RC1RD_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECBAF") 0%N 3%N. Qed.
End TM529.

Module TM530.
Definition tm := TM_from_str "1RB0LD_0LC1RC_1RF1RD_1LE0RB_---1LA_0LF1RB".
Definition tm' := TM_from_str "1RB1RD_0LB1RC_0LA1RA_1LE0RC_---1LF_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCADEB") 1%N 3%N. Qed.
End TM530.

Module TM531.
Definition tm := TM_from_str "1RB0LD_0LC1RC_1RF1RD_1LE0RB_---1LA_0LC0RE".
Definition tm' := TM_from_str "1RB1RC_0LA0RD_1LD0RF_---1LE_1RF0LC_0LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFACDB") 2%N 2%N. Qed.
End TM531.

Module TM532.
Definition tm := TM_from_str "1RB0LD_0LC1RC_1RF1RD_1LE0RB_---1LA_0LC1RB".
Definition tm' := TM_from_str "1RB1RC_0LA1RF_1LD0RF_---1LE_1RF0LC_0LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFACDB") 2%N 2%N. Qed.
End TM532.

Module TM533.
Definition tm := TM_from_str "1RB0RF_0LC0RA_0RD0LD_1LE1RB_1LC1LD_---0RD".
Definition tm' := TM_from_str "1LB1LC_0RC0LC_1LA1RD_0LB0RE_1RD0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDBCAF") 1%N 3%N. Qed.
End TM533.

Module TM534.
Definition tm := TM_from_str "1RB1RD_0LC---_0RA1LC_1RA1RE_0RF0LF_1LC1LE".
Definition tm' := TM_from_str "1LB1LF_0RC1LB_1RE1RD_1RC1RF_0LB---_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEBDFA") 3%N 1%N. Qed.
End TM534.

Module TM535.
Definition tm := TM_from_str "1RB---_0LC0RD_1RA1LB_1RE1RF_0LC0RF_1LC1RD".
Definition tm' := TM_from_str "1RB1RF_0LC0RF_1RE1LD_0LC0RA_1RD---_1LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCABF") 2%N 2%N. Qed.
End TM535.

Module TM536.
Definition tm := TM_from_str "1RB0RA_0LC0RA_1LD0RB_1RC0LE_1LC0LF_1LE---".
Definition tm' := TM_from_str "1LB0RC_1RA0LD_0LA0RE_1LA0LF_1RC0RE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECABDF") 4%N 0%N. Qed.
End TM536.

Module TM537.
Definition tm := TM_from_str "1RB---_0LC1RE_0RD0LB_1RA0RF_1LC1RD_0RA1RF".
Definition tm' := TM_from_str "1LB1RC_0RC0LF_1RE0RD_0RE1RD_1RF---_0LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCAD") 0%N 4%N. Qed.
End TM537.

Module TM538.
Definition tm := TM_from_str "1RB1LB_0LC0RD_1LF1LA_1RE1RA_0RC0LE_1LE---".
Definition tm' := TM_from_str "1LB---_0RC0LB_1LA1LD_1RE1LE_0LC0RF_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECFBA") 2%N 2%N. Qed.
End TM538.

Module TM539.
Definition tm := TM_from_str "1RB1LD_0RC1LF_1RD0LF_1LE0RD_1LB1LD_0LA---".
Definition tm' := TM_from_str "1LB1LF_0RC1LD_1RF0LD_0LE---_1RB1LF_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM539.

Module TM540.
Definition tm := TM_from_str "1RB1LF_0RC1LE_1LD1RB_1LB0LE_1LD0LA_---0LB".
Definition tm' := TM_from_str "1LB0LD_0RC1LD_1LA1RB_1LA0LE_1RB1LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 3%N. Qed.
End TM540.

Module TM541.
Definition tm := TM_from_str "1RB---_0RC1RF_1LD0RA_1LE0RF_1RE0LC_0RD0LD".
Definition tm' := TM_from_str "1LB0RF_1RB0LC_1LA0RD_1RE---_0RC1RF_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 0%N 4%N. Qed.
End TM541.

Module TM542.
Definition tm := TM_from_str "1RB0LE_0RC1RF_1LD---_1LE0RF_0RA0LC_0RD0LD".
Definition tm' := TM_from_str "1LB0RF_0RC0LE_1RD0LB_0RE1RF_1LA---_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM542.

Module TM543.
Definition tm := TM_from_str "1RB1LD_0RC0RE_1LD0LA_1LE0LA_0RF1RA_---1RB".
Definition tm' := TM_from_str "1LB0LF_0RC1RF_---1RD_0RE0RB_1LA0LF_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 1%N 3%N. Qed.
End TM543.

Module TM544.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RA_1RE0RE_0LA1RF_1LA0RD".
Definition tm' := TM_from_str "1RB0RB_0LC1RF_1RD0LB_0RE---_1LA1RC_1LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM544.

Module TM545.
Definition tm := TM_from_str "1RB0LE_0RC0LF_0RD0RF_1LD0LE_1LB---_0LA0RB".
Definition tm' := TM_from_str "1LB---_0RC0LD_0RF0RD_0LE0RB_1RB0LA_1LF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM545.

Module TM546.
Definition tm := TM_from_str "1RB0RF_0RC---_0RD0RA_1LD0LE_0LA1LE_1LC1RF".
Definition tm' := TM_from_str "1LB1RA_0RC0RE_1LC0LD_0LE1LD_1RF0RA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 0%N 4%N. Qed.
End TM546.

Module TM547.
Definition tm := TM_from_str "1RB1RD_0RC0RF_0LD1RA_1LE1RB_1RC0LE_0RA---".
Definition tm' := TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB0RF_1RD1RC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDBCAF") 1%N 3%N. Qed.
End TM547.

Module TM548.
Definition tm := TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LE0LA_0RF1RA_---1RB".
Definition tm' := TM_from_str "1LB0LF_0RC1RF_---1RD_0RE0RB_1LE0LF_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 1%N 3%N. Qed.
End TM548.

Module TM549.
Definition tm := TM_from_str "1RB0LF_0RC1RD_1LC1RB_1LE1RC_---0LA_1LB0LD".
Definition tm' := TM_from_str "1LB0LD_0RC1RD_1LC1RB_1LE1RC_---0LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 1%N 3%N. Qed.
End TM549.

Module TM550.
Definition tm := TM_from_str "1RB0LB_0RC0RF_0LC1RD_1LE1RA_1RC1LE_0RA---".
Definition tm' := TM_from_str "1RB1LA_0LB1RC_1LA1RD_1RE0LE_0RB0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCAF") 3%N 1%N. Qed.
End TM550.

Module TM551.
Definition tm := TM_from_str "1RB0LD_0RC1RC_1LA0RE_---0LE_1RF0LB_0RC0RA".
Definition tm' := TM_from_str "1RB0LE_0RC0RD_1LD0RA_1RE0LF_0RC1RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECFAB") 2%N 2%N. Qed.
End TM551.

Module TM552.
Definition tm := TM_from_str "1RB0LD_0RC1RC_1LA0RE_---0LE_1RF1LA_0RC0RA".
Definition tm' := TM_from_str "1RB1LD_0RC0RD_1LD0RA_1RE0LF_0RC1RC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECFAB") 2%N 2%N. Qed.
End TM552.

Module TM553.
Definition tm := TM_from_str "1RB0RB_0RC1RD_1LA1LE_1LE1RE_0RF0LC_---1RB".
Definition tm' := TM_from_str "1LB1RB_0RC0LE_---1RD_0RE1RA_1LF1LB_1RD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 1%N 3%N. Qed.
End TM553.

Module TM554.
Definition tm := TM_from_str "1RB0RE_1LC0LB_0RF1LD_1RA1LA_0RC0RD_---1RB".
Definition tm' := TM_from_str "1LB0LA_0RC1LD_---1RA_1RE1LE_1RA0RF_0RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABDFC") 1%N 3%N. Qed.
End TM554.

Module TM555.
Definition tm := TM_from_str "1RB0RF_1LC0RE_0RD1LD_1LB0LE_0RA0LD_---1RC".
Definition tm' := TM_from_str "1LB0RD_0RC1LC_1LA0LD_0RE0LC_1RA0RF_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 0%N 4%N. Qed.
End TM555.

Module TM556.
Definition tm := TM_from_str "1RB0LE_1LC1RB_0RB1LD_0LC0LA_1LF0RC_0RC---".
Definition tm' := TM_from_str "1LB1RA_0RA1LC_0LB0LD_1RA0LE_1LF0RB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 1%N 3%N. Qed.
End TM556.

Module TM557.
Definition tm := TM_from_str "1RB0LE_1LC1RB_0RB1LD_0LC0LA_1LF0RC_0LC---".
Definition tm' := TM_from_str "1LB1RA_0RA1LC_0LB0LD_1RA0LE_1LF0RB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 1%N 3%N. Qed.
End TM557.

Module TM558.
Definition tm := TM_from_str "1RB0RC_1LC0LA_0LE0RD_0RA0LB_1RD1LF_1LB---".
Definition tm' := TM_from_str "1LB0LE_0LC0RD_1RD1LF_0RE0LA_1RA0RB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABDCF") 4%N 0%N. Qed.
End TM558.

Module TM559.
Definition tm := TM_from_str "1RB---_1LC0RE_0LD0RD_1RE0LB_1RF1RA_0RB1RD".
Definition tm' := TM_from_str "1LB0RD_0LC0RC_1RD0LA_1RE1RF_0RA1RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 4%N 0%N. Qed.
End TM559.

Module TM560.
Definition tm := TM_from_str "1RB---_1LC1RF_0LE0RD_1LF0RB_1RA0LE_0LC0RE".
Definition tm' := TM_from_str "1LB1RE_0LC0RF_1RD0LC_1RA---_0LB0RC_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABFCE") 4%N 0%N. Qed.
End TM560.

Module TM561.
Definition tm := TM_from_str "1RB0RB_1LC0RF_1LA0RD_0LB0LE_1LD---_1LE0RA".
Definition tm' := TM_from_str "1LB---_0LC0LA_1LD0RF_1LE0RB_1RC0RC_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDBAF") 4%N 0%N. Qed.
End TM561.

Module TM562.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1RE---".
Definition tm' := TM_from_str "1RB---_1LC0LA_1LE0RD_1RC0RD_0LF0RF_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFBA") 0%N 4%N. Qed.
End TM562.

Module TM563.
Definition tm := TM_from_str "1RB0RE_1LC1RB_1RE0RD_---1LE_0LB1RF_1RD0RA".
Definition tm' := TM_from_str "1RB0RD_0LC1RE_1LA1RC_---1LB_1RD0RF_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCADBE") 1%N 3%N. Qed.
End TM563.

Module TM564.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_0LD0LF_1LE---".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RA1LE_0LC0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 1%N 3%N. Qed.
End TM564.

Module TM565.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_1RC0LF_1LE---".
Definition tm' := TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RA1LE_1RB0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 1%N 3%N. Qed.
End TM565.

Module TM566.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA0LE_0LE---".
Definition tm' := TM_from_str "1LB1RB_0RC0LE_0RD0LC_1RA0RF_1LA0LA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABECF") 0%N 4%N. Qed.
End TM566.

Module TM567.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA0LE_0RD---".
Definition tm' := TM_from_str "1LB1RB_0RC0LE_0RD0LC_1RA0RF_1LA0LA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABECF") 0%N 4%N. Qed.
End TM567.

Module TM568.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA0LE_1LC---".
Definition tm' := TM_from_str "1LB---_0RC0LF_0RD0LC_1RE0RA_1LB1RB_1LE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBFCA") 0%N 4%N. Qed.
End TM568.

Module TM569.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA0LE_1RB---".
Definition tm' := TM_from_str "1LB1RB_0RC0LE_0RD0LC_1RA0RF_1LA0LA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABECF") 0%N 4%N. Qed.
End TM569.

Module TM570.
Definition tm := TM_from_str "1RB---_1LC1RC_0RE0LD_1LB0LB_0RF1RB_1LC0RA".
Definition tm' := TM_from_str "1LB0RF_0RC0LE_0RA1RD_1LB1RB_1LD0LD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDBECA") 1%N 3%N. Qed.
End TM570.

Module TM571.
Definition tm := TM_from_str "1RB---_1LC1RC_0RE0LD_1LB0LB_0RF1RB_1RB0RA".
Definition tm' := TM_from_str "1LB1RB_0RC0LD_0RE1RA_1LA0LA_1RA0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABDCE") 1%N 3%N. Qed.
End TM571.

Module TM572.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA1RB_0LE---".
Definition tm' := TM_from_str "1LB1RB_0RC0LD_0RE1RA_1LA0LA_1RA0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABDCF") 1%N 3%N. Qed.
End TM572.

Module TM573.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA1RB_0RD---".
Definition tm' := TM_from_str "1LB1RB_0RC0LD_0RE1RA_1LA0LA_1RA0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABDCF") 1%N 3%N. Qed.
End TM573.

Module TM574.
Definition tm := TM_from_str "1RB0RF_1LC1RC_0RE0LD_1LB0LB_0RA1RB_1LC---".
Definition tm' := TM_from_str "1LB---_0RC0LE_0RF1RD_1LB1RB_1LD0LD_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDBECA") 1%N 3%N. Qed.
End TM574.

Module TM575.
Definition tm := TM_from_str "1RB0RF_1LC1RE_1RF0LD_0LE---_1LA0LF_1LC0RA".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_0LD---_1LE0LB_1RF0RB_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFACDB") 2%N 2%N. Qed.
End TM575.

Module TM576.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1RE0LD_0RE0LB_0LB1RF_1RD---".
Definition tm' := TM_from_str "1RB---_0RC0LD_0LD1RA_1LE0RF_1RC0LB_1RD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEBCA") 1%N 3%N. Qed.
End TM576.

Module TM577.
Definition tm := TM_from_str "1RB0LF_1LC0RE_---0LD_1LE0RB_1LF1RA_0RA1LD".
Definition tm' := TM_from_str "1LB1RC_0RC1LF_1RD0LB_1LE0RA_---0LF_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 0%N 4%N. Qed.
End TM577.

Module TM578.
Definition tm := TM_from_str "1RB---_1LC1RD_0RE0LD_1LE0RB_0LF0RF_0RA0LC".
Definition tm' := TM_from_str "1LB1RF_0RC0LF_0LD0RD_0RE0LB_1RA---_1LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFCD") 0%N 4%N. Qed.
End TM578.

Module TM579.
Definition tm := TM_from_str "1RB1RE_1LC0RF_0LB0LD_1RE1LD_1RC0LC_0RA---".
Definition tm' := TM_from_str "1RB0LB_0LC0LF_1LB0RD_0RE---_1RC1RA_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECBFAD") 0%N 4%N. Qed.
End TM579.

Module TM580.
Definition tm := TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LE0LA_0RF1RA_---1RB".
Definition tm' := TM_from_str "1LB0LF_0RC1RF_---1RD_1LE0RB_1LF1RE_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 1%N 3%N. Qed.
End TM580.

Module TM581.
Definition tm := TM_from_str "1RB0LF_1LC0LB_0RD1RC_1LE0RE_0LA1RB_---1LD".
Definition tm' := TM_from_str "1LB0LA_0RC1RB_1LD0RD_0LE1RA_1RA0LF_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 0%N 4%N. Qed.
End TM581.

Module TM582.
Definition tm := TM_from_str "1RB0LE_1LC1LA_0RD1RC_1LA0RE_0LA1LF_---0LB".
Definition tm' := TM_from_str "1LB1LE_0RC1RB_1LE0RD_0LE1LF_1RA0LD_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 0%N 4%N. Qed.
End TM582.

Module TM583.
Definition tm := TM_from_str "1RB0LE_1LC1LA_0RD1RC_1LA1RB_0LA1LF_---0LB".
Definition tm' := TM_from_str "1LB1LD_0RC1RB_1LD1RA_1RA0LE_0LD1LF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 1%N 3%N. Qed.
End TM583.

Module TM584.
Definition tm := TM_from_str "1RB1LF_1LC1RE_1LD1LC_1RE1LA_1LC0RB_---0LC".
Definition tm' := TM_from_str "1RB1LE_1LC0RD_1LA1LC_1LC1RB_1RD1LF_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCABF") 2%N 2%N. Qed.
End TM584.

Module TM585.
Definition tm := TM_from_str "1RB1LF_1LC0RD_1LA0RC_0RB0LE_1RD---_0LB0LD".
Definition tm' := TM_from_str "1LB0RA_1RC1LF_1LA0RD_0RC0LE_1RD---_0LC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 4%N 0%N. Qed.
End TM585.

Module TM586.
Definition tm := TM_from_str "1RB0LE_1LC1RB_1LD0RC_1LE---_1LF0LF_0RB0LA".
Definition tm' := TM_from_str "1LB0LB_0RC0LF_1LD1RC_1LE0RD_1LA---_1RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEAB") 1%N 3%N. Qed.
End TM586.

Module TM587.
Definition tm := TM_from_str "1RB---_1LC1RF_1LD0RC_0LE0LD_1RE0RB_1RA1LE".
Definition tm' := TM_from_str "1LB0RA_0LC0LB_1RC0RD_1LA1RE_1RF1LC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDABCE") 4%N 0%N. Qed.
End TM587.

Module TM588.
Definition tm := TM_from_str "1RB0RD_1LC1RC_1LD0RC_0LE1RB_1LA1LF_---0LB".
Definition tm' := TM_from_str "1LB0RA_0LC1RE_1LD1LF_1RE0RB_1LA1RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 4%N 0%N. Qed.
End TM588.

Module TM589.
Definition tm := TM_from_str "1RB0LF_1LC0RA_1LD0RC_0RD1LE_1LF---_1LA0LC".
Definition tm' := TM_from_str "1LB0RA_0RB1LC_1LD---_1LE0LA_1RF0LD_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 4%N 0%N. Qed.
End TM589.

Module TM590.
Definition tm := TM_from_str "1RB1RC_1LC0LB_1RD0RC_1LE0RE_1RA1LF_0LB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RC_1RF1LD_0LE---_1LA0LE_1RE1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEABCD") 4%N 0%N. Qed.
End TM590.

Module TM591.
Definition tm := TM_from_str "1RB---_1LC0LF_1RD0RC_1LE0RC_0LB0RB_1LD0LA".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDABCE") 4%N 0%N. Qed.
End TM591.

Module TM592.
Definition tm := TM_from_str "1RB---_1LC1LB_1RD0RC_1LD1RE_1RA1LF_0LB0LF".
Definition tm' := TM_from_str "1RB0RA_1LB1RC_1RF1LD_0LE0LD_1LA1LE_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEABCD") 4%N 0%N. Qed.
End TM592.

Module TM593.
Definition tm := TM_from_str "1RB---_1LC0LE_1RD0RC_1LB0RC_1LF0LD_0LD1LA".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LB_0LB1LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 4%N 0%N. Qed.
End TM593.

Module TM594.
Definition tm := TM_from_str "1RB0LE_1LC0LD_1RD0RC_1LA1RA_1LF0LE_0LD---".
Definition tm' := TM_from_str "1RB0RA_1LC1RC_1RF0LD_1LE0LD_0LB---_1LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFABDE") 4%N 0%N. Qed.
End TM594.

Module TM595.
Definition tm := TM_from_str "1RB0LE_1LC1RB_1RD0RC_1LA1RA_1LF0LE_0LD---".
Definition tm' := TM_from_str "1RB0RA_1LC1RC_1RF0LD_1LE0LD_0LB---_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFABDE") 4%N 0%N. Qed.
End TM595.

Module TM596.
Definition tm := TM_from_str "1RB0LE_1LC0RF_1RD0RC_1LA1RA_0LD0LA_1RC---".
Definition tm' := TM_from_str "1RB0RA_1LC1RC_1RE0LD_0LB0LC_1LA0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 4%N 0%N. Qed.
End TM596.

Module TM597.
Definition tm := TM_from_str "1RB0LE_1LC0LF_1RD0RC_1LA0RF_0LD---_0RA0LB".
Definition tm' := TM_from_str "1RB0RA_1LC0RF_1RE0LD_0LB---_1LA0LF_0RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 4%N 0%N. Qed.
End TM597.

Module TM598.
Definition tm := TM_from_str "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB1LF_0RD---".
Definition tm' := TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LE1LF_1LA0RC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 4%N 0%N. Qed.
End TM598.

Module TM599.
Definition tm := TM_from_str "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB1LF_0RB---".
Definition tm' := TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LE1LF_1LA0RC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 4%N 0%N. Qed.
End TM599.

Module TM600.
Definition tm := TM_from_str "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB1LF_1LA---".
Definition tm' := TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LE1LF_1LA0RC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 4%N 0%N. Qed.
End TM600.

Module TM601.
Definition tm := TM_from_str "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LA---".
Definition tm' := TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LE0LF_1LA0RC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 4%N 0%N. Qed.
End TM601.

Module TM602.
Definition tm := TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RE1RA_0LA0RF_0RB---".
Definition tm' := TM_from_str "1RB1RC_0LC0RF_1RD0LB_1LE0RA_1LC0LE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM602.

Module TM603.
Definition tm := TM_from_str "1RB0RA_1LC1RE_0LD0LC_1LA1LD_1RF1LC_1RD---".
Definition tm' := TM_from_str "1RB---_1LC1LB_1RD0RC_1LE1RF_0LB0LE_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBFA") 0%N 4%N. Qed.
End TM603.

Module TM604.
Definition tm := TM_from_str "1RB0RC_1LC0RD_1RD0LC_0RE0RF_0LB1RC_1RA---".
Definition tm' := TM_from_str "1RB0LA_0RC0RE_0LD1RA_1LA0RB_1RF---_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDABCE") 1%N 3%N. Qed.
End TM604.

Module TM605.
Definition tm := TM_from_str "1RB0RA_1LC1LA_1RD0LC_0RE0RF_0LB1RC_1RA---".
Definition tm' := TM_from_str "1RB0LA_0RC0RE_0LD1RA_1LA1LF_1RF---_1RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDABCE") 1%N 3%N. Qed.
End TM605.

Module TM606.
Definition tm := TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE---_0LB1RA_1LD1RC".
Definition tm' := TM_from_str "1RB0LA_0RC---_0LD1RE_1LA0RF_1RD1LA_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM606.

Module TM607.
Definition tm := TM_from_str "1RB---_1LC0RF_1RD0LC_0RE0RD_0LB1RA_0RC0RA".
Definition tm' := TM_from_str "1RB0LA_0RC0RB_0LD1RE_1LA0RF_1RD---_0RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM607.

Module TM608.
Definition tm := TM_from_str "1RB---_1LC0RF_1RD0LC_0RE0RB_0LB1RA_0RC0RA".
Definition tm' := TM_from_str "1RB0LA_0RC0RD_0LD1RE_1LA0RF_1RD---_0RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM608.

Module TM609.
Definition tm := TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE---_0LB1RA_1RA1RC".
Definition tm' := TM_from_str "1RB0LA_0RC---_0LD1RE_1LA0RF_1RD1LA_1RE1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM609.

Module TM610.
Definition tm := TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1RC_0LB1RA_0RD0RF".
Definition tm' := TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0LF_1RD---_0RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM610.

Module TM611.
Definition tm := TM_from_str "1RB1RF_1LC0RD_1RD0LC_0RE0RC_0LB1RA_0LE---".
Definition tm' := TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LA0RB_1RD1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM611.

Module TM612.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RD0LC_0RE0RC_0LB1RA_1LE---".
Definition tm' := TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LA0RB_1RD0RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM612.

Module TM613.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RD0LC_0RE0RA_0LB1RA_1RC---".
Definition tm' := TM_from_str "1RB0LA_0RC0RE_0LD1RE_1LA0RB_1RD0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM613.

Module TM614.
Definition tm := TM_from_str "1RB0RF_1LC1LA_1RD0LC_0RE1RC_0LB1RA_---0RD".
Definition tm' := TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA1LE_1RD0RF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM614.

Module TM615.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1RD0LC_0RE0LA_0LB1RA_1RC---".
Definition tm' := TM_from_str "1RB0LA_0RC0LE_0LD1RE_1LA0RE_1RD0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM615.

Module TM616.
Definition tm := TM_from_str "1RB0RF_1LC0LA_1RD0LC_0RE1RC_0LB1RA_0RD---".
Definition tm' := TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0LE_1RD0RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 1%N 3%N. Qed.
End TM616.

Module TM617.
Definition tm := TM_from_str "1RB1LD_1LC0LC_0RA1LB_1RE0RA_1RF0RD_0LB---".
Definition tm' := TM_from_str "1RB0RF_0LC---_1LD0LD_0RE1LC_1RC1LF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDFAB") 0%N 4%N. Qed.
End TM617.

Module TM618.
Definition tm := TM_from_str "1RB---_1LC0RE_0RD1LB_1RF0LE_0RA0LC_0RB1RD".
Definition tm' := TM_from_str "1LB0RD_0RC1LA_1RF0LD_0RE0LB_1RA---_0RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 0%N 4%N. Qed.
End TM618.

Module TM619.
Definition tm := TM_from_str "1RB0RA_1LC0LF_1LD1LB_1RE---_0RA0LA_1LE1RD".
Definition tm' := TM_from_str "1LB1LE_1RC---_0RD0LD_1RE0RD_1LA0LF_1LC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 4%N. Qed.
End TM619.

Module TM620.
Definition tm := TM_from_str "1RB0RC_1LC0LC_1RD1LB_1RF0RE_---0RA_1LC1LC".
Definition tm' := TM_from_str "1RB0RE_1LC1LC_1RA1LD_1LC0LC_---0RF_1RD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDCAEB") 2%N 2%N. Qed.
End TM620.

Module TM621.
Definition tm := TM_from_str "1RB1RA_1LC0LE_1RD1LB_0LF0RA_1LC1LD_---1RB".
Definition tm' := TM_from_str "1RB1LD_0LC0RE_---1RD_1LA0LF_1RD1RE_1LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABFC") 1%N 3%N. Qed.
End TM621.

Module TM622.
Definition tm := TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RE---_1LC1RF_0RA1LE".
Definition tm' := TM_from_str "1RB---_1LC1RF_0RE0LD_1LC0LB_1RD1RA_0RE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCABF") 2%N 2%N. Qed.
End TM622.

Module TM623.
Definition tm := TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RE---_0RF1RC_0LB1LE".
Definition tm' := TM_from_str "1RB---_0RC1RE_0LD1LB_1LE0LB_0RF0LD_1RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 1%N 3%N. Qed.
End TM623.

Module TM624.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE0RF_0LD1RC_0RA---".
Definition tm' := TM_from_str "1RB0RC_0LA1RF_0RD---_1RE1RA_1LF0LF_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 0%N 4%N. Qed.
End TM624.

Module TM625.
Definition tm := TM_from_str "1RB1RD_1LC0LB_0RA0LB_1RE0RF_0LD1RC_0RA---".
Definition tm' := TM_from_str "1RB0RC_0LA1RF_0RD---_1RE1RA_1LF0LE_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 0%N 4%N. Qed.
End TM625.

Module TM626.
Definition tm := TM_from_str "1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_1RA---".
Definition tm' := TM_from_str "1RB0LC_1LC1RF_1LE0LD_1LC0RE_1RD0RA_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCABF") 2%N 2%N. Qed.
End TM626.

Module TM627.
Definition tm := TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RE---_1LC1RF_0RA1LE".
Definition tm' := TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0LB_1RD1RA_0RE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCABF") 2%N 2%N. Qed.
End TM627.

Module TM628.
Definition tm := TM_from_str "1RB1RD_1LC0LD_1RA0LB_1RE0RF_1LC1RA_1RE---".
Definition tm' := TM_from_str "1RB---_1LC1RE_1RE0LD_1LC0LF_1RD1RF_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCFBA") 2%N 2%N. Qed.
End TM628.

Module TM629.
Definition tm := TM_from_str "1RB0RD_1LC1RB_1RD0LB_0LB1RE_1RF0RA_---1LD".
Definition tm' := TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_---1LB_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 1%N 3%N. Qed.
End TM629.

Module TM630.
Definition tm := TM_from_str "1RB0RD_1LC1RB_1RD0LB_0LB1RE_1RF0RA_---0RA".
Definition tm' := TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_---0RF_1RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 1%N 3%N. Qed.
End TM630.

Module TM631.
Definition tm := TM_from_str "1RB0LC_1LC1LD_1RD0LB_1LC0RE_0RF1LE_---1RA".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LA1LB_0RE1LD_---1RF_1RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 2%N 2%N. Qed.
End TM631.

Module TM632.
Definition tm := TM_from_str "1RB0LC_1LC1LD_1RD0LB_1LC0RE_0RF1RA_---1LA".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LA1LB_0RE1RF_---1LF_1RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 2%N 2%N. Qed.
End TM632.

Module TM633.
Definition tm := TM_from_str "1RB1RF_1LC0LD_1RD0LB_1LC0RE_1RA---_0LB1RC".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE---_1RC1RF_0LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECABDF") 2%N 2%N. Qed.
End TM633.

Module TM634.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1RD0LB_1LA0LD_1RC1RF_0LA---".
Definition tm' := TM_from_str "1RB0LD_1LC0LB_1RD0RC_1LA0RE_1RA1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 0%N 4%N. Qed.
End TM634.

Module TM635.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1RD0LB_1LA0LD_1RC0RF_1RB---".
Definition tm' := TM_from_str "1RB0LD_1LC0LB_1RD0RC_1LA0RE_1RA0RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 0%N 4%N. Qed.
End TM635.

Module TM636.
Definition tm := TM_from_str "1RB1RC_1LC0LE_1RD0LB_---1RA_1LC0RF_1RE1LC".
Definition tm' := TM_from_str "1RB1LC_1LC0RA_1RE0LD_1LC0LB_---1RF_1RD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDCEBA") 2%N 2%N. Qed.
End TM636.

Module TM637.
Definition tm := TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC---_1LE1RD".
Definition tm' := TM_from_str "1RB0LA_0RC---_0LD1RE_1LC0RF_1RD1LA_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCABF") 1%N 3%N. Qed.
End TM637.

Module TM638.
Definition tm := TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC---_1RA1RD".
Definition tm' := TM_from_str "1RB0LA_0RC---_0LD1RE_1LC0RF_1RD1LA_1RE1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCABF") 1%N 3%N. Qed.
End TM638.

Module TM639.
Definition tm := TM_from_str "1RB0RB_1LC0LB_1RD1LA_1LC0RE_0RF---_1RC1RF".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RD0RD_1LA0LD_0RF---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 2%N 2%N. Qed.
End TM639.

Module TM640.
Definition tm := TM_from_str "1RB0LE_1LC0RB_1LD1LA_0RA0LF_0RA---_0LC1LF".
Definition tm' := TM_from_str "1LB1LC_0RC0LF_1RE0LD_0RC---_1LA0RE_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 0%N 4%N. Qed.
End TM640.

Module TM641.
Definition tm := TM_from_str "1RB0LF_1LC0LD_1RD1LA_1RE0LE_1LC0RC_1LB---".
Definition tm' := TM_from_str "1RB0LB_1LC0RC_1RA1LD_1RE0LF_1LC0LA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 2%N 2%N. Qed.
End TM641.

Module TM642.
Definition tm := TM_from_str "1RB---_1LC0RD_0LD1LA_1LF0RE_1LB1RB_0RE0LB".
Definition tm' := TM_from_str "1LB0RC_0RC0LD_1LD1RD_1LE0RA_0LA1LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEACB") 1%N 3%N. Qed.
End TM642.

Module TM643.
Definition tm := TM_from_str "1RB0LF_1LC0RD_1RF1LA_---0RE_0RB0RF_0LA1LF".
Definition tm' := TM_from_str "1RB1LC_0LC1LB_1RD0LB_1LA0RE_---0RF_0RD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDAEFB") 0%N 4%N. Qed.
End TM643.

Module TM644.
Definition tm := TM_from_str "1RB0LE_1LC1RD_---1LA_1RE0LB_1LC1RF_0RB0RA".
Definition tm' := TM_from_str "1RB0LE_1LC1RF_---1LD_1RE0LB_1LC1RA_0RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 2%N 2%N. Qed.
End TM644.

Module TM645.
Definition tm := TM_from_str "1RB0LB_1LC---_0LD0RA_0RE0LC_1RF1RD_1LA0RD".
Definition tm' := TM_from_str "1LB---_0LC0RF_0RD0LB_1RE1RC_1LF0RC_1RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 4%N 0%N. Qed.
End TM645.

Module TM646.
Definition tm := TM_from_str "1RB0LD_1LC0RD_1LE0RA_1RE---_1LF0LB_1RF0LC".
Definition tm' := TM_from_str "1LB0LE_1RB0LC_1LA0RD_1RE0LF_1LC0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECFAB") 0%N 4%N. Qed.
End TM646.

Module TM647.
Definition tm := TM_from_str "1RB0LD_1LC0RD_1LE0RA_1RE---_1LF0LB_1RF0LC".
Definition tm' := TM_from_str "1RB---_1LC0LF_1RC0LD_1LB0RE_1RF0LA_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFDABC") 4%N 0%N. Qed.
End TM647.

Module TM648.
Definition tm := TM_from_str "1RB0LD_1LC0RD_1LE0RA_1RE---_1LF0LB_1RC0LC".
Definition tm' := TM_from_str "1RB---_1LC0LF_1RD0LD_1LB0RE_1RF0LA_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFDABC") 4%N 0%N. Qed.
End TM648.

Module TM649.
Definition tm := TM_from_str "1RB1LD_1LC0RB_0RE0RA_0LE0LF_1LA1RB_1LD---".
Definition tm' := TM_from_str "1LB0RA_0RC0RD_1LD1RA_1RA1LE_0LC0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABECF") 1%N 3%N. Qed.
End TM649.

Module TM650.
Definition tm := TM_from_str "1RB1RD_1LC---_0LF0RA_0RE1RC_1LC1LE_1RE0LE".
Definition tm' := TM_from_str "1RB0LB_1LC1LB_0LA0RD_1RF1RE_0RB1RC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DFCEBA") 2%N 2%N. Qed.
End TM650.

Module TM651.
Definition tm := TM_from_str "1RB1RD_1LC---_0LF0RA_0RE1RC_1LC1LB_1RE0LE".
Definition tm' := TM_from_str "1RB0LB_1LC1LF_0LA0RD_1RF1RE_0RB1RC_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DFCEBA") 2%N 2%N. Qed.
End TM651.

Module TM652.
Definition tm := TM_from_str "1RB1RD_1LC1LF_0LE0RA_0RB1RC_1RF0LB_1LC---".
Definition tm' := TM_from_str "1RB0LF_1LC---_0LA0RD_1RF1RE_0RF1RC_1LC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DFCEAB") 2%N 2%N. Qed.
End TM652.

Module TM653.
Definition tm := TM_from_str "1RB0LD_1RC0RF_1RD0LF_0LA1RE_1LC---_1RA0LA".
Definition tm' := TM_from_str "1RB0LF_0LC1RE_1RD0LB_1RA0RF_1LA---_1RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 0%N 4%N. Qed.
End TM653.

Module TM654.
Definition tm := TM_from_str "1RB0LE_1RC---_1RD0RA_1LA0RF_0LA1RD_1RE0RE".
Definition tm' := TM_from_str "1RB0RB_0LC1RF_1RD0LB_1RE---_1RF0RC_1LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 0%N 4%N. Qed.
End TM654.

Module TM655.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1LC0LD_1LB0RA".
Definition tm' := TM_from_str "1LB0LC_1RC1RE_1LF0LD_1LF0RE_1RF---_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCAD") 0%N 4%N. Qed.
End TM655.

Module TM656.
Definition tm := TM_from_str "1RB1LD_1RC0LA_1RD0LB_1LB0LE_1LF0RF_0RC---".
Definition tm' := TM_from_str "1LB0LE_1RC0LD_1RA0LB_1RB1LA_1LF0RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 0%N 4%N. Qed.
End TM656.

Module TM657.
Definition tm := TM_from_str "1RB0RA_1RC1RF_1RD1LE_1LC---_1LA0LC_1RE1RA".
Definition tm' := TM_from_str "1RB1RC_1LC0LE_1RD0RC_1RE1RA_1RF1LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 0%N 4%N. Qed.
End TM657.

Module TM658.
Definition tm := TM_from_str "1RB---_1RC0RF_1RD0LE_1LC0LF_0RB0LD_0RB0RA".
Definition tm' := TM_from_str "1LB0LC_1RA0LF_0RE0RD_1RE---_1RB0RC_0RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBAFC") 0%N 4%N. Qed.
End TM658.

Module TM659.
Definition tm := TM_from_str "1RB0LC_1RC1RF_1RD0RA_0LE---_1LF0LF_1RA1LE".
Definition tm' := TM_from_str "1LB0LB_1RC1LA_1RE0LD_1RF0RC_1RD1RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEDFAB") 0%N 4%N. Qed.
End TM659.

Module TM660.
Definition tm := TM_from_str "1RB0LA_1RC---_1RD0RD_0LE0RF_1RA1LE_1LE0RC".
Definition tm' := TM_from_str "1LB0RE_1RC1LB_1RD0LC_1RE---_1RF0RF_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 0%N 4%N. Qed.
End TM660.

Module TM661.
Definition tm := TM_from_str "1RB---_1RC0LF_1RD0LD_0RE0RA_1RF0RE_1LB0LF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1RD0LD_0RF0RE_1RB---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 0%N 4%N. Qed.
End TM661.

Module TM662.
Definition tm := TM_from_str "1RB0RF_1RC0LA_1RD0RB_1LE0RA_1LC0LE_1RE---".
Definition tm' := TM_from_str "1RB---_1LC0LB_1RF0RD_1RC0LE_1RD0RA_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCFBA") 0%N 4%N. Qed.
End TM662.

Module TM663.
Definition tm := TM_from_str "1RB0LA_1RC---_1RD0RF_1LE0RC_1RA0LD_1RE0LB".
Definition tm' := TM_from_str "1LB0RE_1RC0LA_1RD0LC_1RE---_1RA0RF_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM663.

Module TM664.
Definition tm := TM_from_str "1RB0LA_1RC1RB_1RD0RF_1LE0RC_1RA0LD_1RB---".
Definition tm' := TM_from_str "1LB0RE_1RC0LA_1RD0LC_1RE1RD_1RA0RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM664.

Module TM665.
Definition tm := TM_from_str "1RB0LA_1RC0RF_1RD1RA_1LE0RC_1RA0LD_1RC---".
Definition tm' := TM_from_str "1LB0RE_1RC0LA_1RD0LC_1RE0RF_1RA1RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM665.

Module TM666.
Definition tm := TM_from_str "1RB0LA_1RC1RF_1RD0RA_1LE0RC_1RA0LD_1RC---".
Definition tm' := TM_from_str "1LB0RE_1RC0LA_1RD0LC_1RE1RF_1RA0RC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM666.

Module TM667.
Definition tm := TM_from_str "1RB0LA_1RC1RF_1RD0RA_1LE0RC_1RA0LD_1LC---".
Definition tm' := TM_from_str "1LB0RE_1RC0LA_1RD0LC_1RE1RF_1RA0RC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM667.

Module TM668.
Definition tm := TM_from_str "1RB0LA_1RC0RF_1RD0RA_1LE0RC_1RA0LD_0LA---".
Definition tm' := TM_from_str "1LB0RE_1RC0LA_1RD0LC_1RE0RF_1RA0RC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM668.

Module TM669.
Definition tm := TM_from_str "1RB0LA_1RC0RE_1RD0RE_1LE0RF_1RA1LA_---1RD".
Definition tm' := TM_from_str "1LB0RF_1RC1LC_1RD0LC_1RE0RB_1RA0RB_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM669.

Module TM670.
Definition tm := TM_from_str "1RB0LA_1RC0RE_1RD1RB_1LE0RF_1RA1LA_---1RD".
Definition tm' := TM_from_str "1LB0RF_1RC1LC_1RD0LC_1RE0RB_1RA1RD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM670.

Module TM671.
Definition tm := TM_from_str "1RB0LA_1RC0RE_1RD1LB_1LE0RF_1RA1LA_---1RD".
Definition tm' := TM_from_str "1LB0RF_1RC1LC_1RD0LC_1RE0RB_1RA1LD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 4%N. Qed.
End TM671.

Module TM672.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LD1RA_1RA0LA_0RF---_0RB0LD".
Definition tm' := TM_from_str "1LB1RC_1RC0LC_1RD0LB_1RA1RE_0RF---_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 0%N 4%N. Qed.
End TM672.

Module TM673.
Definition tm := TM_from_str "1RB1LE_1RC1LE_1LD0LD_1RF0RA_1LB0LC_---0RB".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LD0LD_1RF0RE_1RB1LA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM673.

Module TM674.
Definition tm := TM_from_str "1RB---_1RC1LE_1LD0LF_1RD0RB_1LB0LC_---0RA".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF0LD_---0RE_1RB---_1RF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM674.

Module TM675.
Definition tm := TM_from_str "1RB0RB_1RC1LE_1LD0LF_1RA0RB_1LB0LC_---0RA".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF0LD_---0RE_1RB0RB_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM675.

Module TM676.
Definition tm := TM_from_str "1RB0RB_1RC1LE_1LD0LF_1RA1LB_1LB0LC_---0RA".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF0LD_---0RE_1RB0RB_1RE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM676.

Module TM677.
Definition tm := TM_from_str "1RB0LA_1RC0RA_1LD0RF_1RA1LE_0LC0LD_0RB---".
Definition tm' := TM_from_str "1LB0RF_1RC1LE_1RD0LC_1RA0RC_0LA0LB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 0%N 4%N. Qed.
End TM677.

Module TM678.
Definition tm := TM_from_str "1RB1LE_1RC1RE_1LD0RA_1RE1LE_0RF0LC_---1RA".
Definition tm' := TM_from_str "1LB0RD_1RC1LC_0RF0LA_1RE1LC_1RA1RC_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 4%N. Qed.
End TM678.

Module TM679.
Definition tm := TM_from_str "1RB---_1RC0LB_0RD0LF_0LE1RF_1LB0RF_1RE0RA".
Definition tm' := TM_from_str "1LB0RD_1RC0LB_0RF0LD_1RA0RE_1RB---_0LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM679.

Module TM680.
Definition tm := TM_from_str "1RB1LF_1RC0LD_0RD0RD_1LE0RA_1LA---_1LB0LF".
Definition tm' := TM_from_str "1LB---_1RC1LF_1RE0LD_1LA0RB_0RD0RD_1LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEDAF") 0%N 4%N. Qed.
End TM680.

Module TM681.
Definition tm := TM_from_str "1RB0LA_1RC0LA_0RD1RF_1LE0RE_1LA1RA_---0LE".
Definition tm' := TM_from_str "1LB1RB_1RC0LB_1RD0LB_0RE1RF_1LA0RA_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 0%N 4%N. Qed.
End TM681.

Module TM682.
Definition tm := TM_from_str "1RB0LA_1RC0LA_0RD1RF_1LE0RE_1LA1RA_---1RB".
Definition tm' := TM_from_str "1LB1RB_1RC0LB_1RD0LB_0RE1RF_1LA0RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 0%N 4%N. Qed.
End TM682.

Module TM683.
Definition tm := TM_from_str "1RB---_1RC0RA_0RD0LF_1RE0LE_1RF0LC_1LE0LB".
Definition tm' := TM_from_str "1LB0LC_1RA0LE_1RE0RD_1RC---_0RF0LA_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFBA") 0%N 4%N. Qed.
End TM683.

Module TM684.
Definition tm := TM_from_str "1RB1LF_1RC0RC_0RD0LA_1RE1RB_1LC---_1RD1LA".
Definition tm' := TM_from_str "1LB---_0RC0LE_1RA1RD_1RB0RB_1RD1LF_1RC1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDBCAF") 1%N 3%N. Qed.
End TM684.

Module TM685.
Definition tm := TM_from_str "1RB---_1RC0LE_0RD0LF_1RE0RE_1LB1RF_0LB0RA".
Definition tm' := TM_from_str "1LB1RD_1RC0LA_0RF0LD_0LB0RE_1RB---_1RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM685.

Module TM686.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM686.

Module TM687.
Definition tm := TM_from_str "1RB0LF_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB0LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM687.

Module TM688.
Definition tm := TM_from_str "1RB1RE_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1RA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM688.

Module TM689.
Definition tm := TM_from_str "1RB1LE_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1LA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM689.

Module TM690.
Definition tm := TM_from_str "1RB1LD_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1LD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM690.

Module TM691.
Definition tm := TM_from_str "1RB0RD_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB0RD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM691.

Module TM692.
Definition tm := TM_from_str "1RB0LD_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB0LD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM692.

Module TM693.
Definition tm := TM_from_str "1RB1RC_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM693.

Module TM694.
Definition tm := TM_from_str "1RB0LC_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB0LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM694.

Module TM695.
Definition tm := TM_from_str "1RB1RB_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1RB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM695.

Module TM696.
Definition tm := TM_from_str "1RB1LB_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1LB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM696.

Module TM697.
Definition tm := TM_from_str "1RB1RA_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM697.

Module TM698.
Definition tm := TM_from_str "1RB1LA_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1LE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM698.

Module TM699.
Definition tm := TM_from_str "1RB---_1RC0LE_0RD0LF_1RE1RF_1LB0LE_0LF0RA".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RF0LD_0LD0RE_1RB---_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM699.

Module TM700.
Definition tm := TM_from_str "1RB---_1RC0LE_0RD0LF_1RE0RF_1LB0LE_1RB0RA".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RF0LD_1RB0RE_1RB---_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM700.

Module TM701.
Definition tm := TM_from_str "1RB---_1RC0LE_0RD0LF_1RE0RF_1LB0LE_1LB0RA".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RF0LD_1LB0RE_1RB---_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFAD") 0%N 4%N. Qed.
End TM701.

Module TM702.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM702.

Module TM703.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM703.

Module TM704.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM704.

Module TM705.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM705.

Module TM706.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM706.

Module TM707.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM707.

Module TM708.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM708.

Module TM709.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM709.

Module TM710.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM710.

Module TM711.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM711.

Module TM712.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RB---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM712.

Module TM713.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0RD0LD_1RF0RE_1RB1RA_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 0%N 4%N. Qed.
End TM713.

Module TM714.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RB---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM714.

Module TM715.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LB---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM715.

Module TM716.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM716.

Module TM717.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM717.

Module TM718.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM718.

Module TM719.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM719.

Module TM720.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM720.

Module TM721.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM721.

Module TM722.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM722.

Module TM723.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM723.

Module TM724.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM724.

Module TM725.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM725.

Module TM726.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RB---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM726.

Module TM727.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0LF_0RD0LD_1RF0RE_1RB0RA_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 0%N 4%N. Qed.
End TM727.

Module TM728.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0RB---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM728.

Module TM729.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LB---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM729.

Module TM730.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM730.

Module TM731.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1LA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM731.

Module TM732.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_0LA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA0RE_1RB0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 0%N 4%N. Qed.
End TM732.

Module TM733.
Definition tm := TM_from_str "1RB1LC_1RC0LD_0LB1RE_0RA1LD_1RF0LE_1RD---".
Definition tm' := TM_from_str "1RB0LC_0LA1RE_0RD1LC_1RA1LB_1RF0LE_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 4%N. Qed.
End TM733.

Module TM734.
Definition tm := TM_from_str "1RB0LD_1RC0RB_1LA0RA_1LF1LE_0RF---_1RF0LC".
Definition tm' := TM_from_str "1LB1LF_1RB0LC_1LD0RD_1RE0LA_1RC0RE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECAFB") 0%N 4%N. Qed.
End TM734.

Module TM735.
Definition tm := TM_from_str "1RB0LD_1RC0RB_1LA0RA_1LF0LE_1LA---_1RF0LC".
Definition tm' := TM_from_str "1LB0LF_1RB0LC_1LD0RD_1RE0LA_1RC0RE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECAFB") 0%N 4%N. Qed.
End TM735.

Module TM736.
Definition tm := TM_from_str "1RB1LD_1RC0LC_1LA0RA_1RF0LE_1LF---_1LA0LB".
Definition tm' := TM_from_str "1LB0LC_1RC1LE_1RD0LD_1LB0RB_1RA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 0%N 4%N. Qed.
End TM736.

Module TM737.
Definition tm := TM_from_str "1RB1LD_1RC0LD_1LA0RE_0LB0LA_1RA1RF_1LD---".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0LD_0LC0LB_1RB1RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 0%N 4%N. Qed.
End TM737.

Module TM738.
Definition tm := TM_from_str "1RB1LD_1RC0LD_1LA0RE_0LB0LA_1RA0RF_1LE---".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0LD_0LC0LB_1RB0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 0%N 4%N. Qed.
End TM738.

Module TM739.
Definition tm := TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LF0LA_---1RB_0RE1RA".
Definition tm' := TM_from_str "1LB0LF_0RC1RF_---1RD_1RE0RB_1LF0LC_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEACB") 1%N 3%N. Qed.
End TM739.

Module TM740.
Definition tm := TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LE0LA_0RF1RA_---1RB".
Definition tm' := TM_from_str "1LB0LF_0RC1RF_---1RD_1RE0RB_1LF1RE_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 1%N 3%N. Qed.
End TM740.

Module TM741.
Definition tm := TM_from_str "1RB0LC_1RC0RF_0LA1RD_1LE0RA_---1LA_---0RB".
Definition tm' := TM_from_str "1RB0RF_0LC1RD_1RA0LB_1LE0RC_---1LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 4%N. Qed.
End TM741.

Module TM742.
Definition tm := TM_from_str "1RB0LD_1RC---_0LA1RD_0RA1LE_1RF0LF_1LC0RE".
Definition tm' := TM_from_str "1RB---_0LC1RD_1RA0LD_0RC1LE_1RF0LF_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 4%N. Qed.
End TM742.

Module TM743.
Definition tm := TM_from_str "1RB1RD_1RC0LF_0LA0LE_0RE---_1RF0RA_1LB0LF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0LE0LD_1RA0RE_1RB1RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFDA") 0%N 4%N. Qed.
End TM743.

Module TM744.
Definition tm := TM_from_str "1RB0LC_1LA0RD_1LB0LF_0LB0RE_1RD0RE_1LC---".
Definition tm' := TM_from_str "1LB0RC_1RA0LD_0LA0RE_1LA0LF_1RC0RE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BADCEF") 1%N 4%N. Qed.
End TM744.

Module TM745.
Definition tm := TM_from_str "1RB---_0LC1LD_1LF1RD_0RE0RA_1RC0LA_0RB0LF".
Definition tm' := TM_from_str "1LB1RD_0RC0LB_0LA1LD_0RE0RF_1RA0LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCADEB") 0%N 5%N. Qed.
End TM745.

Module TM746.
Definition tm := TM_from_str "1RB1RC_0LC---_1LF1RD_1RE0RA_1LD0LC_0LA0LF".
Definition tm' := TM_from_str "1LB0LC_1RA0RD_1LE1RB_1RF1RC_0LD0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DFCBAE") 2%N 3%N. Qed.
End TM746.

Module TM747.
Definition tm := TM_from_str "1RB---_0LC1RA_1LD0LD_0RB0RE_1RF1LB_1RC0RD".
Definition tm' := TM_from_str "1LB0LB_0RC0RE_0LA1RD_1RC---_1RF1LC_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCABEF") 5%N 0%N. Qed.
End TM747.

Module TM748.
Definition tm := TM_from_str "1RB0RC_0LC0RF_0RD0LB_1LE1RA_1RD0RC_1LD---".
Definition tm' := TM_from_str "1LB1RC_1RA0RE_1RD0RE_0LE0RF_0RA0LD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 5%N 0%N. Qed.
End TM748.

Module TM749.
Definition tm := TM_from_str "1RB0RC_0LC0RF_0RD0LB_1LE1RA_1RD0RC_1LD---".
Definition tm' := TM_from_str "1RB0RC_1LA1RE_0RB0LD_0LC0RF_1RD0RC_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCBAF") 2%N 3%N. Qed.
End TM749.

Module TM750.
Definition tm := TM_from_str "1RB---_0RC0RA_1RD0LA_1LE1RB_0RF0LE_0LD1LB".
Definition tm' := TM_from_str "1LB1RD_0RC0LB_0LA1LD_0RE0RF_1RA0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 0%N 5%N. Qed.
End TM750.

Module TM751.
Definition tm := TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_1RE1RD".
Definition tm' := TM_from_str "1RB1RC_0LC0RE_0RD0LB_1RE1LF_0RF---_1LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFCBA") 0%N 5%N. Qed.
End TM751.

Module TM752.
Definition tm := TM_from_str "1RB---_0RC0LF_1LD0RD_1LE0RC_1RD1LA_1LB0LB".
Definition tm' := TM_from_str "1LB0RC_1RA1LD_1LA0RA_1RE---_0RC0LF_1LE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 2%N 3%N. Qed.
End TM752.

Module TM753.
Definition tm := TM_from_str "1RB0LB_0RC---_0RD0LE_0RE1LD_1LF0LA_1LC0LF".
Definition tm' := TM_from_str "1LB0LA_0RC0LD_0RD1LC_1LA0LE_1RF0LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 0%N 5%N. Qed.
End TM753.

Module TM754.
Definition tm := TM_from_str "1RB1LF_0RC0RA_0LD0RB_0LE0LC_1LA0RF_1LC---".
Definition tm' := TM_from_str "1LB---_0LC0RF_0LD0LB_1LE0RA_1RF1LA_0RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 5%N 0%N. Qed.
End TM754.

Module TM755.
Definition tm := TM_from_str "1RB0LD_1LC1RF_---1LD_1LE0LC_0RB1LA_0LF0RA".
Definition tm' := TM_from_str "1LB0LF_0RC1LE_1LF1RD_0LD0RE_1RC0LA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECFABD") 0%N 5%N. Qed.
End TM755.

Module TM756.
Definition tm := TM_from_str "1RB1RF_1LC0LE_0LE0RD_1RA1LC_1RE0LC_0RA---".
Definition tm' := TM_from_str "1LB0LC_0LC0RD_1RC0LB_1RE1LB_1RA1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABDCF") 4%N 1%N. Qed.
End TM756.

Module TM757.
Definition tm := TM_from_str "1RB0LB_1LC1LB_0LA0RD_0RE0LD_1RF---_0RB1RC".
Definition tm' := TM_from_str "1RB---_0RC1RD_1LD1LC_0LE0RF_1RC0LC_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDFAB") 5%N 0%N. Qed.
End TM757.

Module TM758.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1RE0RD_0LB1LD_0LD1RC_---0LE".
Definition tm' := TM_from_str "1RB0RC_0LC1RA_0LD1LC_1LA0RE_1RD0RF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDACBF") 3%N 2%N. Qed.
End TM758.

Module TM759.
Definition tm := TM_from_str "1RB---_1LC0RA_0LD0RD_1RF1LE_1RC0LE_1LE1RB".
Definition tm' := TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA1RE_1LB0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEBCAD") 3%N 2%N. Qed.
End TM759.

Module TM760.
Definition tm := TM_from_str "1RB---_1LC0RA_0LD0RD_1RF1LE_0LB1LD_1RC0RF".
Definition tm' := TM_from_str "1RB0RA_0LC0RC_1RA1LD_0LE1LC_1LB0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEBCDA") 3%N 2%N. Qed.
End TM760.

Module TM761.
Definition tm := TM_from_str "1RB0LB_1LC1LB_0LA0RD_0RF1RE_0RB1RC_1RE---".
Definition tm' := TM_from_str "1RB---_0RC1RD_1LD1LC_0LE0RF_1RC0LC_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDFBA") 4%N 1%N. Qed.
End TM761.

Module TM762.
Definition tm := TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LA_0LC1LF_0RB---".
Definition tm' := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB1LF_1LC0LC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABEDF") 0%N 5%N. Qed.
End TM762.

Module TM763.
Definition tm := TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LA_0LC0LF_0RC---".
Definition tm' := TM_from_str "1LB0RD_0RC0LE_1RA0LD_0LB0LF_1LC0LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABEDF") 0%N 5%N. Qed.
End TM763.

Module TM764.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_0LD0LF_1LE---".
Definition tm' := TM_from_str "1LB---_0LC0LA_1LD1RE_1RE1LB_1LF0RE_0RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFCBA") 3%N 2%N. Qed.
End TM764.

Module TM765.
Definition tm := TM_from_str "1RB1RE_1LC0LF_1RA0LD_0RC0LB_1RC---_1LC0RE".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_0RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEBFDA") 4%N 1%N. Qed.
End TM765.

Module TM766.
Definition tm := TM_from_str "1RB1RD_1LC1RD_1RC0LD_0LE0RF_0LC0RF_0RA---".
Definition tm' := TM_from_str "1LB1RC_1RB0LC_0LF0RD_0RE---_1RA1RC_0LB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCFD") 0%N 5%N. Qed.
End TM766.

Module TM767.
Definition tm := TM_from_str "1RB1RD_1LC1RD_1RC0LD_0LE0RF_0LC0RB_0RA---".
Definition tm' := TM_from_str "1LB1RC_1RB0LC_0LF0RD_0RE---_1RA1RC_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCFD") 0%N 5%N. Qed.
End TM767.

Module TM768.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LA0LD_0LE---_0LB1RF_1LA0RF".
Definition tm' := TM_from_str "1LB0RA_1RC1LA_1LE0RD_0LC1RA_1LB0LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEFDA") 1%N 4%N. Qed.
End TM768.

Module TM769.
Definition tm := TM_from_str "1RB1LF_1LC0RE_0RA0LD_0LE---_0LB1RF_1LA0RF".
Definition tm' := TM_from_str "1LB0RA_1RC1LA_1LE0RD_0LC1RA_0RB0LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEFDA") 1%N 4%N. Qed.
End TM769.

Module TM770.
Definition tm := TM_from_str "1RB0RA_1LC0RD_0LD0LD_1RE0LF_1RF---_1LB1RA".
Definition tm' := TM_from_str "1LB0RC_0LC0LC_1RD0LE_1RE---_1LA1RF_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 3%N 2%N. Qed.
End TM770.

Module TM771.
Definition tm := TM_from_str "1RB1LB_1LC1RB_1LF0LD_1RE1LD_1LE0RB_---0LA".
Definition tm' := TM_from_str "1RB1LA_1LB0RC_1LD1RC_1LE0LA_---0LF_1RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 1%N 4%N. Qed.
End TM771.

Module TM772.
Definition tm := TM_from_str "1RB1RE_1LC---_1LD1RC_1RC0RA_1LF1RD_0LA0LF".
Definition tm' := TM_from_str "1LB1RA_1RA0RC_1RF1RD_1LE1RB_0LC0LE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFABDE") 3%N 2%N. Qed.
End TM772.

Module TM773.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RC0LA_1RF0RC_---0RB".
Definition tm' := TM_from_str "1LB1RA_1RA0LC_1RD1LC_1LA1RE_1RF0RA_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 3%N 2%N. Qed.
End TM773.

Module TM774.
Definition tm := TM_from_str "1RB0RA_1LC1RE_0LD0LC_0RE0RF_0RA---_1RF1RA".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_0RD0RF_0RE---_1RA0RE_1RF1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 0%N 5%N. Qed.
End TM774.

Module TM775.
Definition tm := TM_from_str "1RB---_1LC0LB_1RD1RB_1LF1RE_0RC0RE_1LA1LD".
Definition tm' := TM_from_str "1LB0LA_1RC1RA_1LE1RD_0RB0RD_1LF1LC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 5%N 0%N. Qed.
End TM775.

Module TM776.
Definition tm := TM_from_str "1RB---_1LC0LB_1RD1RB_1LF1RE_0RC0RE_0LA1LD".
Definition tm' := TM_from_str "1LB0LA_1RC1RA_1LE1RD_0RB0RD_0LF1LC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 5%N 0%N. Qed.
End TM776.

Module TM777.
Definition tm := TM_from_str "1RB1LF_1LC0RD_1LA1RB_1LE0RC_0LB1LD_1LD---".
Definition tm' := TM_from_str "1LB1RC_1RC1LF_1LA0RD_1LE0RA_0LC1LD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 3%N 2%N. Qed.
End TM777.

Module TM778.
Definition tm := TM_from_str "1RB1LF_1LC0RD_1LA1RB_1LE0RC_0LB0RA_1LD---".
Definition tm' := TM_from_str "1LB1RC_1RC1LF_1LA0RD_1LE0RA_0LC0RB_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 3%N 2%N. Qed.
End TM778.

Module TM779.
Definition tm := TM_from_str "1RB0LF_1LC0RD_1LA1RB_1LE0RC_0LB1LD_1RD---".
Definition tm' := TM_from_str "1LB1RC_1RC0LF_1LA0RD_1LE0RA_0LC1LD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 3%N 2%N. Qed.
End TM779.

Module TM780.
Definition tm := TM_from_str "1RB1LF_1LC1RD_1LA0LB_1LD0RE_1RD1RB_0LE---".
Definition tm' := TM_from_str "1RB1RC_1LB0RA_1LD1RB_1LE0LC_1RC1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDBAF") 1%N 4%N. Qed.
End TM780.

Module TM781.
Definition tm := TM_from_str "1RB1LF_1LC1RD_1LA0LB_1LD0RE_1RD1RB_1LC---".
Definition tm' := TM_from_str "1RB1RC_1LB0RA_1LD1RB_1LE0LC_1RC1LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDBAF") 1%N 4%N. Qed.
End TM781.

Module TM782.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1LD0LB_1RE1RC_---1RF_1RC1RD".
Definition tm' := TM_from_str "1RB1RC_1LC0LD_1RF1RB_1LB0RE_1RD0RA_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDBCFA") 0%N 5%N. Qed.
End TM782.

Module TM783.
Definition tm := TM_from_str "1RB0LD_1LC0LE_1LA1RA_1LF0RE_1RD1RE_---0LB".
Definition tm' := TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF1RF_1RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEBAC") 5%N 0%N. Qed.
End TM783.

Module TM784.
Definition tm := TM_from_str "1RB1RC_1LC0LC_1LD0RA_1RC0LE_0LF---_1LC1LF".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_0LD---_1LB1LD_1RF1RB_1LB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBACD") 4%N 1%N. Qed.
End TM784.

Module TM785.
Definition tm := TM_from_str "1RB1RC_1LC1LA_1LD0RA_1RC0LE_0LF---_0RB1LB".
Definition tm' := TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1LE_1LB1LF_1RE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEBACD") 4%N 1%N. Qed.
End TM785.

Module TM786.
Definition tm := TM_from_str "1RB1LD_1LC0RB_0RE0RA_0LE0LF_1LA1RB_1LD---".
Definition tm' := TM_from_str "1LB---_0LC0LA_1LD1RE_1RE1LB_1LF0RE_0RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBCA") 4%N 1%N. Qed.
End TM786.

Module TM787.
Definition tm := TM_from_str "1RB1RD_1LC---_0LF0RA_0RE1RC_1LC1LE_1RD0LE".
Definition tm' := TM_from_str "1RB0LC_0RC1RD_1LD1LC_0LA0RE_1RF1RB_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFDBCA") 4%N 1%N. Qed.
End TM787.

Module TM788.
Definition tm := TM_from_str "1RB1RD_1LC---_0LF0RA_0RE1RC_1LC1LB_1RD0LE".
Definition tm' := TM_from_str "1RB0LC_0RC1RD_1LD1LE_0LA0RF_1LD---_1RE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEDBCA") 4%N 1%N. Qed.
End TM788.

Module TM789.
Definition tm := TM_from_str "1RB1RD_1LC0LD_1LE0RA_1LB0RA_1RD0LF_1LC---".
Definition tm' := TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA0RE_1RC1RB_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDBAF") 4%N 1%N. Qed.
End TM789.

Module TM790.
Definition tm := TM_from_str "1RB1RD_1LC1LF_0LE0RA_0RB1RC_1RD0LB_1LC---".
Definition tm' := TM_from_str "1RB0LC_0RC1RD_1LD1LE_0LA0RF_1LD---_1RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDBAE") 4%N 1%N. Qed.
End TM790.

Module TM791.
Definition tm := TM_from_str "1RB1LE_1RC0LC_1LD0RF_---0LA_1LB1LA_0LB0RE".
Definition tm' := TM_from_str "1LB1LF_1RC0LC_1LE0RD_0LB0RA_---0LF_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCEAD") 1%N 4%N. Qed.
End TM791.

Module TM792.
Definition tm := TM_from_str "1RB1LE_1RC1RF_1LD1RB_0RE0LA_0LA0RD_---0LE".
Definition tm' := TM_from_str "1LB1RE_0RC0LD_0LD0RB_1RE1LC_1RA1RF_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 5%N. Qed.
End TM792.

Module TM793.
Definition tm := TM_from_str "1RB1LE_1RC0RF_1LD1RB_0RE0LA_0LA0RD_---0RE".
Definition tm' := TM_from_str "1LB1RE_0RC0LD_0LD0RB_1RE1LC_1RA0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 5%N. Qed.
End TM793.

Module TM794.
Definition tm := TM_from_str "1RB0LB_1RC1LC_1LD1RE_1RF0LA_1RD0RA_---1RC".
Definition tm' := TM_from_str "1LB1RF_1RC0LD_---1RA_1RE0LE_1RA1LA_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABFC") 2%N 3%N. Qed.
End TM794.

Module TM795.
Definition tm := TM_from_str "1RB1RE_1RC---_1LD1RC_1RC0RA_1LF1RD_0LA0LF".
Definition tm' := TM_from_str "1LB1RA_1RA0RC_1RF1RD_1LE1RB_0LC0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFABDE") 2%N 3%N. Qed.
End TM795.

Module TM796.
Definition tm := TM_from_str "1RB0RF_1RC0RD_1LD1LB_1RE0LC_0LA0RA_0RE---".
Definition tm' := TM_from_str "1RB0LF_0LC0RC_1RE0RD_0RB---_1RF0RA_1LA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEFABD") 0%N 5%N. Qed.
End TM796.

Module TM797.
Definition tm := TM_from_str "1RB0LE_1RC0RF_1LD0RB_0RA0LC_0LD1LA_1RA---".
Definition tm' := TM_from_str "1LB0RE_0RC0LA_1RE0LD_0LB1LC_1RA0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 0%N 5%N. Qed.
End TM797.

Module TM798.
Definition tm := TM_from_str "1RB0LB_1RC0RB_1LD0RA_0RE0LC_0RA0LF_0LE---".
Definition tm' := TM_from_str "1LB0RE_0RC0LA_0RE0LD_0LC---_1RF0LF_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 0%N 5%N. Qed.
End TM798.

Module TM799.
Definition tm := TM_from_str "1RB0LA_1RC1RC_1LD0RC_1LE0LD_1LA1LF_---1LC".
Definition tm' := TM_from_str "1LB1LF_1RC0LB_1RD1RD_1LE0RD_1LA0LE_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 2%N 3%N. Qed.
End TM799.

Module TM800.
Definition tm := TM_from_str "1RB1LA_1RC0RC_1LD1RC_1LB1LE_1LF0LA_---1LD".
Definition tm' := TM_from_str "1LB1LD_1RC0RC_1LA1RC_1LF0LE_1RB1LE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 2%N 3%N. Qed.
End TM800.

Module TM801.
Definition tm := TM_from_str "1RB1LA_1RC0RC_1LD1RC_1LB1LE_1LF0LA_---0LC".
Definition tm' := TM_from_str "1LB1LD_1RC0RC_1LA1RC_1LF0LE_1RB1LE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 2%N 3%N. Qed.
End TM801.

Module TM802.
Definition tm := TM_from_str "1RB1RE_1RC---_0RD1RA_0LD0LA_1LD0RF_0RE1RC".
Definition tm' := TM_from_str "1RB---_0RC1RD_0LC0LD_1RA1RE_1LC0RF_0RE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 5%N. Qed.
End TM802.

Module TM803.
Definition tm := TM_from_str "1RB0LE_1RC---_0RD0RF_1RE0RA_1LF1RC_1LD0LF".
Definition tm' := TM_from_str "1LB0LA_1RC0RE_1LA1RD_0RB0RA_1RF0LC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFDBCA") 2%N 3%N. Qed.
End TM803.

Module TM804.
Definition tm := TM_from_str "1RB1RF_1RC0RE_0LD---_1LF0LB_1RD0RA_1RB1LD".
Definition tm' := TM_from_str "1RB0RE_1LC0LD_1RD1LB_1RF0RA_1RD1RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDFBAC") 5%N 0%N. Qed.
End TM804.

Module TM805.
Definition tm := TM_from_str "1RB---_1RC1RF_0LD1RE_0RA0LC_1LD0RD_0RC1RF".
Definition tm' := TM_from_str "1RB1RF_0LC1RE_0RD0LB_1RA---_1LC0RC_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 5%N. Qed.
End TM805.

Module TM806.
Definition tm := TM_from_str "1RB---_1RC1LF_0LD1RE_0RA0LC_1LD0RD_0RC1RF".
Definition tm' := TM_from_str "1RB1LF_0LC1RE_0RD0LB_1RA---_1LC0RC_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 5%N. Qed.
End TM806.

Module TM807.
Definition tm := TM_from_str "1RB0RF_1RC---_0LD1RE_0RA0LC_1LD1RA_0RB1RF".
Definition tm' := TM_from_str "1RB---_0LC1RE_0RD0LB_1RA0RF_1LC1RD_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 5%N. Qed.
End TM807.

Module TM808.
Definition tm := TM_from_str "1RB0RA_1RC1RE_0LD1LC_0RA0LC_0RF1RD_1RA---".
Definition tm' := TM_from_str "1RB1RE_0LC1LB_0RD0LB_1RA0RD_0RF1RC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 0%N 5%N. Qed.
End TM808.

Module TM809.
Definition tm := TM_from_str "1RB---_1RC1RD_0LD0RF_1LE0LD_1RF0LC_0RB0RA".
Definition tm' := TM_from_str "1LB0LA_1RC0LF_0RE0RD_1RE---_1RF1RA_0LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 5%N 0%N. Qed.
End TM809.

Module TM810.
Definition tm := TM_from_str "1RB0RA_1RC1RD_0LD0RF_1LE0LD_1RA0LC_0RB---".
Definition tm' := TM_from_str "1LB0LA_1RC0LE_1RD0RC_1RE1RA_0LA0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 5%N 0%N. Qed.
End TM810.

Module TM811.
Definition tm := TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0LD_---1LF_1LF1LD".
Definition tm' := TM_from_str "1LB0LA_1RC1LD_1RD0RC_0LA0LE_---1LF_1LF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 5%N 0%N. Qed.
End TM811.

Module TM812.
Definition tm := TM_from_str "1RB0LE_1RC0RA_0LD0RB_1LA0LD_1LD0RF_1RE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LE_1RD0RB_0LA0RC_1LA0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 5%N 0%N. Qed.
End TM812.

Module TM813.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD0RE_1LA0LD_0RF---_1RC1RD".
Definition tm' := TM_from_str "1LB0LA_1RC0LD_1RD0RB_0LA0RE_0RF---_1RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 5%N 0%N. Qed.
End TM813.

Module TM814.
Definition tm := TM_from_str "1RB0LE_1RC0RF_0LD---_1LE1LD_1RF0LD_0RA0LB".
Definition tm' := TM_from_str "1LB1LA_1RC0LA_0RE0LD_1RF0RC_1RD0LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDFABC") 0%N 5%N. Qed.
End TM814.

Module TM815.
Definition tm := TM_from_str "1RB1RF_1RC0RF_0LD1RA_0RE1LD_---0LA_0RB0LC".
Definition tm' := TM_from_str "1RB0RF_0LC1RE_0RD1LC_---0LE_1RA1RF_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 0%N 5%N. Qed.
End TM815.

Module TM816.
Definition tm := TM_from_str "1RB1LC_1RC0RF_0LD0RD_---0LE_1LA0RB_1RA1LE".
Definition tm' := TM_from_str "1RB0RF_0LC0RC_---0LD_1LE0RA_1RA1LB_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 5%N 0%N. Qed.
End TM816.

Module TM817.
Definition tm := TM_from_str "1RB1RE_1RC---_0LD1RA_0RB0RE_0LF0RD_0LA1LF".
Definition tm' := TM_from_str "1RB---_0LC1RF_0RA0RD_0LE0RC_0LF1LE_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 0%N 5%N. Qed.
End TM817.

Module TM818.
Definition tm := TM_from_str "1RB0LA_1RC1RC_0LD0RB_1LA1RE_1RF---_0RC1RD".
Definition tm' := TM_from_str "1LB1RE_1RC0LB_1RD1RD_0LA0RC_1RF---_0RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 2%N 3%N. Qed.
End TM818.

Module TM819.
Definition tm := TM_from_str "1RB0LB_1RC1LB_0LB1RD_1RF0RE_1LA1RE_---1RC".
Definition tm' := TM_from_str "1LB1RA_1RC0LC_1RD1LC_0LC1RE_1RF0RA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 3%N 2%N. Qed.
End TM819.

Module TM820.
Definition tm := TM_from_str "1RB0LB_1RC1LB_0LB1RD_0RF0RE_1LA1RE_---0LA".
Definition tm' := TM_from_str "1LB1RA_1RC0LC_1RD1LC_0LC1RE_0RF0RA_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 3%N 2%N. Qed.
End TM820.

Module TM821.
Definition tm := TM_from_str "1RB0LD_1RC0LA_1LA1RF_0LA1RE_1LB---_0RA0RD".
Definition tm' := TM_from_str "1LB1RF_1RC0LD_1RA0LB_0LB1RE_1LC---_0RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 0%N 5%N. Qed.
End TM821.

Module TM822.
Definition tm := TM_from_str "1RB0LD_1RC0LF_1LA1RF_0LA0RE_1LD---_0RA0RD".
Definition tm' := TM_from_str "1LB1RD_1RC0LE_1RA0LD_0RB0RE_0LB0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCAEFD") 0%N 5%N. Qed.
End TM822.

Module TM823.
Definition tm := TM_from_str "1RB0LD_1RC1RC_1LA1RF_0LA0RE_1LD---_0RA0RD".
Definition tm' := TM_from_str "1LB1RF_1RC0LD_1RA1RA_0LB0RE_1LD---_0RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 2%N 3%N. Qed.
End TM823.

Module TM824.
Definition tm := TM_from_str "1RB0LD_1RC0LA_1LA1RF_0LA0RE_1LD---_0RA0RD".
Definition tm' := TM_from_str "1LB1RF_1RC0LD_1RA0LB_0LB0RE_1LD---_0RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 0%N 5%N. Qed.
End TM824.

Module TM825.
Definition tm := TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LC1LD_0LB1RE_---1RB".
Definition tm' := TM_from_str "1LB1RF_1RC0LE_1RA0RD_0LC1RD_1LA1LE_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCAEDF") 1%N 4%N. Qed.
End TM825.

Module TM826.
Definition tm := TM_from_str "1RB1LD_1RC1RC_1LA1RE_0LA0RB_1LF1RF_---1RD".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA1RA_0LB0RC_1LF1RF_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 2%N 3%N. Qed.
End TM826.

Module TM827.
Definition tm := TM_from_str "1RB1LD_1RC1RC_1LA1RE_0LA0RB_0RB1RF_---1RD".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA1RA_0LB0RC_0RC1RF_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 2%N 3%N. Qed.
End TM827.

Module TM828.
Definition tm := TM_from_str "1RB0LB_1RC0RD_0LA---_1RE1LA_1LF0RA_1LA0LE".
Definition tm' := TM_from_str "1RB1LD_1LC0RD_1LD0LB_1RE0LE_1RF0RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 5%N 0%N. Qed.
End TM828.

Module TM829.
Definition tm := TM_from_str "1RB0LD_1RC1LB_0LA1RF_1LA0RE_1RD1LC_---0RA".
Definition tm' := TM_from_str "1RB1LE_1LC0RA_1RD0LB_1RE1LD_0LC1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBAF") 5%N 0%N. Qed.
End TM829.

Module TM830.
Definition tm := TM_from_str "1RB1LD_1RC0RA_0LA0LF_0RB1LE_0LD---_1RD1LC".
Definition tm' := TM_from_str "1RB0RC_0LC0LF_1RA1LD_0RA1LE_0LD---_1RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 5%N. Qed.
End TM830.

Module TM831.
Definition tm := TM_from_str "1RB1LD_1RC1RA_0LA0RA_0RC0LE_1RC0LF_---0LA".
Definition tm' := TM_from_str "1RB0LF_0LC0RC_1RE1LD_0RB0LA_1RB1RC_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEBDAF") 0%N 5%N. Qed.
End TM831.

Module TM832.
Definition tm := TM_from_str "1RB1LB_0LC1LE_---1LD_1RE1LA_1LF0RF_1RE1RD".
Definition tm' := TM_from_str "1LB0RB_1RA1RC_1RA1LD_1RE1LE_0LF1LA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFCAB") 4%N 2%N. Qed.
End TM832.

Module TM833.
Definition tm := TM_from_str "1RB1RE_0LC0RD_1RC1LD_1RE1RF_1LE0LB_---0RA".
Definition tm' := TM_from_str "1RB1RE_1LB0LC_0LD0RA_1RD1LA_---0RF_1RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 6%N 0%N. Qed.
End TM833.

Module TM834.
Definition tm := TM_from_str "1RB1LD_0LC0RD_1RC1LD_1RE1RF_1LE0LB_---0RA".
Definition tm' := TM_from_str "1RB1RE_1LB0LC_0LD0RA_1RD1LA_---0RF_1RC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 6%N 0%N. Qed.
End TM834.

Module TM835.
Definition tm := TM_from_str "1RB0LF_0RC0LE_1LD1RC_1LB0RE_0RB0LA_---1LD".
Definition tm' := TM_from_str "1LB0RD_0RC0LD_1LA1RC_0RB0LE_1RB0LF_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 0%N 6%N. Qed.
End TM835.

Module TM836.
Definition tm := TM_from_str "1RB0RF_0RC1RA_1LD0RA_1RD0LE_0LD1LB_1RC---".
Definition tm' := TM_from_str "1LB0RE_1RB0LC_0LB1LD_0RA1RE_1RD0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 0%N 6%N. Qed.
End TM836.

Module TM837.
Definition tm := TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE---_1RF1LE_1LE0LC".
Definition tm' := TM_from_str "1LB0LC_1RA1LB_0LF1LD_1RE1LA_0RC0RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECFBA") 5%N 1%N. Qed.
End TM837.

Module TM838.
Definition tm := TM_from_str "1RB1RA_0RC0RF_0LD0RA_1LE1RD_1RC0LC_0RD---".
Definition tm' := TM_from_str "1RB0LB_0LC0RD_1LA1RC_1RE1RD_0RB0RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCAF") 3%N 3%N. Qed.
End TM838.

Module TM839.
Definition tm := TM_from_str "1RB0LF_0RC0LC_0LD0RA_1LE1LA_1RC0LC_0LB---".
Definition tm' := TM_from_str "1RB0LB_0LC0RD_1LA1LD_1RE0LF_0RB0LB_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCAF") 0%N 6%N. Qed.
End TM839.

Module TM840.
Definition tm := TM_from_str "1RB0LA_0RC1LB_0LD1RD_1RE0RF_1RF---_1LB1RA".
Definition tm' := TM_from_str "1LB1RF_0RC1LB_0LD1RD_1RE0RA_1RA---_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 3%N 3%N. Qed.
End TM840.

Module TM841.
Definition tm := TM_from_str "1RB1RD_0RC1LC_0LC1LD_1RE0LD_0RB0RF_1RA---".
Definition tm' := TM_from_str "1RB0LA_0RC0RE_0RD1LD_0LD1LA_1RF---_1RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 2%N 4%N. Qed.
End TM841.

Module TM842.
Definition tm := TM_from_str "1RB0LA_0RC1LB_0LC1RD_1RE0RF_1RF---_1LB1RA".
Definition tm' := TM_from_str "1LB1RF_0RC1LB_0LC1RD_1RE0RA_1RA---_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 4%N 2%N. Qed.
End TM842.

Module TM843.
Definition tm := TM_from_str "1RB1RF_1LC1RE_---1LD_1RE0LB_0LA1RA_0LF0RE".
Definition tm' := TM_from_str "1RB0LE_0LC1RC_1RE1RD_0LD0RB_1LF1RB_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEFABD") 0%N 6%N. Qed.
End TM843.

Module TM844.
Definition tm := TM_from_str "1RB1RF_1LC1RE_---1LD_1RE0LF_0LA1RA_1LC0RE".
Definition tm' := TM_from_str "1RB0LD_0LC1RC_1RF1RD_1LE0RB_---1LA_1LE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFEABD") 2%N 4%N. Qed.
End TM844.

Module TM845.
Definition tm := TM_from_str "1RB1RF_1LC0RC_---1LD_1RE0LF_0LA1RA_1LC0RE".
Definition tm' := TM_from_str "1RB0LD_0LC1RC_1RF1RD_1LE0RB_---1LA_1LE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFEABD") 2%N 4%N. Qed.
End TM845.

Module TM846.
Definition tm := TM_from_str "1RB1RF_1LC1RE_---1LD_1RE0LB_0LA1RA_1LC0RE".
Definition tm' := TM_from_str "1RB0LF_0LC1RC_1RF1RD_1LE0RB_---1LA_1LE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFEABD") 2%N 4%N. Qed.
End TM846.

Module TM847.
Definition tm := TM_from_str "1RB0LE_1LC1RF_---1LD_1RE0LB_0LB1RA_0RE0RD".
Definition tm' := TM_from_str "1RB0LC_0LC1RF_1LE1RD_0RB0RA_---1LA_1RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCEABD") 1%N 5%N. Qed.
End TM847.

Module TM848.
Definition tm := TM_from_str "1RB1LE_1LC1RE_1RD0LC_0LB1RF_0RD0RE_1RA---".
Definition tm' := TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB0RD_1RF---_1RC1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 1%N 5%N. Qed.
End TM848.

Module TM849.
Definition tm := TM_from_str "1RB1RA_1LC0LE_1RD1LB_1LF0RA_1LC1LD_---1LB".
Definition tm' := TM_from_str "1RB1LD_1LC0RE_---1LD_1LA0LF_1RD1RE_1LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABFC") 3%N 3%N. Qed.
End TM849.

Module TM850.
Definition tm := TM_from_str "1RB1RA_1LC0LE_1RD1LB_0LF0RA_1LC1LD_---1RE".
Definition tm' := TM_from_str "1RB1LE_0LC0RF_---1RD_1LA1LB_1LA0LD_1RE1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEABDC") 2%N 4%N. Qed.
End TM850.

Module TM851.
Definition tm := TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RE1LF_1RA0LD_1RC---".
Definition tm' := TM_from_str "1RB---_0LC0LD_1RF1LA_1LB0RE_1RD0RF_1RE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDBCFA") 0%N 6%N. Qed.
End TM851.

Module TM852.
Definition tm := TM_from_str "1RB0LA_1LC1RD_0RE1LA_---0RC_1RF1LF_1RA0LD".
Definition tm' := TM_from_str "1LB1RF_0RC1LE_1RD1LD_1RE0LF_1RA0LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFCD") 0%N 6%N. Qed.
End TM852.

Module TM853.
Definition tm := TM_from_str "1RB0RE_1RC1LB_1RD0LE_0LB0RD_0LF0LA_1LC---".
Definition tm' := TM_from_str "1RB0LD_0LC0RB_1RA1LC_0LF0LE_1RC0RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECABDF") 0%N 6%N. Qed.
End TM853.

Module TM854.
Definition tm := TM_from_str "1RB0RC_1RC---_1RD0RD_0LE0RA_0RF1LE_0LA0LF".
Definition tm' := TM_from_str "1RB0RB_0LC0RE_0RD1LC_0LE0LD_1RF0RA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 0%N 6%N. Qed.
End TM854.

Module TM855.
Definition tm := TM_from_str "1RB0LA_1RC0LA_1RD0RD_0LE0RF_1RB1LE_---0RC".
Definition tm' := TM_from_str "1RB0RB_0LC0RF_1RD1LC_1RA0LE_1RD0LE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 0%N 6%N. Qed.
End TM855.

Module TM856.
Definition tm := TM_from_str "1RB0LA_1RC---_1RD0RD_0LE0RF_1RA1LE_1RD0RC".
Definition tm' := TM_from_str "1RB0RF_0LC0RA_1RD1LC_1RE0LD_1RF---_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBCA") 0%N 6%N. Qed.
End TM856.

Module TM857.
Definition tm := TM_from_str "1RB0LC_1RC---_1LD1RF_1LE0RA_0LA0LA_1RD0RF".
Definition tm' := TM_from_str "1RB---_1LC1RF_1LE0RD_1RA0LB_0LD0LD_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 5%N 1%N. Qed.
End TM857.

Module TM858.
Definition tm := TM_from_str "1RB0LC_1RC0LF_1LD1LE_1LB0LC_0LA0RE_1RE---".
Definition tm' := TM_from_str "1LB0LC_1RC0LF_1LA1LD_0LE0RD_1RB0LC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 0%N 6%N. Qed.
End TM858.

Module TM859.
Definition tm := TM_from_str "1RB0LC_1RC0LF_1LD1LE_1LB0LC_0LA0RE_0LC---".
Definition tm' := TM_from_str "1LB0LC_1RC0LF_1LA1LD_0LE0RD_1RB0LC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 0%N 6%N. Qed.
End TM859.

Module TM860.
Definition tm := TM_from_str "1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0RE_1LD0RB_1RE0LC_1RF0LE_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 5%N 1%N. Qed.
End TM860.

Module TM861.
Definition tm := TM_from_str "1RB0LE_1RC0RA_1LD0RB_1LE0LC_1LB1LF_0LD---".
Definition tm' := TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LA0LC_1RB0LA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 5%N 1%N. Qed.
End TM861.

Module TM862.
Definition tm := TM_from_str "1RB0LA_1RC0RA_1LD0RB_0LE0LC_1LA0LF_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0RF_1LD0RB_0LE0LC_1LF0LA_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 5%N 1%N. Qed.
End TM862.

Module TM863.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD0RB_1LB0LC_1RF0LD_0LF1RA".
Definition tm' := TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LA_0LE1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 5%N 1%N. Qed.
End TM863.

Module TM864.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD0RB_1LB0LC_1RF0LD_1LE1RA".
Definition tm' := TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LA_1LD1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 5%N 1%N. Qed.
End TM864.

Module TM865.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD0RB_1LB0LC_1RF0LD_0LD1RA".
Definition tm' := TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LA_0LA1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 5%N 1%N. Qed.
End TM865.

Module TM866.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD0RB_1LB0LC_1RF0LD_1RB1RA".
Definition tm' := TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LA_1RB1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 5%N 1%N. Qed.
End TM866.

Module TM867.
Definition tm := TM_from_str "1RB0RF_1RC0RE_1LD0RB_1LB0LC_1RA0LD_0LE---".
Definition tm' := TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LA_1RB0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 5%N 1%N. Qed.
End TM867.

Module TM868.
Definition tm := TM_from_str "1RB0LB_1RC0RE_1LD0RB_1LB0LC_1RA1RF_---0LD".
Definition tm' := TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE1RF_1RB0LB_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 5%N 1%N. Qed.
End TM868.

Module TM869.
Definition tm := TM_from_str "1RB0LF_1RC0RB_1LD0RA_1LE0LC_0RB0LD_1LA---".
Definition tm' := TM_from_str "1LB---_1RC0LA_1RD0RC_1LE0RB_1LF0LD_0RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 5%N 1%N. Qed.
End TM869.

Module TM870.
Definition tm := TM_from_str "1RB1RE_1RC0RB_1LD0RA_1LA0LC_1RF0RD_---1RB".
Definition tm' := TM_from_str "1LB0LD_1RC1RE_1RD0RC_1LA0RB_1RF0RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 5%N 1%N. Qed.
End TM870.

Module TM871.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD0RA_1LA0LC_0LD0RF_---0RE".
Definition tm' := TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RB_0LA0RF_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 5%N 1%N. Qed.
End TM871.

Module TM872.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF0LE_---0RD_1LA0LD".
Definition tm' := TM_from_str "1LB1RA_1LC0LF_1LD0LB_1RE0LC_1RA0RD_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABFC") 5%N 1%N. Qed.
End TM872.

Module TM873.
Definition tm := TM_from_str "1RB1LD_1RC0RC_1LD0LE_1LA0LE_1LF0RA_---0LA".
Definition tm' := TM_from_str "1LB0LE_1RC1LA_1RD0RD_1LA0LE_1LF0RB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 5%N 1%N. Qed.
End TM873.

Module TM874.
Definition tm := TM_from_str "1RB---_1RC0RD_1LD1RF_1LE0RE_1RC0LC_1LB0RA".
Definition tm' := TM_from_str "1RB0RC_1LC1RE_1LD0RD_1RB0LB_1LA0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 5%N 1%N. Qed.
End TM874.

Module TM875.
Definition tm := TM_from_str "1RB---_1RC1RE_1LD0LF_0RB0RE_1RF0LC_1LE0RA".
Definition tm' := TM_from_str "1RB1RD_1LC0LE_0RA0RD_1RE0LB_1LD0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 5%N 1%N. Qed.
End TM875.

Module TM876.
Definition tm := TM_from_str "1RB0LA_1RC1LE_0RD1RF_1LE0RE_1LA1RA_---0LE".
Definition tm' := TM_from_str "1LB1RB_1RC0LB_1RD1LA_0RE1RF_1LA0RA_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 0%N 6%N. Qed.
End TM876.

Module TM877.
Definition tm := TM_from_str "1RB0LA_1RC1LE_0RD1RF_1LE0RE_1LA1RA_---1RB".
Definition tm' := TM_from_str "1LB1RB_1RC0LB_1RD1LA_0RE1RF_1LA0RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 0%N 6%N. Qed.
End TM877.

Module TM878.
Definition tm := TM_from_str "1RB1RB_1RC0LE_0RD1LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_0RD1LD_1RA0RE_1RB1RB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 1%N 5%N. Qed.
End TM878.

Module TM879.
Definition tm := TM_from_str "1RB---_1RC0LE_0RD0LD_1RE1RF_1LB0LE_0LF0RA".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RD0LD_1RA1RE_0LE0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDAE") 0%N 6%N. Qed.
End TM879.

Module TM880.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0LA_1RE0RA_1LB0LE_0LD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_0RF0LD_1RB1RE_0LF---_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCFAE") 0%N 6%N. Qed.
End TM880.

Module TM881.
Definition tm := TM_from_str "1RB0LA_1RC---_0LD0LE_1RE1LA_1LA0RF_1RD1RA".
Definition tm' := TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE---_0LA0LB_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 4%N 2%N. Qed.
End TM881.

Module TM882.
Definition tm := TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LE1LB_1LB0LD_1RE---".
Definition tm' := TM_from_str "1RB---_1LC0LE_1RD0LD_0LE0RF_1LB1LC_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEBA") 4%N 2%N. Qed.
End TM882.

Module TM883.
Definition tm := TM_from_str "1RB0RF_1RC0RA_0LD---_1LE0LD_0LF1LD_1LA0RD".
Definition tm' := TM_from_str "1RB0RF_0LC---_1LD0LC_0LE1LC_1LF0RC_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 4%N 2%N. Qed.
End TM883.

Module TM884.
Definition tm := TM_from_str "1RB0LA_1RC0RE_0LD1RF_0RB1LE_1RA1LA_---0RD".
Definition tm' := TM_from_str "1RB0RD_0LC1RF_0RA1LD_1RE1LE_1RA0LE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 0%N 6%N. Qed.
End TM884.

Module TM885.
Definition tm := TM_from_str "1RB0LE_1RC1RB_0LD1RE_---1LE_1LF0RA_1LA1LD".
Definition tm' := TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE1RD_0LF1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 6%N 0%N. Qed.
End TM885.

Module TM886.
Definition tm := TM_from_str "1RB0LF_1RC0RA_0LC1LD_1LE0RD_1LF---_1LA0LE".
Definition tm' := TM_from_str "1LB0RA_1LC---_1LD0LB_1RE0LC_1RF0RD_0LF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 6%N 0%N. Qed.
End TM886.

Module TM887.
Definition tm := TM_from_str "1RB0LE_1RC1RF_0LC1LD_1RE0RA_1LA1RC_0RD---".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_1RF1RD_0RE---_1RA0RB_0LF1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCFEAD") 6%N 0%N. Qed.
End TM887.

Module TM888.
Definition tm := TM_from_str "1RB0LF_1RC0RC_1LB1RD_0RE0RB_1LF---_1LA1LF".
Definition tm' := TM_from_str "1LB---_1LC1LB_1RD0LB_1RE0RE_1LD1RF_0RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 3%N 3%N. Qed.
End TM888.

Module TM889.
Definition tm := TM_from_str "1RB0LC_1LA0LE_0RD0LB_1RA0LA_1RC0RF_1RE---".
Definition tm' := TM_from_str "1LB0LC_1RA0LE_1RE0RD_1RC---_0RF0LA_1RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BAEFCD") 7%N 0%N. Qed.
End TM889.

Module TM890.
Definition tm := TM_from_str "1RB0LC_1LA0LE_0RD0LB_1RA0RE_0RD0RF_1RD---".
Definition tm' := TM_from_str "1LB0LC_1RA0LF_0RE0RD_1RE---_1RB0RC_0RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BAFECD") 7%N 0%N. Qed.
End TM890.

Module TM891.
Definition tm := TM_from_str "1RB1RC_0LC---_1LF1RD_1RE0RA_1LD1RE_0LA0LF".
Definition tm' := TM_from_str "1LB1RA_1RA0RC_1RF1RD_1LE1RB_0LC0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFDBAE") 4%N 3%N. Qed.
End TM891.

Module TM892.
Definition tm := TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE0LF_0LA0RA_1RE---".
Definition tm' := TM_from_str "1RB---_0LC0RC_1RE1LD_1LB0LA_0RF0RE_0LD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEFDBA") 5%N 2%N. Qed.
End TM892.

Module TM893.
Definition tm := TM_from_str "1RB0LE_1LC1RE_1LF1LD_1RE0LE_0RB0RA_---0LD".
Definition tm' := TM_from_str "1RB0LB_0RC0RF_1LD1RB_1LE1LA_---0LA_1RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 6%N 1%N. Qed.
End TM893.

Module TM894.
Definition tm := TM_from_str "1RB0LE_1LC0RC_1LF1LD_1RE0LE_0RB0RA_---0LD".
Definition tm' := TM_from_str "1RB0LB_0RC0RF_1LD0RD_1LE1LA_---0LA_1RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 6%N 1%N. Qed.
End TM894.

Module TM895.
Definition tm := TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LE1LB_0RB0LF_0LC---".
Definition tm' := TM_from_str "1LB1LC_0RC0LF_1LD0RB_1RE0LA_1RC0RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDABF") 6%N 1%N. Qed.
End TM895.

Module TM896.
Definition tm := TM_from_str "1RB1LB_1LC0RF_1LF0LD_1RE0LA_0RF---_1RA0LE".
Definition tm' := TM_from_str "1RB0LD_0RC---_1RD0LB_1RE1LE_1LF0RC_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 6%N 1%N. Qed.
End TM896.

Module TM897.
Definition tm := TM_from_str "1RB1LB_1LC0RF_1LE0LD_1RE0LA_0RF---_1RA0LE".
Definition tm' := TM_from_str "1RB0LD_0RC---_1RD0LB_1RE1LE_1LF0RC_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 6%N 1%N. Qed.
End TM897.

Module TM898.
Definition tm := TM_from_str "1RB1LB_1LC0RF_0LE0LD_1RE0LA_0RF---_1RA0LE".
Definition tm' := TM_from_str "1RB0LD_0RC---_1RD0LB_1RE1LE_1LF0RC_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 6%N 1%N. Qed.
End TM898.

Module TM899.
Definition tm := TM_from_str "1RB1LB_1LC0RF_1LE0LD_1RE0LA_0RF---_1LE1RA".
Definition tm' := TM_from_str "1RB0LD_0RC---_1LB1RD_1RE1LE_1LF0RC_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 4%N 3%N. Qed.
End TM899.

Module TM900.
Definition tm := TM_from_str "1RB1LB_1LC0RF_0LE0LD_1RE0LA_0RF---_1LE1RA".
Definition tm' := TM_from_str "1RB0LD_0RC---_1LB1RD_1RE1LE_1LF0RC_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 4%N 3%N. Qed.
End TM900.

Module TM901.
Definition tm := TM_from_str "1RB---_1LC0RE_0RD0LC_1LE1RD_1LB0RF_0RA0LF".
Definition tm' := TM_from_str "1LB0RD_0RC0LB_1LD1RC_1LA0RE_0RF0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 0%N 7%N. Qed.
End TM901.

Module TM902.
Definition tm := TM_from_str "1RB---_1LC0RE_0RD0LC_1LB1RD_0RA0RF_0LA0LE".
Definition tm' := TM_from_str "1LB0RD_0RC0LB_1LA1RC_0RF0RE_0LF0LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 0%N 7%N. Qed.
End TM902.

Module TM903.
Definition tm := TM_from_str "1RB1LE_1LC1RD_0LA1RB_1RE0RB_0LF0LC_---1LA".
Definition tm' := TM_from_str "1RB0RE_0LC0LF_---1LD_1RE1LB_1LF1RA_0LD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 3%N 4%N. Qed.
End TM903.

Module TM904.
Definition tm := TM_from_str "1RB1LA_1LC1LC_1RD0LB_---1RE_1RF0RC_0LA0RB".
Definition tm' := TM_from_str "1RB0RE_0LC0RD_1RD1LC_1LE1LE_1RF0LD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 2%N 5%N. Qed.
End TM904.

Module TM905.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1RD0LB_0LE1RC_0LB1LE_---0LD".
Definition tm' := TM_from_str "1RB0LD_0LC1RA_0LD1LC_1LA0RE_1RD0RF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 3%N 4%N. Qed.
End TM905.

Module TM906.
Definition tm := TM_from_str "1RB0LD_1RC0RF_1RD0LF_0LA1RE_1LC---_1RA0LA".
Definition tm' := TM_from_str "1LB---_1RC0LD_0LE1RA_1RE0LE_1RF0LC_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCAD") 5%N 2%N. Qed.
End TM906.

Module TM907.
Definition tm := TM_from_str "1RB0LD_1RC0RB_1RD1RE_0LE0RF_1LA0LE_0RC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LE_1RD0RC_1RE1RA_0LA0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 7%N 0%N. Qed.
End TM907.

Module TM908.
Definition tm := TM_from_str "1RB1RE_1RC---_1LD0LE_1RC0RA_1LF1RD_0LA0LF".
Definition tm' := TM_from_str "1LB0LC_1RA0RD_1LE1RB_1RF1RC_0LD0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DFABCE") 2%N 5%N. Qed.
End TM908.

Module TM909.
Definition tm := TM_from_str "1RB1LE_1RC0RD_1LD0LD_0RE0RA_0LC1RF_1RE---".
Definition tm' := TM_from_str "1LB0LB_0RC0RE_0LA1RD_1RC---_1RF1LC_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 0%N 7%N. Qed.
End TM909.

Module TM910.
Definition tm := TM_from_str "1RB0LA_1RC0LC_1LD0RE_1LF1LA_1RD0RB_---1LE".
Definition tm' := TM_from_str "1RB0RE_1LC1LD_---1LA_1RE0LD_1RF0LF_1LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBAC") 3%N 4%N. Qed.
End TM910.

Module TM911.
Definition tm := TM_from_str "1RB0LB_1RC0RD_1LD0LC_0RE1LB_1RA1RF_0RA---".
Definition tm' := TM_from_str "1RB0RC_1LC0LB_0RD1LA_1RF1RE_0RF---_1RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 5%N 2%N. Qed.
End TM911.

Module TM912.
Definition tm := TM_from_str "1RB---_1RC0RD_1LD0LC_0RE1LB_1RA0LF_1RF1RD".
Definition tm' := TM_from_str "1RB0RC_1LC0LB_0RD1LA_1RF0LE_1RE1RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 5%N 2%N. Qed.
End TM912.

Module TM913.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_0LE1LB_0RA0LF_0LA---".
Definition tm' := TM_from_str "1LB0RE_0LC1LE_0RD0LF_1RE0LA_1RA0RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 7%N 0%N. Qed.
End TM913.

Module TM914.
Definition tm := TM_from_str "1RB0RE_1RC1RF_1LD1LC_0LB1LE_1RD0LE_1RA---".
Definition tm' := TM_from_str "1RB1RE_1LC1LB_0LA1LD_1RC0LD_1RF---_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 3%N 4%N. Qed.
End TM914.

Module TM915.
Definition tm := TM_from_str "1RB---_1RC0RA_0RD0LD_1LE1RB_0LF0LE_0RB1LE".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE0RF_0RA0LA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 1%N 6%N. Qed.
End TM915.

Module TM916.
Definition tm := TM_from_str "1RB---_1RC0RA_0RD1RC_1LE1RB_0LF0LE_0RB1LE".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_0RD1LB_1RE0RF_0RA1RE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 2%N 5%N. Qed.
End TM916.

Module TM917.
Definition tm := TM_from_str "1RB0LA_1RC1RA_0RD1RF_1LE0RF_1LA---_0LE1RA".
Definition tm' := TM_from_str "1LB0RF_1LC---_1RD0LC_1RE1RC_0RA1RF_0LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 7%N. Qed.
End TM917.

Module TM918.
Definition tm := TM_from_str "1RB---_1RC0LE_0RD0LF_1RE0LB_1RF1LD_1LD1RA".
Definition tm' := TM_from_str "1RB1LC_1LC1RF_1RA0LD_1RE0LA_0RC0LB_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDECAB") 1%N 6%N. Qed.
End TM918.

Module TM919.
Definition tm := TM_from_str "1RB---_1RC0LE_0RD1RB_1RE0LB_1RF1LD_1LD1RA".
Definition tm' := TM_from_str "1RB1LC_1LC1RF_1RA0LD_1RE0LA_0RC1RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDECAB") 1%N 6%N. Qed.
End TM919.

Module TM920.
Definition tm := TM_from_str "1RB1RF_1RC0RF_0LD1RA_1RE1LD_---1RC_0RB0LC".
Definition tm' := TM_from_str "1RB0RF_0LC1RE_1RD1LC_---1RB_1RA1RF_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 2%N 5%N. Qed.
End TM920.

Module TM921.
Definition tm := TM_from_str "1RB0RE_1RC1RC_0LD1RA_1RB1LD_0RF0LC_0RB---".
Definition tm' := TM_from_str "1RB1RB_0LC1RD_1RA1LC_1RA0RE_0RF0LB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 2%N 5%N. Qed.
End TM921.

Module TM922.
Definition tm := TM_from_str "1RB0LE_1RC1RF_0LC1LD_1RE0RA_1LA1RC_0RD---".
Definition tm' := TM_from_str "1RB1RF_0LB1LC_1RD0RE_1LE1RB_1RA0LD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 2%N 5%N. Qed.
End TM922.

Module TM923.
Definition tm := TM_from_str "1RB0LD_1RC1LA_1LB1RF_0LE0LA_1RA0RE_---1RE".
Definition tm' := TM_from_str "1RB1LC_1LA1RF_1RA0LD_0LE0LC_1RC0RE_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 3%N 4%N. Qed.
End TM923.

Module TM924.
Definition tm := TM_from_str "1RB0LA_1RC1LA_0LB1RD_0RE---_1LC0RF_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_0LA1RD_1RA0LC_0RE---_1LB0RF_0RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 3%N 4%N. Qed.
End TM924.

Module TM925.
Definition tm := TM_from_str "1RB0RC_1RC1LD_0LB0RE_1RA0LD_0RF---_1LC0RD".
Definition tm' := TM_from_str "1RB1LC_0LA0RE_1RD0LC_1RA0RB_0RF---_1LB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 1%N 6%N. Qed.
End TM925.

Module TM926.
Definition tm := TM_from_str "1RB1LD_1RC1RE_1LA0RF_1RA0LD_0RA1RA_---0RE".
Definition tm' := TM_from_str "1RB1RE_1LC0RF_1RA1LD_1RC0LD_0RC1RC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 3%N 4%N. Qed.
End TM926.

Module TM927.
Definition tm := TM_from_str "1RB1LA_1RC1RC_0LA1RD_0RC0RE_0RF0LC_0RB---".
Definition tm' := TM_from_str "1RB1RB_0LC1RD_1RA1LC_0RB0RE_0RF0LB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 2%N 5%N. Qed.
End TM927.

Module TM928.
Definition tm := TM_from_str "1RB0LC_1LA0RC_1RD0LA_1RE0RF_1RA0LB_0RD---".
Definition tm' := TM_from_str "1LB0RC_1RA0LC_1RD0LB_1RE0RF_1RB0LA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BACDEF") 6%N 2%N. Qed.
End TM928.

Module TM929.
Definition tm := TM_from_str "1RB0LB_0LC0RD_1RC1LD_1LE0LA_0RF0LF_---1RA".
Definition tm' := TM_from_str "1LB0LD_0RC0LC_---1RD_1RE0LE_0LF0RA_1RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 8%N 0%N. Qed.
End TM929.

Module TM930.
Definition tm := TM_from_str "1RB1RF_1LC0LD_0LE1RD_1RE1LB_1RA0RC_0RE---".
Definition tm' := TM_from_str "1LB0LE_0LC1RE_1RD0RB_1RA1RF_1RC1LA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABECF") 3%N 5%N. Qed.
End TM930.

Module TM931.
Definition tm := TM_from_str "1RB0LE_1LC---_1LF1RD_1LD0RE_0RD0LB_0LA0LC".
Definition tm' := TM_from_str "1LB1RE_0LC0LA_1RD0LF_1LA---_1LE0RF_0RE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDAEFB") 1%N 7%N. Qed.
End TM931.

Module TM932.
Definition tm := TM_from_str "1RB---_1LC0LF_0RE0LD_1LB1LE_0RC1RF_1LD0RA".
Definition tm' := TM_from_str "1LB0LD_0RC0LE_0RB1RD_1LE0RF_1LA1LC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABECD") 2%N 6%N. Qed.
End TM932.

Module TM933.
Definition tm := TM_from_str "1RB---_1LC0LF_0RE0LD_1LB0LD_---1RF_1LD0RA".
Definition tm' := TM_from_str "1LB0LD_0RC0LE_---1RD_1LE0RF_1LA0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABECD") 3%N 5%N. Qed.
End TM933.

Module TM934.
Definition tm := TM_from_str "1RB0RC_1LC1LA_0RE0LD_1LB0RF_---1RA_1RD1RF".
Definition tm' := TM_from_str "1RB1RA_1LC0RA_1LE1LD_1RC0RE_0RF0LB_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEBFA") 2%N 6%N. Qed.
End TM934.

Module TM935.
Definition tm := TM_from_str "1RB---_1LC0LE_0RD0LD_1LB1RE_1LF0RA_1LB0LD".
Definition tm' := TM_from_str "1LB0LD_0RC0LC_1LA1RD_1LE0RF_1LA0LC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 3%N 5%N. Qed.
End TM935.

Module TM936.
Definition tm := TM_from_str "1RB1RF_1LC0RA_1RC0LD_1LE1LC_0RB0LA_1RE---".
Definition tm' := TM_from_str "1RB---_0RC0LF_1LD0RF_1RD0LE_1LB1LD_1RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEBA") 2%N 6%N. Qed.
End TM936.

Module TM937.
Definition tm := TM_from_str "1RB0LB_1LC1RD_1RF0LD_1LE0RC_1LA1LD_---0RA".
Definition tm' := TM_from_str "1LB1LD_1RC0LC_1LE1RD_1LA0RE_1RF0LD_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEDAF") 2%N 6%N. Qed.
End TM937.

Module TM938.
Definition tm := TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RE0LB_1RC---_1LC0RE".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_1RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEBFDA") 8%N 0%N. Qed.
End TM938.

Module TM939.
Definition tm := TM_from_str "1RB0LA_1LC0RE_0LD1RC_1LA1LB_0RF0RB_---1LD".
Definition tm' := TM_from_str "1LB0RE_0LC1RB_1LD1LA_1RA0LD_0RF0RA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 8%N 0%N. Qed.
End TM939.

Module TM940.
Definition tm := TM_from_str "1RB0LF_1LC0RC_1RD1LC_---1RE_1LD1RA_0RE1LF".
Definition tm' := TM_from_str "1LB0RB_1RC1LB_---1RD_1LC1RE_1RA0LF_0RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 4%N 4%N. Qed.
End TM940.

Module TM941.
Definition tm := TM_from_str "1RB0LF_1LC0RD_1RD0LC_1RE---_1LA1RA_1RD1LA".
Definition tm' := TM_from_str "1RB---_1LC1RC_1RE0LD_1RA1LC_1LF0RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEFABD") 4%N 4%N. Qed.
End TM941.

Module TM942.
Definition tm := TM_from_str "1RB1RC_1LC0RA_1RD0LB_1LF1RE_1RA---_1LC0LF".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_1LA0LC_1RE---_1RF1RA_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABDC") 4%N 4%N. Qed.
End TM942.

Module TM943.
Definition tm := TM_from_str "1RB1LA_1RC0LE_1RD0RD_0LA0RF_0RD0LE_---0RC".
Definition tm' := TM_from_str "1RB0RB_0LC0RF_1RD1LC_1RA0LE_0RB0LE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 0%N 8%N. Qed.
End TM943.

Module TM944.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1RE0LD_1LB0RA".
Definition tm' := TM_from_str "1RB1RF_1LC0LE_1RA0LD_1RD0LB_1LC0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 0%N 8%N. Qed.
End TM944.

Module TM945.
Definition tm := TM_from_str "1RB0LD_1RC1LF_1RD0LB_1LE0RC_---0LF_1LA1LC".
Definition tm' := TM_from_str "1LB1LD_1RC0LE_1RD1LA_1RE0LC_1LF0RD_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 1%N 7%N. Qed.
End TM945.

Module TM946.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1RD0RB_1LE0RC_1RA0LD_---0LB".
Definition tm' := TM_from_str "1LB0RF_1RC0LA_1RD1LC_1RF0RE_---0LD_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDFABE") 1%N 7%N. Qed.
End TM946.

Module TM947.
Definition tm := TM_from_str "1RB1RF_1RC1LA_1LD1RE_0RA0LC_0RD---_0RB1RD".
Definition tm' := TM_from_str "1RB1LD_1LC1RF_0RD0LB_1RA1RE_0RA1RC_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCFE") 7%N 1%N. Qed.
End TM947.

Module TM948.
Definition tm := TM_from_str "1RB---_1RC1LF_1LD0RE_1LB0LC_1LF0RF_1LC0LA".
Definition tm' := TM_from_str "1LB0LC_1RC1LE_1LA0RD_1LE0RE_1LC0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCADE") 0%N 8%N. Qed.
End TM948.

Module TM949.
Definition tm := TM_from_str "1RB0LF_1RC1RA_1LD0RD_0LB0LE_0RB1LD_---1LA".
Definition tm' := TM_from_str "1RB1RE_1LC0RC_0LA0LD_0RA1LC_1RA0LF_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 1%N 7%N. Qed.
End TM949.

Module TM950.
Definition tm := TM_from_str "1RB---_1RC0RB_1LD0RB_0LE0RE_1LB0LF_1LC1LA".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 8%N 0%N. Qed.
End TM950.

Module TM951.
Definition tm := TM_from_str "1RB---_1RC0RB_1LD0RB_0LE0RE_1LB0LF_1LC0LA".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 8%N 0%N. Qed.
End TM951.

Module TM952.
Definition tm := TM_from_str "1RB0RB_1RC0LE_1LD0RB_1RE1LE_1LF1RA_---0LC".
Definition tm' := TM_from_str "1RB1LB_1LC1RE_---0LD_1LA0RF_1RF0RF_1RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFDABC") 7%N 1%N. Qed.
End TM952.

Module TM953.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_---1LA_1LA0LD".
Definition tm' := TM_from_str "1LB1RA_1LC1LF_1LD0LB_1RE0LC_1RA0RD_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABFC") 5%N 3%N. Qed.
End TM953.

Module TM954.
Definition tm := TM_from_str "1RB0LA_1RC1RD_0RD1RE_0LE0RB_1LA1RF_0LA---".
Definition tm' := TM_from_str "1LB1RE_1RC0LB_1RF1RD_0LA0RC_0LB---_0RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCFDAE") 0%N 8%N. Qed.
End TM954.

Module TM955.
Definition tm := TM_from_str "1RB0LC_1RC1RF_0LD0RF_---0LE_1RA1LE_1LA0RB".
Definition tm' := TM_from_str "1LB0RC_1RC0LD_1RD1RA_0LE0RA_---0LF_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 8%N 0%N. Qed.
End TM955.

Module TM956.
Definition tm := TM_from_str "1RB0RF_1RC0RA_0LD0LC_---1LE_1LF0LE_1RA0LB".
Definition tm' := TM_from_str "1RB0RF_0LC0LB_---1LD_1LE0LD_1RF0LA_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 1%N 7%N. Qed.
End TM956.

Module TM957.
Definition tm := TM_from_str "1RB---_1RC1LB_1LB0LD_1LA1LE_1RF1LC_0RD0RF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE---_1RF1LE_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFCAB") 3%N 5%N. Qed.
End TM957.

Module TM958.
Definition tm := TM_from_str "1RB0LB_1RC0LD_1LB1RE_1LF0RE_1RA---_0LA0LB".
Definition tm' := TM_from_str "1LB0RF_0LC0LD_1RD0LD_1RE0LA_1LD1RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEAFB") 8%N 0%N. Qed.
End TM958.

Module TM959.
Definition tm := TM_from_str "1RB---_1RC0LD_0LB0RE_1RE1LD_1RA0LF_0RB0LB".
Definition tm' := TM_from_str "1RB0LC_0LA0RD_1RD1LC_1RE0LF_1RA---_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 8%N 0%N. Qed.
End TM959.

Module TM960.
Definition tm := TM_from_str "1RB0LD_1RC0LE_1LA0LF_0RF0LC_---1LB_0RA1RF".
Definition tm' := TM_from_str "1RB0LF_1LC0LE_1RA0LD_0RE0LB_0RC1RE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDFE") 0%N 8%N. Qed.
End TM960.

Module TM961.
Definition tm := TM_from_str "1RB0LD_1RC0RE_1LA0LD_0LC0RB_1RA1RF_1RD---".
Definition tm' := TM_from_str "1RB0RE_1LC0LD_1RA0LD_0LB0RA_1RC1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 8%N 0%N. Qed.
End TM961.

Module TM962.
Definition tm := TM_from_str "1RB0RD_1RC1LB_1LA0RF_1LE1RD_---1LF_1LD0LB".
Definition tm' := TM_from_str "1LB0RD_1RC0RE_1RA1LC_1LE0LC_1LF1RE_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCAEFD") 1%N 7%N. Qed.
End TM962.

Module TM963.
Definition tm := TM_from_str "1RB1LD_1RC0LF_1LA0RA_0RC0LE_1LA0LA_---1LB".
Definition tm' := TM_from_str "1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 8%N. Qed.
End TM963.

Module TM964.
Definition tm := TM_from_str "1RB1LD_1RC0LE_1LA0RA_0RC0RB_0LB1LF_0LA---".
Definition tm' := TM_from_str "1RB0LE_1LC0RC_1RA1LD_0RB0RA_0LA1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 8%N. Qed.
End TM964.

Module TM965.
Definition tm := TM_from_str "1RB1RD_1RC0RA_1LA0RF_0RE0LD_1LC0RA_1LD---".
Definition tm' := TM_from_str "1RB0RC_1LC0RF_1RA1RD_0RE0LD_1LB0RC_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 5%N 3%N. Qed.
End TM965.

Module TM966.
Definition tm := TM_from_str "1RB1RD_1RC0RA_1LA0RF_0RE0LD_1LC0RA_0RA---".
Definition tm' := TM_from_str "1RB0RC_1LC0RF_1RA1RD_0RE0LD_1LB0RC_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 5%N 3%N. Qed.
End TM966.

Module TM967.
Definition tm := TM_from_str "1RB1LA_1RC0LD_0LA0RD_0LC0RE_1LC0RF_---1RB".
Definition tm' := TM_from_str "1LB0RF_0LC0RE_1RD1LC_1RB0LE_0LB0RA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBEAF") 2%N 6%N. Qed.
End TM967.

Module TM968.
Definition tm := TM_from_str "1RB1LB_0LC0RE_0RA1LD_1LC0RF_0LB0RD_---0RA".
Definition tm' := TM_from_str "1LB0RF_0RC1LA_1RD1LD_0LB0RE_0LD0RA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBAEF") 1%N 8%N. Qed.
End TM968.

Module TM969.
Definition tm := TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE---_0LA1LE_1RE1LC".
Definition tm' := TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 4%N 5%N. Qed.
End TM969.

Module TM970.
Definition tm := TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE0LF_0LA1LE_1RE---".
Definition tm' := TM_from_str "1RB---_0LC1LB_1RE1LD_1LB0LA_0RF0RE_0LD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEFDBA") 5%N 4%N. Qed.
End TM970.

Module TM971.
Definition tm := TM_from_str "1RB1LC_1LC1RE_1LF1LD_1RE0LE_0RB0RA_---0LD".
Definition tm' := TM_from_str "1RB0LB_0RC0RF_1LD1RB_1LE1LA_---0LA_1RC1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 6%N 3%N. Qed.
End TM971.

Module TM972.
Definition tm := TM_from_str "1RB1LC_1LC0RC_1LF1LD_1RE0LE_0RB0RA_---0LD".
Definition tm' := TM_from_str "1RB0LB_0RC0RF_1LD0RD_1LE1LA_---0LA_1RC1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 6%N 3%N. Qed.
End TM972.

Module TM973.
Definition tm := TM_from_str "1RB---_1LC1RE_1RD0RD_0LB1RC_1LF0LB_0LA0LE".
Definition tm' := TM_from_str "1LB0LD_0LC0LA_1RD---_1LE1RA_1RF0RF_0LD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 1%N 8%N. Qed.
End TM973.

Module TM974.
Definition tm := TM_from_str "1RB0RF_1LC1RA_0RB0RD_1RC1LE_0LD0LC_0LE---".
Definition tm' := TM_from_str "1RB1LE_0RC0RA_1LB1RD_1RC0RF_0LA0LB_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCBAEF") 6%N 3%N. Qed.
End TM974.

Module TM975.
Definition tm := TM_from_str "1RB0RA_1LC0LE_1RF0LD_1RA---_1RD1LF_1LF1LB".
Definition tm' := TM_from_str "1RB0LE_1LB1LC_1LA0LD_1RE1LB_1RF---_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCAEDB") 7%N 2%N. Qed.
End TM975.

Module TM976.
Definition tm := TM_from_str "1RB1LB_1LC0RF_1LE0LD_1RE0LA_0RF---_1RA1RA".
Definition tm' := TM_from_str "1RB0LD_0RC---_1RD1RD_1RE1LE_1LF0RC_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 6%N 3%N. Qed.
End TM976.

Module TM977.
Definition tm := TM_from_str "1RB1LB_1LC0RF_0LE0LD_1RE0LA_0RF---_1RA1RA".
Definition tm' := TM_from_str "1RB0LD_0RC---_1RD1RD_1RE1LE_1LF0RC_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 6%N 3%N. Qed.
End TM977.

Module TM978.
Definition tm := TM_from_str "1RB0RD_1LC0LE_0RA1LB_---1RB_0LC0LF_1RC0RF".
Definition tm' := TM_from_str "1RB0RA_0RC1LD_1RD0RE_1LB0LF_---1RD_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBEFA") 9%N 0%N. Qed.
End TM978.

Module TM979.
Definition tm := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LE---".
Definition tm' := TM_from_str "1LB---_0LC0RB_1RD0LE_1RE0RF_1LC1LB_1RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEBA") 8%N 1%N. Qed.
End TM979.

Module TM980.
Definition tm := TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LE---".
Definition tm' := TM_from_str "1LB---_0LC0RB_1RD0LE_1RE0RF_1LC1LB_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEBA") 8%N 1%N. Qed.
End TM980.

Module TM981.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1RD0RE_1LE0RB_---1LA_0LA0LB".
Definition tm' := TM_from_str "1RB0RC_1LC0RE_---1LD_1RE0LF_1RA0RD_0LD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 0%N 9%N. Qed.
End TM981.

Module TM982.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1RD1RD_1LE1RD_1LE0LA_---0RE".
Definition tm' := TM_from_str "1RB1RB_1LC1RB_1LC0LD_1RE1LD_1RA0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 3%N 6%N. Qed.
End TM982.

Module TM983.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_0RE0LE_1LD1LF_1LA---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_0RD0LD_1LC1LE_1LF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 4%N 5%N. Qed.
End TM983.

Module TM984.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD0LF_0RE---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC0LF_1RA0LB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 3%N. Qed.
End TM984.

Module TM985.
Definition tm := TM_from_str "1RB---_1RC1RD_1LD0RF_1RB0LE_1LB0LC_1LE0RA".
Definition tm' := TM_from_str "1LB0LC_1RC1RE_1LE0RD_1LA0RF_1RB0LA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCEAD") 3%N 6%N. Qed.
End TM985.

Module TM986.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_1LA1LE_0RA1LF_0RB---".
Definition tm' := TM_from_str "1LB0RD_1LC1LE_1RD0LA_1RA0RA_0RC1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 9%N 0%N. Qed.
End TM986.

Module TM987.
Definition tm := TM_from_str "1RB0RF_1RC---_1LD1RA_0LA1LE_0RC0LF_1RE0LD".
Definition tm' := TM_from_str "1RB0LD_0RC0LA_1LD1RE_0LE1LB_1RF0RA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFCDBA") 0%N 9%N. Qed.
End TM987.

Module TM988.
Definition tm := TM_from_str "1RB1RA_1RC1LD_1LD0RA_---1LE_1LB0LF_0RE1LF".
Definition tm' := TM_from_str "1RB1LC_1LC0RE_---1LD_1LA0LF_1RA1RE_0RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 3%N. Qed.
End TM988.

Module TM989.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_1LA1LE_0RA0LF_0RE---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE1LD_0RE0LF_1RA0LB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 3%N. Qed.
End TM989.

Module TM990.
Definition tm := TM_from_str "1RB0LA_1RC1LC_0RD1RF_1LE0RF_1LA---_0LE1RA".
Definition tm' := TM_from_str "1LB0RF_1LC---_1RD0LC_1RE1LE_0RA1RF_0LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 0%N 9%N. Qed.
End TM990.

Module TM991.
Definition tm := TM_from_str "1RB1LC_1RC0RF_0LD1RD_---0LE_1LA1LA_1RA1LE".
Definition tm' := TM_from_str "1RB0RF_0LC1RC_---0LD_1LE1LE_1RA1LB_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 5%N 4%N. Qed.
End TM991.

Module TM992.
Definition tm := TM_from_str "1RB1LC_1RC0RF_0LD0RD_---0LE_1LA1LA_1RA1LE".
Definition tm' := TM_from_str "1RB0RF_0LC0RC_---0LD_1LE1LE_1RA1LB_1RE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 5%N 4%N. Qed.
End TM992.

Module TM993.
Definition tm := TM_from_str "1RB0LE_1RC---_0LD1LC_1LF0RE_1RD1RE_0LB0LA".
Definition tm' := TM_from_str "1LB0RE_0LC0LF_1RD---_0LA1LD_1RA1RE_1RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDAEB") 3%N 6%N. Qed.
End TM993.

Module TM994.
Definition tm := TM_from_str "1RB0RE_1RC1LB_0LC1RD_0LB1RA_0RF0LF_0RC---".
Definition tm' := TM_from_str "1RB1LA_0LB1RC_0LA1RD_1RA0RE_0RF0LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 3%N 6%N. Qed.
End TM994.

Module TM995.
Definition tm := TM_from_str "1RB0RE_1RC1LB_0LC1RD_0LB1RA_0RF0LD_0RC---".
Definition tm' := TM_from_str "1RB1LA_0LB1RC_0LA1RD_1RA0RE_0RF0LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 3%N 6%N. Qed.
End TM995.

Module TM996.
Definition tm := TM_from_str "1RB0RE_1RC1LB_0LC1RD_0LB1RA_0RF0LC_0RC---".
Definition tm' := TM_from_str "1RB1LA_0LB1RC_0LA1RD_1RA0RE_0RF0LB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 3%N 6%N. Qed.
End TM996.

Module TM997.
Definition tm := TM_from_str "1RB1RA_1RC0LD_1LB0RF_1LE1LE_0LA0LB_0RA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RF_1LD1LD_0LE0LA_1RA1RE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 5%N 4%N. Qed.
End TM997.

Module TM998.
Definition tm := TM_from_str "1RB0RF_1RC0LD_1LB1LA_1RA0LE_0LC1RB_---1RD".
Definition tm' := TM_from_str "1RB0LC_1LA1LD_1RD0LE_1RA0RF_0LB1RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 1%N 8%N. Qed.
End TM998.

Module TM999.
Definition tm := TM_from_str "1RB0LD_1RC0RD_1LA1RF_1RA0LE_0RD0LA_0RC---".
Definition tm' := TM_from_str "1RB0RD_1LC1RF_1RA0LD_1RC0LE_0RD0LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 6%N 3%N. Qed.
End TM999.

Module TM1000.
Definition tm := TM_from_str "1RB1LA_1RC0LD_0LA1RE_---1LE_0RF0LB_0LA0RC".
Definition tm' := TM_from_str "1RB0LD_0LC1RE_1RA1LC_---1LE_0RF0LA_0LC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 0%N 9%N. Qed.
End TM1000.

Module TM1001.
Definition tm := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0RC1LE_1LF0LA_---1LD".
Definition tm' := TM_from_str "1LB0RC_1RA1LB_1LD1RC_0RC1LE_1LF0LB_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BACDEF") 5%N 5%N. Qed.
End TM1001.

Module TM1002.
Definition tm := TM_from_str "1RB0RB_0LC0RA_1LE1LD_1RE---_0LF1LE_1LA1LC".
Definition tm' := TM_from_str "1RB---_0LC1LB_1LE1LD_1LB1LA_1RF0RF_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFDABC") 6%N 4%N. Qed.
End TM1002.

Module TM1003.
Definition tm := TM_from_str "1RB0LE_1LC1RF_---1LD_1RE0LB_0LC1RA_0RE0RD".
Definition tm' := TM_from_str "1RB0LE_0LC1RD_---1LA_1RE0LB_1LC1RF_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 6%N 4%N. Qed.
End TM1003.

Module TM1004.
Definition tm := TM_from_str "1RB1RA_1LC1RF_1RE0LD_0RB1LC_---1RA_1LD0RE".
Definition tm' := TM_from_str "1LB0RE_0RC1LD_1LD1RA_1RE0LB_---1RF_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDBEA") 5%N 5%N. Qed.
End TM1004.

Module TM1005.
Definition tm := TM_from_str "1RB1RA_1LC1RE_1RA0LD_0RB1LC_1LD0RF_---1RA".
Definition tm' := TM_from_str "1LB0RF_0RC1LD_1LD1RA_1RE0LB_1RC1RE_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDBAF") 5%N 5%N. Qed.
End TM1005.

Module TM1006.
Definition tm := TM_from_str "1RB---_1LC0LF_0RE0LD_1LB0LE_1LB1RF_1LD0RA".
Definition tm' := TM_from_str "1LB0LD_0RC0LE_1LA1RD_1LE0RF_1LA0LC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABECD") 4%N 6%N. Qed.
End TM1006.

Module TM1007.
Definition tm := TM_from_str "1RB---_1LC0LF_0RE0LD_1LB1RC_0LB1RF_1LD0RA".
Definition tm' := TM_from_str "1LB0LD_0RC0LE_0LA1RD_1LE0RF_1LA1RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABECD") 1%N 9%N. Qed.
End TM1007.

Module TM1008.
Definition tm := TM_from_str "1RB---_1LC0LF_0RE0LD_1LB0LC_0LD1RF_1LD0RA".
Definition tm' := TM_from_str "1LB0LD_0RC0LE_0LE1RD_1LE0RF_1LA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABECD") 3%N 7%N. Qed.
End TM1008.

Module TM1009.
Definition tm := TM_from_str "1RB---_1LC0LE_0RD0LD_1LB1RE_1LF0RA_1LB0LF".
Definition tm' := TM_from_str "1LB0LD_0RC0LC_1LA1RD_1LE0RF_1LA0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 4%N 6%N. Qed.
End TM1009.

Module TM1010.
Definition tm := TM_from_str "1RB1RE_1LC0LB_1RA0LD_1RE1LF_0RC---_0LD0LB".
Definition tm' := TM_from_str "1LB0LA_1RC0LE_1RA1RD_0RB---_1RD1LF_0LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABEDF") 7%N 3%N. Qed.
End TM1010.

Module TM1011.
Definition tm := TM_from_str "1RB0LF_1LC0RC_1RD1LC_---1RE_1RA1RA_0RE1LF".
Definition tm' := TM_from_str "1LB0RB_1RC1LB_---1RD_1RE1RE_1RA0LF_0RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 4%N. Qed.
End TM1011.

Module TM1012.
Definition tm := TM_from_str "1RB---_1LC0RD_0LD0LC_1RE1RA_0RF0RF_1RC0RB".
Definition tm' := TM_from_str "1RB0RE_0LC0LB_1RF1RD_1RE---_1LB0RC_0RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 9%N 1%N. Qed.
End TM1012.

Module TM1013.
Definition tm := TM_from_str "1RB---_1LC0LF_0RD0LC_0LE1RF_1LB0LE_1LE0RA".
Definition tm' := TM_from_str "1LB0LD_0RC0LB_0LE1RD_1LE0RF_1LA0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCED") 5%N 5%N. Qed.
End TM1013.

Module TM1014.
Definition tm := TM_from_str "1RB1LA_1RC1RF_1RD0RB_1LE0RC_1RA0LD_---1RD".
Definition tm' := TM_from_str "1LB0RF_1RC0LA_1RD1LC_1RF1RE_---1RA_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDFABE") 3%N 7%N. Qed.
End TM1014.

Module TM1015.
Definition tm := TM_from_str "1RB1RF_1RC0RF_1LD0LE_0RB0LC_0RD0LB_1RA---".
Definition tm' := TM_from_str "1RB0RD_1LC0LF_0RA0LB_1RE---_1RA1RD_0RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCFD") 10%N 0%N. Qed.
End TM1015.

Module TM1016.
Definition tm := TM_from_str "1RB1LF_1RC1LE_1LD0RC_1RE0LC_1LA0RD_1LB---".
Definition tm' := TM_from_str "1RB1LD_1LC0RB_1RD0LB_1LE0RC_1RA1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 9%N 1%N. Qed.
End TM1016.

Module TM1017.
Definition tm := TM_from_str "1RB---_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RC".
Definition tm' := TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 2%N 8%N. Qed.
End TM1017.

Module TM1018.
Definition tm := TM_from_str "1RB0LC_1RC0RA_1LD0RB_---0LE_1LF0RE_1RB0RD".
Definition tm' := TM_from_str "1RB0RF_1LC0RA_---0LD_1LE0RD_1RA0RC_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 9%N 1%N. Qed.
End TM1018.

Module TM1019.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0LD0RE_1RF1LB_1RA0LC_1LD---".
Definition tm' := TM_from_str "1RB0LD_1RC1RF_1RD0LA_0LE0RA_1RF1LC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 10%N 0%N. Qed.
End TM1019.

Module TM1020.
Definition tm := TM_from_str "1RB0RF_1RC0RA_0LD---_0RF1LE_1LD0LD_1RE1LA".
Definition tm' := TM_from_str "1RB0RF_0LC---_0RE1LD_1LC0LC_1RD1LF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 8%N 2%N. Qed.
End TM1020.

Module TM1021.
Definition tm := TM_from_str "1RB0LD_1RC0RB_1LA0RD_1LA1RE_0RA1RF_1LB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC1RE_0RC1RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 8%N 2%N. Qed.
End TM1021.

Module TM1022.
Definition tm := TM_from_str "1RB0LD_1RC0RB_1LA0RD_1LA1RE_0RA0RF_0RD---".
Definition tm' := TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC1RE_0RC0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 8%N 2%N. Qed.
End TM1022.

Module TM1023.
Definition tm := TM_from_str "1RB0LD_1RC0RB_1LA0RD_1LA1RE_0RA0RF_0RB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC1RE_0RC0RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 8%N 2%N. Qed.
End TM1023.

Module TM1024.
Definition tm := TM_from_str "1RB0LB_1LC1LF_0LE1RD_0RB0RD_1LD0LF_0LA---".
Definition tm' := TM_from_str "1LB0LD_0RC0RB_1LF1LD_0LE---_1RC0LC_0LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECFBAD") 10%N 1%N. Qed.
End TM1024.

Module TM1025.
Definition tm := TM_from_str "1RB0RA_1LC0RF_0LE0LD_1LE---_1LF1LA_0RA0LC".
Definition tm' := TM_from_str "1LB0RD_0LC0LF_1LD1LE_0RE0LB_1RA0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFCD") 7%N 4%N. Qed.
End TM1025.

Module TM1026.
Definition tm := TM_from_str "1RB0RD_1LC0LE_0RA1LB_---0LC_0LC0LF_1RC0RF".
Definition tm' := TM_from_str "1RB0RA_0RC1LD_1RD0RE_1LB0LF_---0LB_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBEFA") 11%N 0%N. Qed.
End TM1026.

Module TM1027.
Definition tm := TM_from_str "1RB0LE_1LC1LF_1RD0LB_---1RE_0RA1RC_1LC1RD".
Definition tm' := TM_from_str "1LB1RC_1RC0LF_---1RD_0RE1RB_1RF0LD_1LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 8%N 3%N. Qed.
End TM1027.

Module TM1028.
Definition tm := TM_from_str "1RB1LD_1RC0RF_1RD1RE_1LA0RC_0LD0LE_---0LA".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_1RD1LB_1RA0RE_---0LC_0LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABFE") 11%N 0%N. Qed.
End TM1028.

Module TM1029.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1LB0LD_1LB0RA".
Definition tm' := TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LC0LB_1RC---_1LC0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECABDF") 0%N 11%N. Qed.
End TM1029.

Module TM1030.
Definition tm := TM_from_str "1RB---_1RC0LF_1RD0RA_1LE0LC_1LB0LE_0LC0LF".
Definition tm' := TM_from_str "1RB0RE_1LC0LA_1LD0LC_1RA0LF_1RD---_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 0%N 11%N. Qed.
End TM1030.

Module TM1031.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1RD1LD_1LE1RD_1LE0LA_---0RE".
Definition tm' := TM_from_str "1RB1LB_1LC1RB_1LC0LD_1RE1LD_1RA0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 3%N 8%N. Qed.
End TM1031.

Module TM1032.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1RD1LD_1LE1RD_0RC0LA_---0RE".
Definition tm' := TM_from_str "1RB1LB_1LC1RB_0RA0LD_1RE1LD_1RA0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 3%N 8%N. Qed.
End TM1032.

Module TM1033.
Definition tm := TM_from_str "1RB1LE_1RC0RF_1LD1RB_1RE0LA_0LA0RD_---0RE".
Definition tm' := TM_from_str "1LB1RE_1RC0LD_0LD0RB_1RE1LC_1RA0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 4%N 7%N. Qed.
End TM1033.

Module TM1034.
Definition tm := TM_from_str "1RB0RF_1RC0LE_1LD1LA_1RA1LC_---0LC_0RB1RD".
Definition tm' := TM_from_str "1RB1LD_1RC0RE_1RD0LF_1LA1LB_0RC1RA_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAFE") 3%N 8%N. Qed.
End TM1034.

Module TM1035.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LA---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 5%N. Qed.
End TM1035.

Module TM1036.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD0LF_0RC---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC0LF_1RA0LB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 7%N 4%N. Qed.
End TM1036.

Module TM1037.
Definition tm := TM_from_str "1RB0RE_1RC---_0LD1RA_1RE1LD_0LC0RF_1LF0LA".
Definition tm' := TM_from_str "1RB1LA_0LC0RF_0LA1RD_1RE0RB_1RC---_1LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 8%N 3%N. Qed.
End TM1037.

Module TM1038.
Definition tm := TM_from_str "1RB---_1RC1LD_1LB1RD_1LE0RC_0LA0LF_0LB1RA".
Definition tm' := TM_from_str "1LB0RE_0LC0LF_1RD---_1RE1LA_1LD1RA_0LD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 8%N 3%N. Qed.
End TM1038.

Module TM1039.
Definition tm := TM_from_str "1RB0RC_1RC1LD_0LB0RE_1RA0LD_0RF---_1LC0RD".
Definition tm' := TM_from_str "1RB0LA_1RC0RD_1RD1LA_0LC0RE_0RF---_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 7%N 4%N. Qed.
End TM1039.

Module TM1040.
Definition tm := TM_from_str "1RB1LB_1RC1RD_1LA0LC_0RF1RE_0RA1LC_0RE---".
Definition tm' := TM_from_str "1RB1RD_1LC0LB_1RA1LA_0RE1RF_0RF---_0RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDFE") 7%N 4%N. Qed.
End TM1040.

Module TM1041.
Definition tm := TM_from_str "1RB0LC_1RC0RE_1LA1LD_1RE0LA_1RA1RF_0RD---".
Definition tm' := TM_from_str "1RB0LC_1RC1RF_1RD0LE_1RE0RB_1LC1LA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 9%N 2%N. Qed.
End TM1041.

Module TM1042.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LE1RC_1LA0LF_1LA---".
Definition tm' := TM_from_str "1LB0RD_1RC1LD_1RA0RC_1LE1RA_1LB0LF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 7%N 4%N. Qed.
End TM1042.

Module TM1043.
Definition tm := TM_from_str "1RB1LE_0RC0LA_1RD1RC_1LE0LB_---1LF_1LB0RD".
Definition tm' := TM_from_str "1LB0RD_0RC0LF_1RD1RC_1LE0LB_---1LA_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 0%N 12%N. Qed.
End TM1043.

Module TM1044.
Definition tm := TM_from_str "1RB1RB_1LC1RF_---1LD_1RE0LB_0LC1RA_0RE0RD".
Definition tm' := TM_from_str "1RB0LE_0LC1RD_---1LA_1RE1RE_1LC1RF_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 6%N 6%N. Qed.
End TM1044.

Module TM1045.
Definition tm := TM_from_str "1RB1RF_1LC0RE_0LF0LD_1LA1LF_0RC---_1RA0LC".
Definition tm' := TM_from_str "1LB0RE_0LC0LF_1RD0LB_1RA1RC_0RB---_1LD1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABFEC") 9%N 3%N. Qed.
End TM1045.

Module TM1046.
Definition tm := TM_from_str "1RB---_1LC0RF_1LD0LD_0LE1LF_1RA0RE_1LB1RB".
Definition tm' := TM_from_str "1LB0LB_0LC1LF_1RD0RC_1RE---_1LA0RF_1LE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 6%N 6%N. Qed.
End TM1046.

Module TM1047.
Definition tm := TM_from_str "1RB1LA_1RC0LD_1RD1RF_0LE0RF_---0LA_1LB0RC".
Definition tm' := TM_from_str "1LB0RC_1RC0LD_1RD1RA_0LE0RA_---0LF_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCDEA") 8%N 4%N. Qed.
End TM1047.

Module TM1048.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD0LB_0LE1LC_1RA1LF_0LB---".
Definition tm' := TM_from_str "1RB1LF_1RC0LF_1RD0RB_1LE0LC_0LA1LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 0%N 12%N. Qed.
End TM1048.

Module TM1049.
Definition tm := TM_from_str "1RB0LE_1RC0RA_1LD0RB_1LB1RD_1LF---_1LA0LC".
Definition tm' := TM_from_str "1LB1RA_1RC0RD_1LA0RB_1RB0LE_1LF---_1LD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 11%N 1%N. Qed.
End TM1049.

Module TM1050.
Definition tm := TM_from_str "1RB0RF_1RC1LF_1LD0LA_---1LE_0LA1LB_1RA0LC".
Definition tm' := TM_from_str "1RB1LF_1LC0LE_---1LD_0LE1LA_1RA0RF_1RE0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 11%N 1%N. Qed.
End TM1050.

Module TM1051.
Definition tm := TM_from_str "1RB1LE_1RC0RF_0RD0RD_0LE0RB_0LA1LE_---0RE".
Definition tm' := TM_from_str "1RB0RF_0RC0RC_0LD0RA_0LE1LD_1RA1LD_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 3%N 9%N. Qed.
End TM1051.

Module TM1052.
Definition tm := TM_from_str "1RB0LA_1RC1RA_0RD1RF_1LE0RB_1LE1LB_---1RA".
Definition tm' := TM_from_str "1RB1RF_0RC1RE_1LD0RA_1LD1LA_---1RF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 0%N 12%N. Qed.
End TM1052.

Module TM1053.
Definition tm := TM_from_str "1RB0LD_1RC0RA_0RD1RA_1LE1RF_1LA0LE_0RB---".
Definition tm' := TM_from_str "1RB0RE_0RC1RE_1LD1RF_1LE0LD_1RA0LC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 10%N 2%N. Qed.
End TM1053.

Module TM1054.
Definition tm := TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LF0LE_1LB---_1LC0RD".
Definition tm' := TM_from_str "1LB0LE_1RC0LD_1RA0RC_1LE0LF_1LA0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADFE") 4%N 8%N. Qed.
End TM1054.

Module TM1055.
Definition tm := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1RD1LF_1RB1RA".
Definition tm' := TM_from_str "1RB1LC_0LA1LD_1RD1RF_1LE0RC_---1LB_1RD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEBAC") 5%N 8%N. Qed.
End TM1055.

Module TM1056.
Definition tm := TM_from_str "1RB1RB_1LC1LF_1RD0LB_---1RE_0RA1RC_1LC1RD".
Definition tm' := TM_from_str "1LB1RC_1RC0LF_---1RD_0RE1RB_1RF1RF_1LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 8%N 5%N. Qed.
End TM1056.

Module TM1057.
Definition tm := TM_from_str "1RB---_1RC1LE_1RD0RA_0LB0RF_1LD0LF_0LE0RC".
Definition tm' := TM_from_str "1RB0RF_0LC0RE_1RA1LD_1LB0LE_0LD0RA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 13%N 0%N. Qed.
End TM1057.

Module TM1058.
Definition tm := TM_from_str "1RB---_1RC0RB_0RD0LF_0RE1RA_1LE1LB_1LC0LF".
Definition tm' := TM_from_str "1RB0RA_0RC0LE_0RD1RF_1LD1LA_1LB0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 13%N 0%N. Qed.
End TM1058.

Module TM1059.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LF0LE_0RB---_1LA0LF".
Definition tm' := TM_from_str "1LB0RD_1RC1LD_1RA0RC_1LE0LF_1LB0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADFE") 10%N 3%N. Qed.
End TM1059.

Module TM1060.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LF0LE_0RB---_1LA0LC".
Definition tm' := TM_from_str "1LB0RD_1RC1LD_1RA0RC_1LE0LF_1LB0LA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADFE") 10%N 3%N. Qed.
End TM1060.

Module TM1061.
Definition tm := TM_from_str "1RB0RA_0LC0RF_1LE1LD_1LB1RA_1RC0LC_---1RE".
Definition tm' := TM_from_str "1LB1LC_1RA0LA_1LE1RD_1RE0RD_0LA0RF_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEACBF") 2%N 12%N. Qed.
End TM1061.

Module TM1062.
Definition tm := TM_from_str "1RB1RC_1LC---_0RF0LD_1LE0LC_1RF1RE_0RA1LD".
Definition tm' := TM_from_str "1LB---_0RC0LD_0RF1LD_1LE0LB_1RC1RE_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABDEC") 0%N 14%N. Qed.
End TM1062.

Module TM1063.
Definition tm := TM_from_str "1RB0LE_1LC0RF_---0LD_1LE1LB_1RD1LA_1RA1RF".
Definition tm' := TM_from_str "1LB1LC_1RA1LE_1LF0RD_1RE1RD_1RC0LB_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECFABD") 5%N 9%N. Qed.
End TM1063.

Module TM1064.
Definition tm := TM_from_str "1RB0RC_1LC0RD_1RD0LC_0RE0RF_0LB1RC_1RA---".
Definition tm' := TM_from_str "1LB0RC_1RC0LB_0RF0RD_1RE---_1RA0RB_0LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCFD") 9%N 5%N. Qed.
End TM1064.

Module TM1065.
Definition tm := TM_from_str "1RB0RA_1LC1LA_1RD0LC_0RE0RF_0LB1RC_1RA---".
Definition tm' := TM_from_str "1LB1LE_1RC0LB_0RF0RD_1RE---_1RA0RE_0LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCFD") 9%N 5%N. Qed.
End TM1065.

Module TM1066.
Definition tm := TM_from_str "1RB0LF_1LC0RE_0LD1LB_1LA0RC_0RA0LB_1RE---".
Definition tm' := TM_from_str "1LB0RE_1RC0LF_1LE0RD_0RB0LC_0LA1LC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEADF") 4%N 10%N. Qed.
End TM1066.

Module TM1067.
Definition tm := TM_from_str "1RB1LF_1RC1LE_1RD0LB_1LB0RC_0LA1LC_---1RE".
Definition tm' := TM_from_str "1LB0RC_1RC1LD_1RA0LB_0LE1LC_1RB1LF_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 13%N. Qed.
End TM1067.

Module TM1068.
Definition tm := TM_from_str "1RB1LF_1RC1LE_1RD0LB_1LB0RC_0LA1LC_---1LE".
Definition tm' := TM_from_str "1LB0RC_1RC1LD_1RA0LB_0LE1LC_1RB1LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 13%N. Qed.
End TM1068.

Module TM1069.
Definition tm := TM_from_str "1RB1LF_1RC1LE_1RD0LB_1LB0RC_0LA1LC_---0LB".
Definition tm' := TM_from_str "1LB0RC_1RC1LD_1RA0LB_0LE1LC_1RB1LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 13%N. Qed.
End TM1069.

Module TM1070.
Definition tm := TM_from_str "1RB0LF_1RC1LE_1RD0LB_1LB0RC_0LA1LC_---1RD".
Definition tm' := TM_from_str "1LB0RC_1RC1LD_1RA0LB_0LE1LC_1RB0LF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 13%N. Qed.
End TM1070.

Module TM1071.
Definition tm := TM_from_str "1RB0LF_1RC1LE_1RD0LB_1LB0RC_0LA1LC_---1LD".
Definition tm' := TM_from_str "1LB0RC_1RC1LD_1RA0LB_0LE1LC_1RB0LF_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCADF") 1%N 13%N. Qed.
End TM1071.

Module TM1072.
Definition tm := TM_from_str "1RB1RD_1RC0RF_0RD0RD_0LE0RB_0LA1LE_---0RE".
Definition tm' := TM_from_str "1RB0RF_0RC0RC_0LD0RA_0LE1LD_1RA1RC_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 3%N 11%N. Qed.
End TM1072.

Module TM1073.
Definition tm := TM_from_str "1RB0LA_1RC1RA_0RD0RE_1LE0RB_1LF1LA_---1LB".
Definition tm' := TM_from_str "1RB1RF_0RC0RD_1LD0RA_1LE1LF_---1LA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 0%N 14%N. Qed.
End TM1073.

Module TM1074.
Definition tm := TM_from_str "1RB0LA_1RC1RA_0RD0RF_1LE0RB_1LE1LB_---1LA".
Definition tm' := TM_from_str "1RB1RF_0RC0RE_1LD0RA_1LD1LA_---1LF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 0%N 14%N. Qed.
End TM1074.

Module TM1075.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1RA_0LA---_1LB0LF_1LA1LC".
Definition tm' := TM_from_str "1LB0LF_0RC0RB_1LE1RD_1RB1LA_0LD---_1LD1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEAF") 8%N 7%N. Qed.
End TM1075.

Module TM1076.
Definition tm := TM_from_str "1RB0LE_0RC1RF_0RD0LD_1LE1RA_1RA1LA_1RC---".
Definition tm' := TM_from_str "1RB---_0RC0LC_1LD1RE_1RE1LE_1RF0LD_0RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 7%N 8%N. Qed.
End TM1076.

Module TM1077.
Definition tm := TM_from_str "1RB1RF_1LC0RC_0LE0LD_1RA0LB_0RD1LE_1RB---".
Definition tm' := TM_from_str "1LB0RB_0LC0LD_0RD1LC_1RE0LA_1RA1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABDCF") 3%N 12%N. Qed.
End TM1077.

Module TM1078.
Definition tm := TM_from_str "1RB1RD_1LC1RE_1RE0LD_1LC1LB_---1RF_0RA1RC".
Definition tm' := TM_from_str "1LB1LF_1RC0LA_---1RD_0RE1RB_1RF1RA_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBACD") 9%N 6%N. Qed.
End TM1078.

Module TM1079.
Definition tm := TM_from_str "1RB---_1LC0RC_0LF0LD_1RE0LB_0LE1RA_0RD1LF".
Definition tm' := TM_from_str "1LB0RB_0LC0LD_0RD1LC_1RE0LA_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABDEC") 3%N 12%N. Qed.
End TM1079.

Module TM1080.
Definition tm := TM_from_str "1RB0RD_1LC1RA_1LD0LC_1RE0LA_1RF0RA_0RC---".
Definition tm' := TM_from_str "1RB0RE_0RC---_1LD0LC_1RA0LE_1RF0RD_1LC1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFCDAB") 4%N 11%N. Qed.
End TM1080.

Module TM1081.
Definition tm := TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LB1RF_0RB0LB_1RE---".
Definition tm' := TM_from_str "1RB---_0RC0LC_1RD0LF_1RE1RB_1LC1RA_1RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEBA") 8%N 7%N. Qed.
End TM1081.

Module TM1082.
Definition tm := TM_from_str "1RB1LB_1RC0LA_1RD0LD_1LB1RE_1RF---_0RB0LB".
Definition tm' := TM_from_str "1RB---_0RC0LC_1RD0LF_1RE0LE_1LC1RA_1RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEAB") 8%N 7%N. Qed.
End TM1082.

Module TM1083.
Definition tm := TM_from_str "1RB1LE_1RC0LD_1RD0RA_1RE1LB_1LF1LD_---1LA".
Definition tm' := TM_from_str "1RB0LC_1RC0RF_1RD1LA_1LE1LC_---1LF_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 7%N 8%N. Qed.
End TM1083.

Module TM1084.
Definition tm := TM_from_str "1RB0LC_1RC1RF_1RD0LE_1RE0RB_1LC1LA_0RA---".
Definition tm' := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_1RA0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 9%N. Qed.
End TM1084.

Module TM1085.
Definition tm := TM_from_str "1RB0RB_1RC1LE_1LD0LF_1RA1LB_1LB0LC_---0RA".
Definition tm' := TM_from_str "1RB1LC_1RC0RC_1RD1LE_1LA0LF_1LC0LD_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 10%N 5%N. Qed.
End TM1085.

Module TM1086.
Definition tm := TM_from_str "1RB0RE_1RC0LD_1LD1RF_1RA1LD_1LB1RE_---0RD".
Definition tm' := TM_from_str "1RB0LC_1LC1RF_1RD1LC_1RA0RE_1LA1RE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 3%N 12%N. Qed.
End TM1086.

Module TM1087.
Definition tm := TM_from_str "1RB0RC_1RC0RD_1LD1RF_1RA0LE_1LD1LB_1RD---".
Definition tm' := TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LC1LA_1RA0RB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 13%N 2%N. Qed.
End TM1087.

Module TM1088.
Definition tm := TM_from_str "1RB---_1RC1RE_0LC0RD_1LA0LE_1LD0LF_1LE0RB".
Definition tm' := TM_from_str "1LB0LE_1LC0LA_1RD---_1RF1RA_1LA0RD_0LF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDFBAE") 14%N 1%N. Qed.
End TM1088.

Module TM1089.
Definition tm := TM_from_str "1RB0LD_1RC1RF_1LA0LD_1RD0LE_0LD0RA_0RB---".
Definition tm' := TM_from_str "1LB0LE_1RC0LE_1RA1RD_0RC---_1RE0LF_0LE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCAEFD") 8%N 7%N. Qed.
End TM1089.

Module TM1090.
Definition tm := TM_from_str "1RB0LD_1RC1RD_1LA1RF_1RA0LE_0RC1LA_0RE---".
Definition tm' := TM_from_str "1RB1RD_1LC1RF_1RA0LD_1RC0LE_0RB1LC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 13%N 2%N. Qed.
End TM1090.

Module TM1091.
Definition tm := TM_from_str "1RB0RD_1RC0LE_1LA1RF_1LB1RD_1RA1LE_---0RE".
Definition tm' := TM_from_str "1RB0LE_1LC1RF_1RA0RD_1LA1RD_1RC1LE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 3%N 12%N. Qed.
End TM1091.

Module TM1092.
Definition tm := TM_from_str "1RB0RD_1LC1RE_0LD1LC_1LE1LD_1RF0LC_---0RA".
Definition tm' := TM_from_str "1LB1LA_1RC0LF_---0RD_1RE0RA_1LF1RB_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 11%N 5%N. Qed.
End TM1092.

Module TM1093.
Definition tm := TM_from_str "1RB1RD_1LC0RE_0LD1LC_1LA0LF_1RA0LE_---0RC".
Definition tm' := TM_from_str "1LB0RE_0LC1LB_1LD0LF_1RA1RC_1RD0LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 8%N 8%N. Qed.
End TM1093.

Module TM1094.
Definition tm := TM_from_str "1RB0LF_1LC0RE_0LD1LB_1RC1LA_0RA0LB_1RE---".
Definition tm' := TM_from_str "1RB1LC_0LA1LD_1RD0LF_1LB0RE_0RC0LD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBAEF") 6%N 10%N. Qed.
End TM1094.

Module TM1095.
Definition tm := TM_from_str "1RB0LF_1LC0RE_0LD1LB_1LA1LA_0RA0LB_1RE---".
Definition tm' := TM_from_str "1LB1LB_1RC0LF_1LE0RD_0RB0LC_0LA1LC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEADF") 6%N 10%N. Qed.
End TM1095.

Module TM1096.
Definition tm := TM_from_str "1RB---_1RC0RE_1RD0RA_1LE0RB_1RD0LF_1RE0LE".
Definition tm' := TM_from_str "1LB0RC_1RA0LE_1RD0RB_1RA0RF_1RB0LB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 8%N 8%N. Qed.
End TM1096.

Module TM1097.
Definition tm := TM_from_str "1RB0LB_1RC0RB_1LD0RA_1LA0LE_1LC1LF_0LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LE_1RD0LD_1RA0RD_1LA1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 7%N 9%N. Qed.
End TM1097.

Module TM1098.
Definition tm := TM_from_str "1RB---_1RC0RD_1LD0RF_1RA0LE_0LD1RC_1RE0RE".
Definition tm' := TM_from_str "1RB0RC_1LC0RF_1RE0LD_0LC1RB_1RA---_1RD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 2%N 14%N. Qed.
End TM1098.

Module TM1099.
Definition tm := TM_from_str "1RB0RA_1RC0RF_1LD0LC_1RA1RE_1LA1LC_1RD---".
Definition tm' := TM_from_str "1RB0RF_1LC0LB_1RE1RD_1LE1LB_1RA0RE_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 15%N 1%N. Qed.
End TM1099.

Module TM1100.
Definition tm := TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LB1LE_0LA1LF_0LC---".
Definition tm' := TM_from_str "1LB1LE_1RC0LC_0LA0RD_1RB1RF_0LD1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 0%N 16%N. Qed.
End TM1100.

Module TM1101.
Definition tm := TM_from_str "1RB1RC_1RC0RD_0LD0LC_1RF1RE_1LC---_0RA1RD".
Definition tm' := TM_from_str "1RB0RC_0LC0LB_1RE1RD_1LB---_0RF1RC_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 15%N 1%N. Qed.
End TM1101.

Module TM1102.
Definition tm := TM_from_str "1RB0LD_1RC1RF_1LA0RE_0LF1LB_1RA---_0RA1LA".
Definition tm' := TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LE1LA_0RC1LC_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDFE") 10%N 6%N. Qed.
End TM1102.

Module TM1103.
Definition tm := TM_from_str "1RB0RC_1LC0RB_0RE1LD_0LB0LA_---0RF_1RA0LD".
Definition tm' := TM_from_str "1LB0RA_0RC1LF_---0RD_1RE0LF_1RA0RB_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFCD") 17%N 0%N. Qed.
End TM1103.

Module TM1104.
Definition tm := TM_from_str "1RB0RF_1LC0RC_0LE0LD_1RA0LB_0RD1LE_0LD---".
Definition tm' := TM_from_str "1LB0RB_0LC0LD_0RD1LC_1RE0LA_1RA0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABDCF") 3%N 14%N. Qed.
End TM1104.

Module TM1105.
Definition tm := TM_from_str "1RB0LA_1LC0RB_0LE0LD_0RE1LE_1LF---_1LA0RF".
Definition tm' := TM_from_str "1LB0RA_0LC0LF_1LD---_1LE0RD_1RA0LE_0RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFCD") 5%N 12%N. Qed.
End TM1105.

Module TM1106.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1RD0LC_1RE---_0RF1RB_1RA0LB".
Definition tm' := TM_from_str "1RB---_0RC1RE_1RD0LE_1RE1RB_1LF1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 6%N 11%N. Qed.
End TM1106.

Module TM1107.
Definition tm := TM_from_str "1RB0LB_1LC1RD_1RD0LC_1RE---_0RF1RB_1RA0LB".
Definition tm' := TM_from_str "1RB---_0RC1RE_1RD0LE_1RE0LE_1LF1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFABC") 6%N 11%N. Qed.
End TM1107.

Module TM1108.
Definition tm := TM_from_str "1RB1RF_1RC0LE_1LD0RA_---1LB_1LB1LC_1RE0RB".
Definition tm' := TM_from_str "1RB0LF_1LC0RD_---1LA_1RA1RE_1RF0RA_1LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCFE") 9%N 8%N. Qed.
End TM1108.

Module TM1109.
Definition tm := TM_from_str "1RB0RF_1RC0LF_1LD0LE_0RE1LC_0RA1RE_---0LC".
Definition tm' := TM_from_str "1RB0LF_1LC0LD_0RD1LB_0RE1RD_1RA0RF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 16%N 1%N. Qed.
End TM1109.

Module TM1110.
Definition tm := TM_from_str "1RB0LD_1RC1RA_0RD0RB_1RE1LF_0LD---_1LA1LB".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1RD1LE_0LC---_1LF1LA_1RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 8%N 9%N. Qed.
End TM1110.

Module TM1111.
Definition tm := TM_from_str "1RB0LE_1RC0LD_1LB0RE_1RF0LC_1RD---_0RA0RA".
Definition tm' := TM_from_str "1LB0RC_1RA0LD_1RD---_1RE0LA_0RF0RF_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBADCE") 11%N 6%N. Qed.
End TM1111.

Module TM1112.
Definition tm := TM_from_str "1RB1LD_1RC1LB_1LA1RE_1LF1LA_0RB0RC_---0LC".
Definition tm' := TM_from_str "1LB1RD_1RC1LE_1RA1LC_0RC0RA_1LF1LB_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCAEDF") 6%N 11%N. Qed.
End TM1112.

Module TM1113.
Definition tm := TM_from_str "1RB---_0LC1RF_1RD1LC_0LB0RE_1LE0LF_1RA0RD".
Definition tm' := TM_from_str "1RB1LA_0LC0RF_0LA1RD_1RE0RB_1RC---_1LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECABFD") 13%N 5%N. Qed.
End TM1113.

Module TM1114.
Definition tm := TM_from_str "1RB---_1RC0RE_1RD0RA_1LE0RB_1RD0LF_1RC0LE".
Definition tm' := TM_from_str "1LB0RC_1RA0LE_1RD0RB_1RA0RF_1RD0LB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 9%N 9%N. Qed.
End TM1114.

Module TM1115.
Definition tm := TM_from_str "1RB0RC_1RC0LE_1RD1RF_1LE0RB_1RD0LB_0RA---".
Definition tm' := TM_from_str "1LB0RC_1RA0LC_1RD0LB_1RA1RE_0RF---_1RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 9%N 9%N. Qed.
End TM1115.

Module TM1116.
Definition tm := TM_from_str "1RB1LC_1RC1LA_1RD1LE_1RE0RB_0LC1RF_---0LA".
Definition tm' := TM_from_str "1RB1LF_1RC1LD_1RD0RA_0LB1RE_---0LF_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 6%N 12%N. Qed.
End TM1116.

Module TM1117.
Definition tm := TM_from_str "1RB0LB_1RC0RB_1LD0RA_1LA0LE_1LC0LF_1RD---".
Definition tm' := TM_from_str "1LB0RC_1LC0LE_1RD0LD_1RA0RD_1LA0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 9%N 9%N. Qed.
End TM1117.

Module TM1118.
Definition tm := TM_from_str "1RB0LF_1RC1RE_0LD0RE_0LA1LD_1RA1RA_---1LC".
Definition tm' := TM_from_str "1RB1RE_0LC0RE_0LD1LC_1RA0LF_1RD1RD_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 10%N 8%N. Qed.
End TM1118.

Module TM1119.
Definition tm := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LA0LF_1RD---".
Definition tm' := TM_from_str "1LB1LE_1RC0LC_0LA0RD_1RB0RD_0LD0LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 0%N 18%N. Qed.
End TM1119.

Module TM1120.
Definition tm := TM_from_str "1RB1LC_1RC0LD_0LB1RE_0RA1LD_1RF0LE_1RD---".
Definition tm' := TM_from_str "1RB---_0RC1LB_1RD1LE_1RE0LB_0LD1RF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBFA") 9%N 9%N. Qed.
End TM1120.

Module TM1121.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LC0LE_0LF1LD_0RA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LA0LE_0LF1LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 9%N 9%N. Qed.
End TM1121.

Module TM1122.
Definition tm := TM_from_str "1RB0RF_0RC1RF_1LD---_0LE0RE_1LA0RC_0RA0LD".
Definition tm' := TM_from_str "1LB---_0LC0RC_1LD0RA_1RE0RF_0RA1RF_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 19%N 0%N. Qed.
End TM1122.

Module TM1123.
Definition tm := TM_from_str "1RB1RF_1LC0RC_0LE0LD_1RA0LB_0RD1LE_1LB---".
Definition tm' := TM_from_str "1LB0RB_0LC0LD_0RD1LC_1RE0LA_1RA1RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABDCF") 3%N 16%N. Qed.
End TM1123.

Module TM1124.
Definition tm := TM_from_str "1RB0LA_1LC0RB_0LE0LD_0RD1LE_1LF---_1LA0RF".
Definition tm' := TM_from_str "1LB0RA_0LC0LF_1LD---_1LE0RD_1RA0LE_0RF1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFCD") 7%N 12%N. Qed.
End TM1124.

Module TM1125.
Definition tm := TM_from_str "1RB0RA_1LC0RD_1RD0LC_0LE1RA_0LF1LB_---0LE".
Definition tm' := TM_from_str "1RB0LA_0LC1RE_0LF1LD_1LA0RB_1RD0RE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABCF") 17%N 2%N. Qed.
End TM1125.

Module TM1126.
Definition tm := TM_from_str "1RB---_1RC0RF_1RD1RF_1LE0LE_0RC0LD_1RB0RA".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE0RF_1RA0RD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEABCD") 19%N 0%N. Qed.
End TM1126.

Module TM1127.
Definition tm := TM_from_str "1RB1RF_1RC0RA_1RD1RA_1LE0LE_0RC0LD_0LB---".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE1RF_1RA0RD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 19%N 0%N. Qed.
End TM1127.

Module TM1128.
Definition tm := TM_from_str "1RB0RB_1RC1LE_1LD0LF_1RA0RB_1LB0LC_---0RA".
Definition tm' := TM_from_str "1RB0RC_1RC0RC_1RD1LE_1LA0LF_1LC0LD_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 12%N 7%N. Qed.
End TM1128.

Module TM1129.
Definition tm := TM_from_str "1RB0RE_1RC0RB_1LD0LC_---0LE_1RF1RC_1RA0RE".
Definition tm' := TM_from_str "1RB0RF_1RC0RF_1RD0RC_1LE0LD_---0LF_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 2%N 17%N. Qed.
End TM1129.

Module TM1130.
Definition tm := TM_from_str "1RB---_1RC0RC_0LD0RF_1RE1LD_1RA0LE_1LD0RB".
Definition tm' := TM_from_str "1LB0RE_1RC1LB_1RD0LC_1RE---_1RF0RF_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBCA") 17%N 2%N. Qed.
End TM1130.

Module TM1131.
Definition tm := TM_from_str "1RB0LC_1LC0RC_1RA0LD_1RE0RF_1LA0LE_1RD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LD_1LD0RD_1RB0LE_1RA0RF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 20%N 0%N. Qed.
End TM1131.

Module TM1132.
Definition tm := TM_from_str "1RB0RF_1RC1RF_0LD0RD_1LA0RE_1LC---_0RA0LC".
Definition tm' := TM_from_str "1RB1RF_0LC0RC_1LE0RD_1LB---_1RA0RF_0RE0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 19%N 1%N. Qed.
End TM1132.

Module TM1133.
Definition tm := TM_from_str "1RB0LE_1RC1RD_1LB0RF_0RA1LA_0LD1LB_1RA---".
Definition tm' := TM_from_str "1RB1RC_1LA0RF_0RD1LD_1RA0LE_0LC1LA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 12%N 8%N. Qed.
End TM1133.

Module TM1134.
Definition tm := TM_from_str "1RB1RA_1LC0RF_1RA1LD_1LE0LC_0LB---_0RC0RA".
Definition tm' := TM_from_str "1LB0LD_0LC---_1LD0RF_1RE1LA_1RC1RE_0RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDABF") 12%N 9%N. Qed.
End TM1134.

Module TM1135.
Definition tm := TM_from_str "1RB0LD_1RC1RD_1RD0LA_0LE0RC_---1LF_1LC0LB".
Definition tm' := TM_from_str "1LB0LF_1RC0LE_0LD0RB_---1LA_1RF0LC_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 7%N 14%N. Qed.
End TM1135.

Module TM1136.
Definition tm := TM_from_str "1RB1RF_1RC0LC_1RD0RE_1LE0LD_0RA1LC_0RB---".
Definition tm' := TM_from_str "1RB0RC_1LC0LB_0RD1LA_1RF1RE_0RF---_1RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DFABCE") 20%N 1%N. Qed.
End TM1136.

Module TM1137.
Definition tm := TM_from_str "1RB1LE_1RC1RA_1LD0RE_---0LE_1LF0LF_0RB0LC".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_---0LD_1LE0LE_0RA0LB_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 18%N 3%N. Qed.
End TM1137.

Module TM1138.
Definition tm := TM_from_str "1RB0LD_1RC1RA_0RD0RB_1RE1LF_1LB---_1LA1LB".
Definition tm' := TM_from_str "1RB1RE_0RC0RA_1RD1LF_1LA---_1RA0LC_1LE1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 9%N 12%N. Qed.
End TM1138.

Module TM1139.
Definition tm := TM_from_str "1RB0LE_1RC0RE_0LD0RF_0LA1LA_1RA1LD_0RA---".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1RD0RA_0LE0RF_0LB1LB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 8%N 13%N. Qed.
End TM1139.

Module TM1140.
Definition tm := TM_from_str "1RB0LA_1RC1RA_0LD---_1RE1LD_1LA1RF_1RD0RE".
Definition tm' := TM_from_str "1RB0RC_1RC1LB_1LD1RA_1RE0LD_1RF1RD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBCA") 0%N 21%N. Qed.
End TM1140.

Module TM1141.
Definition tm := TM_from_str "1RB---_1RC0RC_0LD0RF_1RE1LD_1RA0LE_1RC0RB".
Definition tm' := TM_from_str "1RB0LA_1RC---_1RD0RD_0LE0RF_1RA1LE_1RD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 21%N 0%N. Qed.
End TM1141.

Module TM1142.
Definition tm := TM_from_str "1RB---_1RC0LF_0LD0RD_1RB1LE_0LA1LF_0LB0RB".
Definition tm' := TM_from_str "1RB0LF_0LC0RC_1RA1LD_0LE1LF_1RA---_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 15%N. Qed.
End TM1142.

Module TM1143.
Definition tm := TM_from_str "1RB---_1RC0LF_0LD0RA_---1LE_0LA1LF_0LB0RB".
Definition tm' := TM_from_str "1RB0LF_0LC0RE_---1LD_0LE1LF_1RA---_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 15%N. Qed.
End TM1143.

Module TM1144.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1RD0LC_0LA1RF_1RA0RB_0LA---".
Definition tm' := TM_from_str "1LB1RF_1RC0LB_0LE1RD_0LE---_1RA1LE_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCFD") 9%N 13%N. Qed.
End TM1144.

Module TM1145.
Definition tm := TM_from_str "1RB0LC_1RC---_1RD1RF_0LE0RD_0LA1LE_0RC1RA".
Definition tm' := TM_from_str "1RB1RF_0LC0RB_0LD1LC_1RE0LA_1RA---_0RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 2%N 20%N. Qed.
End TM1145.

Module TM1146.
Definition tm := TM_from_str "1RB1RF_1RC0RE_1LD0RA_1LE0LD_1LB0LE_0RB---".
Definition tm' := TM_from_str "1RB0RD_1LC0RE_1LD0LC_1LA0LD_1RA1RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 11%N 11%N. Qed.
End TM1146.

Module TM1147.
Definition tm := TM_from_str "1RB---_1RC0RA_1LD0LC_1RF0LE_1RD0LB_1LE0RE".
Definition tm' := TM_from_str "1RB0LC_1LC0RC_1RA0LD_1RE0RF_1LA0LE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEACB") 13%N 9%N. Qed.
End TM1147.

Module TM1148.
Definition tm := TM_from_str "1RB0LF_1RC---_0RD0LE_1LC1RE_0LF0RB_0LA1RD".
Definition tm' := TM_from_str "1RB---_0RC0LD_1LB1RD_0LE0RA_0LF1RC_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 19%N 3%N. Qed.
End TM1148.

Module TM1149.
Definition tm := TM_from_str "1RB1RF_1RC1LB_1LC0LD_---1LE_1RA1LF_1RA0RB".
Definition tm' := TM_from_str "1RB0RC_1RC1RA_1RD1LC_1LD0LE_---1LF_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 8%N 14%N. Qed.
End TM1149.

Module TM1150.
Definition tm := TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA0RD_0LA1LF_0LA---".
Definition tm' := TM_from_str "1LB0RA_0LC1LE_0LD1LF_1RA1LA_1LD0RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABECF") 3%N 20%N. Qed.
End TM1150.

Module TM1151.
Definition tm := TM_from_str "1RB0RD_1RC0LE_1RD0LB_1LB0RF_0LA1LC_1RA---".
Definition tm' := TM_from_str "1RB0LC_1LC0RF_1RA0LD_0LE1LA_1RC0RB_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECABDF") 17%N 6%N. Qed.
End TM1151.

Module TM1152.
Definition tm := TM_from_str "1RB0LD_1RC1LF_1RD0LA_0LE0RC_---1LF_1LC0LB".
Definition tm' := TM_from_str "1LB0LF_1RC0LE_0LD0RB_---1LA_1RF0LC_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 7%N 16%N. Qed.
End TM1152.

Module TM1153.
Definition tm := TM_from_str "1RB0RF_1RC---_0RD1LD_1RE1RF_1LC0LE_0RB0RA".
Definition tm' := TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 20%N 3%N. Qed.
End TM1153.

Module TM1154.
Definition tm := TM_from_str "1RB---_1RC0LF_0LD0RA_1LE0RC_0LA1LF_0LB0RB".
Definition tm' := TM_from_str "1LB0RE_0LC1LF_1RD---_1RE0LF_0LA0RC_0LD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 8%N 15%N. Qed.
End TM1154.

Module TM1155.
Definition tm := TM_from_str "1RB---_1RC0LF_0LD0RC_0RA1LE_0LA1LF_0LB0RB".
Definition tm' := TM_from_str "1RB0LF_0LC0RB_0RE1LD_0LE1LF_1RA---_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 6%N 17%N. Qed.
End TM1155.

Module TM1156.
Definition tm := TM_from_str "1RB0LD_1RC0LF_1LC0RA_1LE---_0LA1LF_0LB0RB".
Definition tm' := TM_from_str "1LB---_0LC1LF_1RD0LA_1RE0LF_1LE0RC_0LD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 8%N 15%N. Qed.
End TM1156.

Module TM1157.
Definition tm := TM_from_str "1RB1LA_1RC1RD_1LA0LA_1RF0RE_1LC1RE_---1RB".
Definition tm' := TM_from_str "1LB1RA_1LC0LC_1RD1LC_1RB1RE_1RF0RA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBEAF") 16%N 7%N. Qed.
End TM1157.

Module TM1158.
Definition tm := TM_from_str "1RB1LA_1RC1RD_1LA0LA_1RF0RE_1LC1RE_---0RA".
Definition tm' := TM_from_str "1LB1RA_1LC0LC_1RD1LC_1RB1RE_1RF0RA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBEAF") 16%N 7%N. Qed.
End TM1158.

Module TM1159.
Definition tm := TM_from_str "1RB1LD_1RC0LE_0LA0RA_0LF1LE_0LB0RB_0RC---".
Definition tm' := TM_from_str "1RB0LF_0LC0RC_1RA1LD_0LE1LF_0RB---_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDFE") 6%N 17%N. Qed.
End TM1159.

Module TM1160.
Definition tm := TM_from_str "1RB1RD_1LC0RE_1LA1LD_0LC0LE_1LF0RA_0LB---".
Definition tm' := TM_from_str "1LB0RE_0LC---_1LD0RA_1LE1LF_1RC1RF_0LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDFAB") 5%N 19%N. Qed.
End TM1160.

Module TM1161.
Definition tm := TM_from_str "1RB1LA_1LC1RF_1RD0LC_0LD1RE_0LA---_1RA0RB".
Definition tm' := TM_from_str "1LB1RF_1RC0LB_0LC1RD_0LE---_1RA1LE_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 11%N 13%N. Qed.
End TM1161.

Module TM1162.
Definition tm := TM_from_str "1RB0RD_1LC0LA_1RD1LB_0LF0RE_0LA1RA_0LD---".
Definition tm' := TM_from_str "1LB0LE_1RC1LA_0LF0RD_0LE1RE_1RA0RC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 15%N 9%N. Qed.
End TM1162.

Module TM1163.
Definition tm := TM_from_str "1RB1LD_1RC0RE_1RD1RF_1LE0LA_0LB1RA_0RB---".
Definition tm' := TM_from_str "1RB1RF_1LC0LD_0LE1RD_1RE1LB_1RA0RC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 15%N 9%N. Qed.
End TM1163.

Module TM1164.
Definition tm := TM_from_str "1RB0LF_1RC0RE_1LD0LB_1LA0LD_1RA---_0LB0LF".
Definition tm' := TM_from_str "1RB---_1RC0LF_1RD0RA_1LE0LC_1LB0LE_0LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 10%N 14%N. Qed.
End TM1164.

Module TM1165.
Definition tm := TM_from_str "1RB1RF_1RC1LB_1LC0LD_---1LE_0RE1LF_1RA0RB".
Definition tm' := TM_from_str "1RB0RC_1RC1RA_1RD1LC_1LD0LE_---1LF_0RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 9%N 15%N. Qed.
End TM1165.

Module TM1166.
Definition tm := TM_from_str "1RB---_1RC0RD_1LB0RA_1RF0LE_1RD0LD_1LD0RB".
Definition tm' := TM_from_str "1LB0RC_1RA0LE_1RD0RB_1LC0RF_1RB0LB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDBEA") 12%N 12%N. Qed.
End TM1166.

Module TM1167.
Definition tm := TM_from_str "1RB0RA_1LC0LF_1RD0LB_---1RE_1RA0RB_0RC1LB".
Definition tm' := TM_from_str "1LB0LF_1RC0LA_---1RD_1RE0RA_1RA0RE_0RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 4%N 21%N. Qed.
End TM1167.

Module TM1168.
Definition tm := TM_from_str "1RB0LD_1RC1LF_1RD0LA_1LE0RC_---1RF_1LC0LB".
Definition tm' := TM_from_str "1LB0LE_1RC0LF_1LD0RB_---1RA_1RB1LA_1RE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEBCDA") 7%N 18%N. Qed.
End TM1168.

Module TM1169.
Definition tm := TM_from_str "1RB---_1RC1RF_1LD0RC_0LE1LD_1RA0RF_0LD1RE".
Definition tm' := TM_from_str "1RB0RF_1RC---_1RD1RF_1LE0RD_0LA1LE_0LE1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 25%N 0%N. Qed.
End TM1169.

Module TM1170.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1RD0LC_0LA0RF_1RA0RB_0LC---".
Definition tm' := TM_from_str "1LB1RF_1RC0LB_0LE0RD_0LB---_1RA1LE_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCFD") 9%N 17%N. Qed.
End TM1170.

Module TM1171.
Definition tm := TM_from_str "1RB0LE_1RC0LA_1RD0RA_1LB1RF_0RA0LB_0RD---".
Definition tm' := TM_from_str "1RB0RD_1LC1RF_1RA0LD_1RC0LE_0RD0LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCABEF") 20%N 6%N. Qed.
End TM1171.

Module TM1172.
Definition tm := TM_from_str "1RB1LF_1RC1RD_1LD0LC_1RE0RD_1LA0RA_0LC---".
Definition tm' := TM_from_str "1RB1RC_1LC0LB_1RD0RC_1LE0RE_1RA1LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 25%N 1%N. Qed.
End TM1172.

Module TM1173.
Definition tm := TM_from_str "1RB1RF_1RC1RD_1LD0LE_1RA0LC_0LB1LD_0RA---".
Definition tm' := TM_from_str "1LB0LF_1RC0LA_1RE1RD_0RC---_1RA1RB_0LE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABFD") 8%N 19%N. Qed.
End TM1173.

Module TM1174.
Definition tm := TM_from_str "1RB---_1LC1RD_0LD0LB_0LE0RF_1RA0RA_0RC1RA".
Definition tm' := TM_from_str "1LB1RC_0LC0LA_0LD0RF_1RE0RE_1RA---_0RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 28%N 0%N. Qed.
End TM1174.

Module TM1175.
Definition tm := TM_from_str "1RB0RF_1RC1RE_1RD1RF_1LD0LE_1LA0RD_---0RB".
Definition tm' := TM_from_str "1RB1RF_1LB0LC_1LD0RB_1RE0RF_1RA1RC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 18%N 10%N. Qed.
End TM1175.

Module TM1176.
Definition tm := TM_from_str "1RB---_1RC0LF_0RD0RD_1RE0LA_1RF0LB_1LE0RA".
Definition tm' := TM_from_str "1RB0LE_0RC0RC_1RD0LF_1RE0LA_1LD0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 3%N 25%N. Qed.
End TM1176.

Module TM1177.
Definition tm := TM_from_str "1RB1RE_1LC0RB_0LD0LC_1RD0LA_1RF0RF_0RA---".
Definition tm' := TM_from_str "1RB0RB_0RC---_1RD1RA_1LE0RD_0LF0LE_1RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 15%N 14%N. Qed.
End TM1177.

Module TM1178.
Definition tm := TM_from_str "1RB1RE_1RC1LD_1LB1RA_1LC0LB_0RF1RC_---1RE".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LB0LA_1RA1RE_0RF1RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 17%N 12%N. Qed.
End TM1178.

Module TM1179.
Definition tm := TM_from_str "1RB0RC_1RC---_1LD1RF_0RE1LD_0LE1RA_1RD0LF".
Definition tm' := TM_from_str "1RB---_1LC1RF_0RD1LC_0LD1RE_1RA0RB_1RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 9%N 21%N. Qed.
End TM1179.

Module TM1180.
Definition tm := TM_from_str "1RB0RC_1RC---_1LD1RF_0RE1LD_0LA1RA_1RD0LF".
Definition tm' := TM_from_str "1RB---_1LC1RF_0RD1LC_0LE1RE_1RA0RB_1RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 9%N 21%N. Qed.
End TM1180.

Module TM1181.
Definition tm := TM_from_str "1RB0LB_1RC1LB_1LC0RD_1LE1RD_0LF1LA_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LB0RC_1LD1RC_0LF1LE_1RA0LA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 12%N 18%N. Qed.
End TM1181.

Module TM1182.
Definition tm := TM_from_str "1RB1LF_0RC1LC_1RD1LA_1RE0RD_1LE0LC_0LB---".
Definition tm' := TM_from_str "1RB0RA_1LB0LC_1RA1LD_1RF1LE_0LF---_0RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DFCABE") 5%N 26%N. Qed.
End TM1182.

Module TM1183.
Definition tm := TM_from_str "1RB0RB_1LC1RD_1RE0LD_0LE1LF_1LB0RA_---0LE".
Definition tm' := TM_from_str "1RB0LD_1LC0RF_1LA1RD_0LB1LE_---0LB_1RC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCADBE") 15%N 16%N. Qed.
End TM1183.

Module TM1184.
Definition tm := TM_from_str "1RB0RF_1RC0LD_0RD0RB_1LE0RA_0LA1LC_1LE---".
Definition tm' := TM_from_str "1LB---_0LC1LE_1RD0RA_1RE0LF_0RF0RD_1LB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 13%N 18%N. Qed.
End TM1184.

Module TM1185.
Definition tm := TM_from_str "1RB1RD_1LC1RF_0LD0LC_1RE1LB_0RB---_1RC0RA".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD1RE_0LA0LD_1RD0RF_1RC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 16%N 16%N. Qed.
End TM1185.

Module TM1186.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE---_1RA1LF_1RC0RA".
Definition tm' := TM_from_str "1LB0LE_0LC---_1RD1LF_1RE0RF_1LA0RD_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 23%N 9%N. Qed.
End TM1186.

Module TM1187.
Definition tm := TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA1LE_1LF0RC_1RD---".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0RD_1LE1RB_1LB0LD_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBFA") 10%N 22%N. Qed.
End TM1187.

Module TM1188.
Definition tm := TM_from_str "1RB1LE_1RC1RD_1LD0RB_1LA1LC_0LC0LF_1LB---".
Definition tm' := TM_from_str "1RB1RC_1LC0RA_1LD1LB_1RA1LE_0LB0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 24%N 8%N. Qed.
End TM1188.

Module TM1189.
Definition tm := TM_from_str "1RB1LD_1LC0RA_1RE0LD_0LE---_1LB0RF_1RB0RB".
Definition tm' := TM_from_str "1RB0LE_1LC0RF_1LA0RD_1RC1LE_0LB---_1RC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEBF") 15%N 18%N. Qed.
End TM1189.

Module TM1190.
Definition tm := TM_from_str "1RB---_1LC0RE_0LD1LB_1LE0RB_1LF1RD_1RD0LA".
Definition tm' := TM_from_str "1LB1RC_1RC0LF_1LA0RD_1LE0RA_0LC1LD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDECAB") 14%N 19%N. Qed.
End TM1190.

Module TM1191.
Definition tm := TM_from_str "1RB0LA_1RC1LF_0RD0RB_0RE0RA_1LE0LA_0LE---".
Definition tm' := TM_from_str "1RB1LF_0RC0RA_0RD0RE_1LD0LE_1RA0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 14%N 19%N. Qed.
End TM1191.

Module TM1192.
Definition tm := TM_from_str "1RB0LA_1RC1LF_0RD0RB_0RE0RA_1LE0LA_0LA---".
Definition tm' := TM_from_str "1RB1LF_0RC0RA_0RD0RE_1LD0LE_1RA0LE_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 14%N 19%N. Qed.
End TM1192.

Module TM1193.
Definition tm := TM_from_str "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1LC0LA_---0RB".
Definition tm' := TM_from_str "1LB0LF_1RC1LD_1RA1RC_1LA1LE_1LA0LB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 9%N 24%N. Qed.
End TM1193.

Module TM1194.
Definition tm := TM_from_str "1RB---_1RC1RE_1LD1LE_1RB0LC_0RF0RD_1RC1RA".
Definition tm' := TM_from_str "1RB1RD_1LC1LD_1RA0LB_0RE0RC_1RB1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 23%N 12%N. Qed.
End TM1194.

Module TM1195.
Definition tm := TM_from_str "1RB0LA_1RC0LF_0RD0RB_0RE0RA_1LE0LA_1RE---".
Definition tm' := TM_from_str "1RB0LF_0RC0RA_0RD0RE_1LD0LE_1RA0LE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 14%N 21%N. Qed.
End TM1195.

Module TM1196.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA1LF_0LC1RE_0RB---_0LB0RF".
Definition tm' := TM_from_str "1RB1RE_1LC1LF_1RA0LD_0LB1RE_0RA---_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 15%N 20%N. Qed.
End TM1196.

Module TM1197.
Definition tm := TM_from_str "1RB0LD_1RC1RF_1LA1LE_0LC1RE_0LB0RE_0RB---".
Definition tm' := TM_from_str "1RB1RE_1LC1LF_1RA0LD_0LB1RF_0RA---_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDFE") 15%N 20%N. Qed.
End TM1197.

Module TM1198.
Definition tm := TM_from_str "1RB1LD_1RC1RB_1LA0LF_0RD1LE_1LC0LA_---0RB".
Definition tm' := TM_from_str "1LB0LF_1RC1LD_1RA1RC_0RD1LE_1LA0LB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 9%N 26%N. Qed.
End TM1198.

Module TM1199.
Definition tm := TM_from_str "1RB1LD_1RC1RB_1LA0LF_1LC1LE_0RA0LA_---0RB".
Definition tm' := TM_from_str "1LB0LF_1RC1LD_1RA1RC_1LA1LE_0RB0LB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 11%N 24%N. Qed.
End TM1199.

Module TM1200.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD1RB_---1LE_0RE1LA_0LE1LC".
Definition tm' := TM_from_str "1RB0RE_1LC1RA_---1LD_0RD1LE_1RA0LF_0LD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 9%N 27%N. Qed.
End TM1200.

Module TM1201.
Definition tm := TM_from_str "1RB0LB_1LC---_1RE1LD_0LC0RA_1RD0RF_1RC1LB".
Definition tm' := TM_from_str "1RB0RF_0LC0RD_1RA1LB_1RE0LE_1LC---_1RC1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECBAF") 29%N 8%N. Qed.
End TM1201.

Module TM1202.
Definition tm := TM_from_str "1RB0RF_1RC0LD_0RD0RB_1LE0RA_0LA1LC_0LC---".
Definition tm' := TM_from_str "1LB0RC_0LC1LE_1RD0RF_1RE0LA_0RA0RD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 17%N 20%N. Qed.
End TM1202.

Module TM1203.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1LA_1RE0LE_1RF1RA_0LC0LE".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0LD_1RE1RF_0LB0LD_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 21%N 17%N. Qed.
End TM1203.

Module TM1204.
Definition tm := TM_from_str "1RB---_1RC0RB_0LD0RF_0LE1LE_1LB0LC_1LC1RA".
Definition tm' := TM_from_str "1LB1RF_0LC0RA_0LD1LD_1LE0LB_1RB0RE_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEBCDA") 20%N 18%N. Qed.
End TM1204.

Module TM1205.
Definition tm := TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LE1LA_0RC1LC_1RC---".
Definition tm' := TM_from_str "1LB0RF_1RC0LE_1RA1RD_0RB1LB_0LD1LC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABEDF") 32%N 7%N. Qed.
End TM1205.

Module TM1206.
Definition tm := TM_from_str "1RB1RF_1LC1RE_0LD1RC_0LE0RB_1LA0RA_---1RD".
Definition tm' := TM_from_str "1LB1RD_0LC1RB_0LD0RA_1LE0RE_1RA1RF_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 22%N 17%N. Qed.
End TM1206.

Module TM1207.
Definition tm := TM_from_str "1RB0RE_1LC0LA_0LD1LB_1RE1LF_1RA0LF_0LA---".
Definition tm' := TM_from_str "1LB0LE_0LC1LA_1RD1LF_1RE0LF_1RA0RD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 14%N 25%N. Qed.
End TM1207.

Module TM1208.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1LA_1RE0LE_1RF1RA_0LC1RB".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0LD_1RE1RF_0LB1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 21%N 19%N. Qed.
End TM1208.

Module TM1209.
Definition tm := TM_from_str "1RB1LC_1RC1RE_1LA0LD_0RB0LD_1RA0RF_---0RC".
Definition tm' := TM_from_str "1RB0RF_1RC1LD_1RD1RA_1LB0LE_0RC0LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 19%N 21%N. Qed.
End TM1209.

Module TM1210.
Definition tm := TM_from_str "1RB1RE_0RC0RC_1RD0RF_0LA0LD_1RF---_1LD0RA".
Definition tm' := TM_from_str "1RB0RE_0LC0LB_1RF1RD_1RE---_1LB0RC_0RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFABDE") 25%N 17%N. Qed.
End TM1210.

Module TM1211.
Definition tm := TM_from_str "1RB0LA_1RC0RB_1RD1LE_0LE0RE_0RF1LA_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0RB_1RF1LD_0RA1LE_1RB0LE_0LD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCFDA") 15%N 27%N. Qed.
End TM1211.

Module TM1212.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1LA_1RE0LF_1RF1RA_1LA0LE".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0LE_1RE1RF_1LF0LD_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 23%N 19%N. Qed.
End TM1212.

Module TM1213.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA1LC_0RA---".
Definition tm' := TM_from_str "1LB0RE_0LC0LA_0LD1LA_1RE0LF_1RA0RD_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 15%N 28%N. Qed.
End TM1213.

Module TM1214.
Definition tm := TM_from_str "1RB0RE_1RC1RA_1RD0RA_1LE0LF_0LA1LC_---1LD".
Definition tm' := TM_from_str "1RB0RE_1LC0LD_0LE1LA_---1LB_1RF0RC_1RA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 28%N 16%N. Qed.
End TM1214.

Module TM1215.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1LA_1RE0LF_1RF1RA_1LA1RB".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0LE_1RE1RF_1LF1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 23%N 21%N. Qed.
End TM1215.

Module TM1216.
Definition tm := TM_from_str "1RB0RD_0RC1RE_1LD1RA_1LB0RC_0RF0LE_0LC---".
Definition tm' := TM_from_str "1LB0RC_0RC1RE_1LA1RD_1RB0RA_0RF0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCAEF") 23%N 23%N. Qed.
End TM1216.

Module TM1217.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD1RF_1LA0LD_1RA0RD_1RE---".
Definition tm' := TM_from_str "1RB0RE_1RC1LA_1RD0RC_1LE1RF_1LB0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 34%N 12%N. Qed.
End TM1217.

Module TM1218.
Definition tm := TM_from_str "1RB---_1RC1RD_1LD0LF_0RB1LE_1LC0LA_0LD0RD".
Definition tm' := TM_from_str "1RB1RC_1LC0LF_0RA1LD_1LB0LE_1RA---_0LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 20%N 26%N. Qed.
End TM1218.

Module TM1219.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA1RF_1RA1LA_0RA0LA_1RE---".
Definition tm' := TM_from_str "1RB---_0RC0LC_1RD0LF_1RE1RB_1LC1RA_1RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 13%N 33%N. Qed.
End TM1219.

Module TM1220.
Definition tm := TM_from_str "1RB0RC_1LC1LE_1RA0LD_1LE0LF_0LC0RA_0LA---".
Definition tm' := TM_from_str "1LB0LF_0LC0RD_1RD0LA_1RE0RC_1LC1LB_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 45%N 2%N. Qed.
End TM1220.

Module TM1221.
Definition tm := TM_from_str "1RB1LA_1RC0RD_0LA0RB_1LE0RD_0LF---_1LC1LD".
Definition tm' := TM_from_str "1LB0RA_0LC---_1LD1LA_0LE0RF_1RF1LE_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFDABC") 28%N 19%N. Qed.
End TM1221.

Module TM1222.
Definition tm := TM_from_str "1RB0LE_0RC---_0RD0RA_1RE1RC_0LF1RD_1RA1LF".
Definition tm' := TM_from_str "1RB1RE_0LC1RA_1RD1LC_1RF0LB_0RA0RD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DFEABC") 33%N 16%N. Qed.
End TM1222.

Module TM1223.
Definition tm := TM_from_str "1RB0RA_1LC1RC_1RF0LD_1LE0LD_0LB---_1LA1RF".
Definition tm' := TM_from_str "1LB0LA_0LC---_1LD1RD_1RE0LA_1LF1RE_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 23%N 26%N. Qed.
End TM1223.

Module TM1224.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA0RF_1RA1LA_0RA0LA_1LA---".
Definition tm' := TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LB0RF_0RB0LB_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 13%N 36%N. Qed.
End TM1224.

Module TM1225.
Definition tm := TM_from_str "1RB1RD_1LC0RA_0LD0LB_0RE0LF_1RA1RE_---0LC".
Definition tm' := TM_from_str "1LB0RE_0LC0LA_0RD0LF_1RE1RD_1RA1RC_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 24%N 26%N. Qed.
End TM1225.

Module TM1226.
Definition tm := TM_from_str "1RB0LC_1LA0RF_1LD1LD_0LE0LA_1RA1RE_0RE---".
Definition tm' := TM_from_str "1LB0RC_1RA0LE_0RD---_1RB1RD_1LF1LF_0LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BAEFDC") 23%N 28%N. Qed.
End TM1226.

Module TM1227.
Definition tm := TM_from_str "1RB0RF_1RC---_1LD1RA_0LA1LE_0RC0LF_1RE0LD".
Definition tm' := TM_from_str "1RB---_1LC1RE_0LE1LD_0RB0LF_1RA0RF_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 32%N 19%N. Qed.
End TM1227.

Module TM1228.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LB0RB_1LB1RB_1LD---".
Definition tm' := TM_from_str "1LB---_0LC0RC_1LD0RF_1LE1LB_1RC1LA_1LC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDBFA") 37%N 15%N. Qed.
End TM1228.

Module TM1229.
Definition tm := TM_from_str "1RB0LD_1RC0LC_1LA1RE_1RA1LA_1RF---_0RA0LA".
Definition tm' := TM_from_str "1RB---_0RC0LC_1RD0LF_1RE0LE_1LC1RA_1RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 15%N 37%N. Qed.
End TM1229.

Module TM1230.
Definition tm := TM_from_str "1RB0RA_1LC1RC_1RF0LD_1LE0LD_0LB---_1LA0LB".
Definition tm' := TM_from_str "1LB0LA_0LC---_1LD1RD_1RE0LA_1LF0LC_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDABE") 25%N 30%N. Qed.
End TM1230.

Module TM1231.
Definition tm := TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LB0RF_0RB0LB_1LB---".
Definition tm' := TM_from_str "1LB---_1RC0LF_1RE1RD_0RB0LB_1LB0RA_1RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCEDA") 16%N 39%N. Qed.
End TM1231.

Module TM1232.
Definition tm := TM_from_str "1RB0RE_1RC0RA_1LD0LB_1LA1LC_---1RF_0LF0LD".
Definition tm' := TM_from_str "1RB0RD_1LC0LA_1LD1LB_1RA0RE_---1RF_0LF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 10%N 46%N. Qed.
End TM1232.

Module TM1233.
Definition tm := TM_from_str "1RB0RC_1RC0RA_1LD1LE_---0LE_1RF0LF_0LB1RE".
Definition tm' := TM_from_str "1RB0RF_1LC1LD_---0LD_1RE0LE_0LA1RD_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 20%N 37%N. Qed.
End TM1233.

Module TM1234.
Definition tm := TM_from_str "1RB0RE_1LC0LF_1RA0LD_1RC0LB_1RA---_1LC0RD".
Definition tm' := TM_from_str "1LB0RF_1RC0LF_1RE0RD_1RC---_1LB0LA_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEBFDA") 8%N 52%N. Qed.
End TM1234.

Module TM1235.
Definition tm := TM_from_str "1RB0RE_1LC0RD_1LA0LB_1LB0RA_1RF0LD_---0RD".
Definition tm' := TM_from_str "1LB0LC_1RC0RE_1LA0RD_1LC0RB_1RF0LD_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 52%N 8%N. Qed.
End TM1235.

Module TM1236.
Definition tm := TM_from_str "1RB1LD_1LC0RF_1LA0RA_1LE---_0LB0RB_1LB1RB".
Definition tm' := TM_from_str "1LB---_0LC0RC_1LD0RF_1LE0RE_1RC1LA_1LC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDABF") 43%N 17%N. Qed.
End TM1236.

Module TM1237.
Definition tm := TM_from_str "1RB1RB_1RC0RE_1RD0RA_1RE0LD_1LF0RA_---1LD".
Definition tm' := TM_from_str "1RB0RD_1RC0RF_1RD0LC_1LE0RF_---1LC_1RA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 45%N 15%N. Qed.
End TM1237.

Module TM1238.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1LA_1RE0LF_1RF1RA_1LD1RB".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0LE_1RE1RF_1LC1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 31%N 29%N. Qed.
End TM1238.

Module TM1239.
Definition tm := TM_from_str "1RB1RD_1LC1RE_0RE0LD_0LC0LB_0RA0RF_1RA---".
Definition tm' := TM_from_str "1LB1RC_0RC0LF_0RE0RD_1RE---_1RA1RF_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFCD") 61%N 0%N. Qed.
End TM1239.

Module TM1240.
Definition tm := TM_from_str "1RB0RF_1LC---_1RD0LC_1RE1RA_1LD1RC_1LB0RE".
Definition tm' := TM_from_str "1LB---_1RC0LB_1RE1RD_1RA0RF_1LC1RB_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 40%N 24%N. Qed.
End TM1240.

Module TM1241.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD0LB_0LE1LC_1RA1LF_0LB---".
Definition tm' := TM_from_str "1RB0RE_1LC0LA_0LD1LB_1RE1LF_1RA0LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 35%N 29%N. Qed.
End TM1241.

Module TM1242.
Definition tm := TM_from_str "1RB0LF_1RC1LF_1RD1LE_1RE0RB_0LC0RA_1LC---".
Definition tm' := TM_from_str "1RB0RE_0LC0RD_1RA1LB_1RE0LF_1RC1LF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 50%N 16%N. Qed.
End TM1242.

Module TM1243.
Definition tm := TM_from_str "1RB0RD_1RC1RF_1LD0LE_1RA0LC_1LC0RB_0RA---".
Definition tm' := TM_from_str "1RB0LD_1RC0RA_1RD1RF_1LA0LE_1LD0RC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 23%N 43%N. Qed.
End TM1243.

Module TM1244.
Definition tm := TM_from_str "1RB---_1RC1RF_0RD0RE_1LE0RB_0LF0RF_1RA0LD".
Definition tm' := TM_from_str "1RB0LE_1RC---_1RD1RA_0RE0RF_1LF0RC_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 29%N 37%N. Qed.
End TM1244.

Module TM1245.
Definition tm := TM_from_str "1RB0RF_1RC0RA_0RD1LF_1RE1LA_1LF---_1LC0LF".
Definition tm' := TM_from_str "1RB0RF_0RC1LE_1RD1LF_1LE---_1LB0LE_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 26%N 40%N. Qed.
End TM1245.

Module TM1246.
Definition tm := TM_from_str "1RB0LA_1RC---_1LC0RD_0RE1RE_1LF1RA_1LF0LA".
Definition tm' := TM_from_str "1RB---_1LB0RC_0RD1RD_1LE1RF_1LE0LF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 35%N 33%N. Qed.
End TM1246.

Module TM1247.
Definition tm := TM_from_str "1RB0LA_1RC---_1LC0RD_0RE1RE_1LF1RA_1LE0LA".
Definition tm' := TM_from_str "1RB---_1LB0RC_0RD1RD_1LE1RF_1LD0LF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 35%N 33%N. Qed.
End TM1247.

Module TM1248.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA0LF_0LE0LC_1RA---_1LA0RE".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_0LD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEFDA") 39%N 29%N. Qed.
End TM1248.

Module TM1249.
Definition tm := TM_from_str "1RB0RF_1RC0RA_0RD1LF_0RE1LA_1LB---_1LC0LF".
Definition tm' := TM_from_str "1RB0RF_0RC1LE_0RD1LF_1LA---_1LB0LE_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 28%N 42%N. Qed.
End TM1249.

Module TM1250.
Definition tm := TM_from_str "1RB0LD_1RC0RA_1LA1RE_1RE0LE_1RA0RF_1LC---".
Definition tm' := TM_from_str "1LB---_1LC1RF_1RD0LE_1RB0RC_1RF0LF_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBEFA") 13%N 57%N. Qed.
End TM1250.

Module TM1251.
Definition tm := TM_from_str "1RB---_1LC1LE_0LD0LB_1LA1RF_1LB0RD_1RE1RB".
Definition tm' := TM_from_str "1LB1RE_1RC---_1LF1LD_1LC0RA_1RD1RC_0LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCFADE") 34%N 38%N. Qed.
End TM1251.

Module TM1252.
Definition tm := TM_from_str "1RB1LD_1LC1RF_0RD0LB_1RA1RE_0RA1RC_0RC---".
Definition tm' := TM_from_str "1LB1RF_0RC0LA_1RE1RD_0RE1RB_1RA1LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 15%N 58%N. Qed.
End TM1252.

Module TM1253.
Definition tm := TM_from_str "1RB0RC_1RC1RB_1RD1RA_1LE1LF_0LA1LD_---1LA".
Definition tm' := TM_from_str "1RB1RD_1LC1LF_0LD1LB_1RE0RA_1RA1RE_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 37%N 36%N. Qed.
End TM1253.

Module TM1254.
Definition tm := TM_from_str "1RB1RA_1RC1RE_1LD1LE_---0LC_1LF0RB_0RA1LE".
Definition tm' := TM_from_str "1LB0RD_0RC1LA_1RD1RC_1RE1RA_1LF1LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 44%N 29%N. Qed.
End TM1254.

Module TM1255.
Definition tm := TM_from_str "1RB1LE_1LC1RD_1LA0RB_1RC0RB_1LF0LC_---0LD".
Definition tm' := TM_from_str "1LB0RC_1RC1LE_1LA1RD_1RA0RC_1LF0LA_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 35%N 40%N. Qed.
End TM1255.

Module TM1256.
Definition tm := TM_from_str "1RB---_1RC0RF_1LD0RB_0LE1LD_1LB0LC_1RA1RC".
Definition tm' := TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RA0RE_1RF1RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDABCE") 44%N 31%N. Qed.
End TM1256.

Module TM1257.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD0RA_1LB0LF_0LF1LF_0LB0RB".
Definition tm' := TM_from_str "1RB0RF_1LC0LE_1RA0LD_0LE1LE_0LC0RC_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 50%N 26%N. Qed.
End TM1257.

Module TM1258.
Definition tm := TM_from_str "1RB1RF_1LC1LF_1RA0LD_1RE0LB_0RC---_0RA0RD".
Definition tm' := TM_from_str "1LB1LD_1RC0LE_1RA1RD_0RC0RE_1RF0LA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABEFD") 33%N 44%N. Qed.
End TM1258.

Module TM1259.
Definition tm := TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD0RD".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LA0RF_0RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 45%N 32%N. Qed.
End TM1259.

Module TM1260.
Definition tm := TM_from_str "1RB0LC_1RC1RA_1LD1LF_---0LE_1LA1RC_0LB0RB".
Definition tm' := TM_from_str "1LB1RD_1RC0LD_1RD1RB_1LE1LF_---0LA_0LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 31%N 46%N. Qed.
End TM1260.

Module TM1261.
Definition tm := TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LE_1RA1RF_0LB1LD".
Definition tm' := TM_from_str "1LB---_1LC1LE_1RD0LF_1RA0RE_1RC1RF_0LD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 51%N 26%N. Qed.
End TM1261.

Module TM1262.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD1RE_0LB0LE_1RF0LD_0RC---".
Definition tm' := TM_from_str "1RB0RF_1LC1RD_0LA0LD_1RE0LC_0RB---_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 15%N 63%N. Qed.
End TM1262.

Module TM1263.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LD1RE_0LB0LE_1RF0LD_0RC---".
Definition tm' := TM_from_str "1RB0RF_1LC1RD_0LA0LD_1RE0LC_0RB---_1RA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 15%N 63%N. Qed.
End TM1263.

Module TM1264.
Definition tm := TM_from_str "1RB0LC_1RC0RF_1LD1LA_1RA1LE_---1LB_1LA0RA".
Definition tm' := TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LA1LB_---1LC_1LB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 21%N 57%N. Qed.
End TM1264.

Module TM1265.
Definition tm := TM_from_str "1RB0RC_1RC0LC_1RD1RA_1LE1LF_0LA1LD_---1LA".
Definition tm' := TM_from_str "1RB1RD_1LC1LF_0LD1LB_1RE0RA_1RA0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 48%N 35%N. Qed.
End TM1265.

Module TM1266.
Definition tm := TM_from_str "1RB0LC_1RC1RF_1RD0LE_1RE0RB_1LC1LA_0RA---".
Definition tm' := TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RB1RF_1RD0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDBCAF") 23%N 60%N. Qed.
End TM1266.

Module TM1267.
Definition tm := TM_from_str "1RB1LD_1LC0RB_1RD0LB_1LE0RC_0RC1LF_1LA---".
Definition tm' := TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE---_1RF1LB_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 46%N 38%N. Qed.
End TM1267.

Module TM1268.
Definition tm := TM_from_str "1RB1LC_1LC0RA_0LD1LB_1RE0LE_0RB0LF_---0RA".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD0RE_0LA1LC_1RC1LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDABF") 40%N 45%N. Qed.
End TM1268.

Module TM1269.
Definition tm := TM_from_str "1RB0LE_1RC0RD_1LD---_1RA1RE_0LB1LF_1LA1LD".
Definition tm' := TM_from_str "1LB---_1RC1RD_1RF0LD_0LF1LE_1LC1LB_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFABDE") 54%N 32%N. Qed.
End TM1269.

Module TM1270.
Definition tm := TM_from_str "1RB0RF_1LC0RB_0LF0LD_0LE---_1LC1LA_0RA1LE".
Definition tm' := TM_from_str "1LB0RA_0LC0LF_0RD1LE_1RA0RC_1LB1LD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABFEC") 48%N 40%N. Qed.
End TM1270.

Module TM1271.
Definition tm := TM_from_str "1RB1LC_1LC0RB_0LF0LD_0LE---_1LC1LA_0RA1LE".
Definition tm' := TM_from_str "1LB0RA_0LC0LF_0RD1LE_1RA1LB_1LB1LD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABFEC") 48%N 40%N. Qed.
End TM1271.

Module TM1272.
Definition tm := TM_from_str "1RB1LD_1LC0RB_1RD0LB_1LE0RC_1RA1LF_1LA---".
Definition tm' := TM_from_str "1RB0LF_1LC0RA_1RE1LD_1LE---_1RF1LB_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 48%N 40%N. Qed.
End TM1272.

Module TM1273.
Definition tm := TM_from_str "1RB1RD_1LC0LB_0RE0RA_1LD0LE_0LF1RC_1LB---".
Definition tm' := TM_from_str "1LB0LA_0RC0RE_0LD1RB_1LA---_1RA1RF_1LF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFCD") 36%N 52%N. Qed.
End TM1273.

Module TM1274.
Definition tm := TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_0LB0RD_0RA0LF".
Definition tm' := TM_from_str "1RB0LF_1LC0RC_1RD1LA_0RE0LD_1RA---_0LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCFD") 53%N 36%N. Qed.
End TM1274.

Module TM1275.
Definition tm := TM_from_str "1RB0LF_1RC---_0LD0LE_0LA1LD_1LA0RF_0RD1LC".
Definition tm' := TM_from_str "1RB---_0LC0LE_0LD1LC_1RA0LF_1LD0RF_0RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 31%N 59%N. Qed.
End TM1275.

Module TM1276.
Definition tm := TM_from_str "1RB0RC_1LC1RF_1RD0LB_1RF1RE_0RA---_0LF1LA".
Definition tm' := TM_from_str "1LB1RF_1RC0LA_1RF1RD_0RE---_1RA0RB_0LF1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 38%N 54%N. Qed.
End TM1276.

Module TM1277.
Definition tm := TM_from_str "1RB0LE_1LC0RA_0LD1LB_1RE0LE_0RB0LF_---0RA".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD0RE_0LA1LC_1RC0LB_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDABF") 46%N 47%N. Qed.
End TM1277.

Module TM1278.
Definition tm := TM_from_str "1RB0LE_1RC0RF_1LD0RB_0RA0LC_0LD1LA_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC0RA_0RD0LB_1RA0LE_0LC1LD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 45%N 49%N. Qed.
End TM1278.

Module TM1279.
Definition tm := TM_from_str "1RB0LE_0RC---_1RD0RA_0RE1RA_1LD1LF_0LA0LF".
Definition tm' := TM_from_str "1LB1LC_0RA1RD_0LD0LC_1RE0LA_0RF---_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEFBAC") 45%N 50%N. Qed.
End TM1279.

Module TM1280.
Definition tm := TM_from_str "1RB0RE_1RC0LB_1LD0RE_---1LB_1RF1RF_1RA0RC".
Definition tm' := TM_from_str "1RB0LA_1LC0RD_---1LA_1RE1RE_1RF0RB_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 66%N 29%N. Qed.
End TM1280.

Module TM1281.
Definition tm := TM_from_str "1RB1LC_1LC0RD_1RE1RB_0RB1RF_0LA1LE_---0RC".
Definition tm' := TM_from_str "1LB0RE_1RC1RA_0LD1LC_1RA1LB_0RA1RF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABECF") 45%N 52%N. Qed.
End TM1281.

Module TM1282.
Definition tm := TM_from_str "1RB1RD_1RC1RA_0LD0RF_0RA1LE_---0LF_1LC1RB".
Definition tm' := TM_from_str "1LB1RE_0LC0RA_0RD1LF_1RE1RC_1RB1RD_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 61%N 36%N. Qed.
End TM1282.

Module TM1283.
Definition tm := TM_from_str "1RB---_1LC0RE_0LF1LD_1RD0LE_1RA0LC_1RF1RE".
Definition tm' := TM_from_str "1LB0RD_0LC1LF_1RC1RD_1RE0LB_1RA---_1RF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABFDC") 32%N 68%N. Qed.
End TM1283.

Module TM1284.
Definition tm := TM_from_str "1RB0RF_1LC1RD_0LD1LA_1RA0RE_1LC1RE_---0LC".
Definition tm' := TM_from_str "1LB1RC_0LC1LD_1RD0RF_1RA0RE_---0LB_1LB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCFE") 63%N 39%N. Qed.
End TM1284.

Module TM1285.
Definition tm := TM_from_str "1RB0RF_1RC1RA_0LD0RD_1LA0RE_1LC---_1RA0LE".
Definition tm' := TM_from_str "1LB0RE_1RC0RF_1RD1RB_0LA0RA_1LD---_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 51%N 52%N. Qed.
End TM1285.

Module TM1286.
Definition tm := TM_from_str "1RB1RB_1LC0RE_1RD1LD_0LE0RA_0RC1LF_0LB---".
Definition tm' := TM_from_str "1RB1LB_0LC0RF_0RA1LD_0LE---_1LA0RC_1RE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEABCD") 49%N 55%N. Qed.
End TM1286.

Module TM1287.
Definition tm := TM_from_str "1RB1LA_0RC1RD_1LD0LA_1LE0LF_0RA1LC_---0RB".
Definition tm' := TM_from_str "1LB0LF_0RC1LE_1RD1LC_0RE1RA_1LA0LC_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 41%N 65%N. Qed.
End TM1287.

Module TM1288.
Definition tm := TM_from_str "1RB0LD_1LC0RD_1RE1RB_0RB1RF_0LA1LE_---0RC".
Definition tm' := TM_from_str "1LB0RE_1RC1RA_0LD1LC_1RA0LE_0RA1RF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABECF") 49%N 58%N. Qed.
End TM1288.

Module TM1289.
Definition tm := TM_from_str "1RB1RC_1RC0RF_0LD1RE_1LB1LD_1RA0RC_---0LD".
Definition tm' := TM_from_str "1RB0RD_1RC1RD_1RD0RF_0LE1RA_1LC1LE_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 94%N 14%N. Qed.
End TM1289.

Module TM1290.
Definition tm := TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_---0RB".
Definition tm' := TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 51%N 58%N. Qed.
End TM1290.

Module TM1291.
Definition tm := TM_from_str "1RB---_1RC0RC_1RD1RB_0LE0RF_0LF1LE_1RA0LF".
Definition tm' := TM_from_str "1RB1RF_0LC0RD_0LD1LC_1RE0LD_1RF---_1RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 56%N 54%N. Qed.
End TM1291.

Module TM1292.
Definition tm := TM_from_str "1RB0LB_1RC1LE_0RD1RD_1LA0RA_---0LF_0LA1RB".
Definition tm' := TM_from_str "1RB1LE_0RC1RC_1LD0RD_1RA0LA_---0LF_0LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 73%N 41%N. Qed.
End TM1292.

Module TM1293.
Definition tm := TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_---0RB".
Definition tm' := TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 53%N 62%N. Qed.
End TM1293.

Module TM1294.
Definition tm := TM_from_str "1RB0RB_1LC0RF_1LD1RC_1RA1LE_0LD0LA_---0RC".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RD0RD_1LA0RF_0LB0LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDABEF") 60%N 56%N. Qed.
End TM1294.

Module TM1295.
Definition tm := TM_from_str "1RB0RF_1LC0RD_0LD1LB_1RE0LE_0RB0RA_---1RB".
Definition tm' := TM_from_str "1RB0LB_0RC0RE_1LD0RA_0LA1LC_1RC0RF_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDABF") 59%N 57%N. Qed.
End TM1295.

Module TM1296.
Definition tm := TM_from_str "1RB1RF_1LC0RD_0LD1LB_1RE0LE_0RB0RA_---0LE".
Definition tm' := TM_from_str "1RB0LB_0RC0RE_1LD0RA_0LA1LC_1RC1RF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECDABF") 59%N 59%N. Qed.
End TM1296.

Module TM1297.
Definition tm := TM_from_str "1RB0RF_1RC0LD_1RD0LE_1LC0RE_1RA0LC_0RA---".
Definition tm' := TM_from_str "1LB0RC_1RA0LC_1RD0LB_1RE0RF_1RB0LA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBACF") 70%N 51%N. Qed.
End TM1297.

Module TM1298.
Definition tm := TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LA0LA_1RF0RA_---0LE".
Definition tm' := TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LC0LC_1RF0RC_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 58%N 64%N. Qed.
End TM1298.

Module TM1299.
Definition tm := TM_from_str "1RB0LF_1LC0RD_---1LA_1RA1RE_1RF0RA_1LA1LB".
Definition tm' := TM_from_str "1RB0RC_1LC1LD_1RD0LB_1LF0RE_1RC1RA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDFEAB") 53%N 73%N. Qed.
End TM1299.

Module TM1300.
Definition tm := TM_from_str "1RB0LB_1RC1LE_0RD1RD_1LA0RA_---0LF_0LA0RF".
Definition tm' := TM_from_str "1RB1LE_0RC1RC_1LD0RD_1RA0LA_---0LF_0LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 80%N 46%N. Qed.
End TM1300.

Module TM1301.
Definition tm := TM_from_str "1RB0RF_1RC0LF_0LD1RE_1RA0LC_1LB---_1RD0LD".
Definition tm' := TM_from_str "1LB---_1RC0LD_0LE1RA_1RE0LE_1RF0LC_1RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FBCEAD") 60%N 67%N. Qed.
End TM1301.

Module TM1302.
Definition tm := TM_from_str "1RB0RD_0RC---_0RD1LE_1LE1RC_1LC0LF_0LA1LA".
Definition tm' := TM_from_str "1LB0LD_0RC1LA_1LA1RB_0LE1LE_1RF0RC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCAD") 73%N 56%N. Qed.
End TM1302.

Module TM1303.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1RB0LD_1LB0RE".
Definition tm' := TM_from_str "1LB0RF_1RC0LF_1RE1RD_1RB---_1LB0LA_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 86%N 49%N. Qed.
End TM1303.

Module TM1304.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1RB0LD_1LB0RA".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 86%N 49%N. Qed.
End TM1304.

Module TM1305.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_1LC0LD_1LB0RA".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_1LC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 86%N 53%N. Qed.
End TM1305.

Module TM1306.
Definition tm := TM_from_str "1RB0RE_1RC1LA_1RD0RC_1LE1RF_1LB0LE_1RA---".
Definition tm' := TM_from_str "1LB0LA_1RC1LE_1RD0RC_1LA1RF_1RB0RA_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDAF") 66%N 78%N. Qed.
End TM1306.

Module TM1307.
Definition tm := TM_from_str "1RB0RD_1RC0RF_1RD0LC_1LE0RF_---1LC_1RA1RA".
Definition tm' := TM_from_str "1RB0LA_1LC0RD_---1LA_1RE1RE_1RF0RB_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 47%N 98%N. Qed.
End TM1307.

Module TM1308.
Definition tm := TM_from_str "1RB0RD_0RC---_0RD1LE_1LB1RC_1LC0LF_0LA1LA".
Definition tm' := TM_from_str "1LB0LE_0RC1LA_1LD1RB_0RB---_0LF1LF_1RD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDBCAE") 85%N 62%N. Qed.
End TM1308.

Module TM1309.
Definition tm := TM_from_str "1RB1LC_1RC0RC_1RD1LE_1LA0LF_1LC0LD_---0RB".
Definition tm' := TM_from_str "1LB0LE_1RC1LD_1RD0RD_1RA1LF_---0RC_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAFE") 59%N 88%N. Qed.
End TM1309.

Module TM1310.
Definition tm := TM_from_str "1RB0LD_1RC0LA_1RD0RF_1LB1LE_0LD0LB_0RA---".
Definition tm' := TM_from_str "1LB1LF_1RC0LE_1RA0RD_0RE---_1RB0LA_0LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCAFD") 74%N 76%N. Qed.
End TM1310.

Module TM1311.
Definition tm := TM_from_str "1RB1LA_1RC1LD_0LA1RE_1LF1LB_1LF0RC_---0LA".
Definition tm' := TM_from_str "1RB1LD_0LC1RE_1RA1LC_1LF1LA_1LF0RB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 79%N 71%N. Qed.
End TM1311.

Module TM1312.
Definition tm := TM_from_str "1RB1RD_1RC---_1RD0RA_1LE0RC_0LF1LE_1LC0LD".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_0LD1LC_1LA0LB_1RF1RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 75%N 79%N. Qed.
End TM1312.

Module TM1313.
Definition tm := TM_from_str "1RB0LB_1LA1LC_1LB1RD_0RC0RE_1RC1RF_---0RA".
Definition tm' := TM_from_str "1LB1LC_1RA0LA_1LA1RD_0RC0RE_1RC1RF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BACDEF") 82%N 73%N. Qed.
End TM1313.

Module TM1314.
Definition tm := TM_from_str "1RB1RC_1LC1RE_---0LD_1LA1LE_1LA1RF_1RE0RA".
Definition tm' := TM_from_str "1RB0RC_1LC1RA_1RF1RD_---0LE_1LC1LB_1LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFDEBA") 89%N 69%N. Qed.
End TM1314.

Module TM1315.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LB0RB_0LE---_1LC0LF_1LE0LA".
Definition tm' := TM_from_str "1RB0RC_1LA0RA_1RA1LD_0LE---_1LB0LF_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 72%N 86%N. Qed.
End TM1315.

Module TM1316.
Definition tm := TM_from_str "1RB0RA_1RC---_1LD0RF_1LE0LE_0LA1LF_1LC1RC".
Definition tm' := TM_from_str "1LB0LB_0LC1LF_1RD0RC_1RE---_1LA0RF_1LE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 100%N 61%N. Qed.
End TM1316.

Module TM1317.
Definition tm := TM_from_str "1RB0LC_1LC1LA_1RD1LB_1RE1RA_0LB0RF_---1RC".
Definition tm' := TM_from_str "1LB1LD_1RC1LA_1RE1RD_1RA0LB_0LA0RF_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 72%N 90%N. Qed.
End TM1317.

Module TM1318.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1LD0LB_0LE1RE_0RA1RB_1LB---".
Definition tm' := TM_from_str "1LB0LE_0LC1RC_0RD1RE_1RE0RF_1LA0RB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEABCF") 95%N 67%N. Qed.
End TM1318.

Module TM1319.
Definition tm := TM_from_str "1RB0RC_1RC0RC_1RD1LE_1LA0LF_1LC0LD_---0RB".
Definition tm' := TM_from_str "1LB0LF_1RC0RD_1RD0RD_1RA1LE_1LD0LA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 65%N 100%N. Qed.
End TM1319.

Module TM1320.
Definition tm := TM_from_str "1RB0LD_1RC0LA_1RD0RF_1LB1LE_1LF0LB_0RA---".
Definition tm' := TM_from_str "1LB1LF_1RC0LE_1RA0RD_0RE---_1RB0LA_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCAFD") 82%N 84%N. Qed.
End TM1320.

Module TM1321.
Definition tm := TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA1LD_1RA0LA_0RE---".
Definition tm' := TM_from_str "1RB0RF_1LC1LB_1RE0LD_1RC0LC_1RA1RE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 83%N 85%N. Qed.
End TM1321.

Module TM1322.
Definition tm := TM_from_str "1RB1LE_1RC1LE_1LD0LD_1RF0RA_1LB0LC_---0RB".
Definition tm' := TM_from_str "1LB0LB_1RC0RE_---0RD_1RA1LF_1RD1LF_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDABFC") 70%N 100%N. Qed.
End TM1322.

Module TM1323.
Definition tm := TM_from_str "1RB---_1RC1LE_1LD0LF_1RD0RB_1LB0LC_---0RA".
Definition tm' := TM_from_str "1LB0LE_1RB0RC_1RA1LD_1LC0LA_---0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 70%N 100%N. Qed.
End TM1323.

Module TM1324.
Definition tm := TM_from_str "1RB0RC_1LC1RA_1RF1RD_---0LE_---1LB_1LF0LB".
Definition tm' := TM_from_str "1RB1RE_1LB0LC_1LA1RD_1RC0RA_---0LF_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCAEFB") 74%N 100%N. Qed.
End TM1324.

Module TM1325.
Definition tm := TM_from_str "1RB1RA_1LC0RE_1RD1LB_1LF0RA_1LD0LB_---1LD".
Definition tm' := TM_from_str "1LB0RE_1RC1LA_1LF0RD_1RA1RD_1LC0LA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 94%N 80%N. Qed.
End TM1325.

Module TM1326.
Definition tm := TM_from_str "1RB1RC_1LC0LE_---0LD_1LA1LE_1LA1RF_1RE0RA".
Definition tm' := TM_from_str "1RB0RC_1LC1RA_1RF1RD_---0LE_1LC1LB_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFDEBA") 101%N 75%N. Qed.
End TM1326.

Module TM1327.
Definition tm := TM_from_str "1RB0LB_1LC---_1RE1LD_0LC0LE_1RF0RC_0RA1RE".
Definition tm' := TM_from_str "1RB0RE_0RC1RA_1RD0LD_1LE---_1RA1LF_0LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 105%N 75%N. Qed.
End TM1327.

Module TM1328.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RA1LD_1LE1LA_0LC0LF_0LD---".
Definition tm' := TM_from_str "1LB1LD_0LC0LF_0RD1LA_1RE1LB_1LC0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 77%N 105%N. Qed.
End TM1328.

Module TM1329.
Definition tm := TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA1LD_0RD0LA_0RE---".
Definition tm' := TM_from_str "1RB0RF_1LC1LB_1RE0LD_0RB0LC_1RA1RE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 91%N 93%N. Qed.
End TM1329.

Module TM1330.
Definition tm := TM_from_str "1RB0LE_1RC0RA_1LD0RB_0LB1LE_1LB0LF_0LD---".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_0LA1LD_1LA0LF_1RA0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 88%N 96%N. Qed.
End TM1330.

Module TM1331.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA0RF_0RB---_0RD0LB".
Definition tm' := TM_from_str "1LB0LA_1RC0RF_1RE1RD_0RE---_1LA1RF_0RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 106%N 81%N. Qed.
End TM1331.

Module TM1332.
Definition tm := TM_from_str "1RB0RC_1LC1RA_0RD1RD_1LF0LE_1RF1LB_0LB---".
Definition tm' := TM_from_str "1LB0LE_0LC---_1LD1RF_0RA1RA_1RB1LC_1RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDAEB") 80%N 111%N. Qed.
End TM1332.

Module TM1333.
Definition tm := TM_from_str "1RB---_1RC0LF_1RD1LF_1LE0RD_0LC0LB_1RA1LD".
Definition tm' := TM_from_str "1RB1LE_1LC0RB_0LA0LD_1RA0LE_1RF1LB_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDABCE") 96%N 99%N. Qed.
End TM1333.

Module TM1334.
Definition tm := TM_from_str "1RB0LC_1RC1RF_1RD0LE_1RE0RB_1LC1LA_0RA---".
Definition tm' := TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RC1RF_1RD0LC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EDCABF") 82%N 133%N. Qed.
End TM1334.

Module TM1335.
Definition tm := TM_from_str "1RB---_0RC1RD_0LD0RF_1LE1RA_1RF0LE_1RC1RC".
Definition tm' := TM_from_str "1RB1RB_0LC0RA_1LF1RD_1RE---_0RB1RC_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 122%N 96%N. Qed.
End TM1335.

Module TM1336.
Definition tm := TM_from_str "1RB0RE_1RC0RD_1LD0RA_---1LE_1RA0LF_0LE0LA".
Definition tm' := TM_from_str "1RB0LF_1RC0RA_1RD0RE_1LE0RB_---1LA_0LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEAF") 95%N 141%N. Qed.
End TM1336.

Module TM1337.
Definition tm := TM_from_str "1RB0LD_1RC1RF_0RD0RA_1LE1RC_0LA0LD_1RC---".
Definition tm' := TM_from_str "1RB---_0RC0RE_1LD1RB_0LE0LC_1RF0LC_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFBCDA") 160%N 77%N. Qed.
End TM1337.

Module TM1338.
Definition tm := TM_from_str "1RB0LA_1RC1LE_0RD0RB_1LA0RF_0LA0LB_1RE---".
Definition tm' := TM_from_str "1RB1LE_0RC0RA_1LD0RF_1RA0LD_0LD0LA_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 102%N 143%N. Qed.
End TM1338.

Module TM1339.
Definition tm := TM_from_str "1RB0LD_1RC0RF_0RD0RA_1LE1RC_0LA0LD_0LA---".
Definition tm' := TM_from_str "1RB0RF_0RC0RE_1LD1RB_0LE0LC_1RA0LC_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 166%N 79%N. Qed.
End TM1339.

Module TM1340.
Definition tm := TM_from_str "1RB0LA_1RC1RE_0RD0RD_1LD1LA_---0RF_0RC0RA".
Definition tm' := TM_from_str "1RB1RE_0RC0RC_1LC1LD_1RA0LD_---0RF_0RB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 104%N 142%N. Qed.
End TM1340.

Module TM1341.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1LE1RD_---0RB_0LA0LF_1LC0LD".
Definition tm' := TM_from_str "1LB1RE_0LC0LF_1RD1LB_1LA0RC_---0RD_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDAEBF") 158%N 90%N. Qed.
End TM1341.

Module TM1342.
Definition tm := TM_from_str "1RB0LC_1RC0RB_1LD0RB_1LE0LD_1LA0LF_0LA---".
Definition tm' := TM_from_str "1LB0LA_1LC0LF_1RD0LE_1RE0RD_1LA0RD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 124%N 130%N. Qed.
End TM1342.

Module TM1343.
Definition tm := TM_from_str "1RB---_0RC0RE_1LD1RB_0LE0LC_1RF0LC_0LF1RA".
Definition tm' := TM_from_str "1RB0LE_0LB1RC_1RD---_0RE0RA_1LF1RD_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 89%N 172%N. Qed.
End TM1343.

Module TM1344.
Definition tm := TM_from_str "1RB---_1RC0RD_1LD0RE_1LB0LC_1LD1RF_1RB1RA".
Definition tm' := TM_from_str "1RB0RC_1LC0RD_1LA0LB_1LC1RE_1RA1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 141%N 126%N. Qed.
End TM1344.

Module TM1345.
Definition tm := TM_from_str "1RB---_1RC0RF_0RD0LE_1LE1RA_0LF0RB_1LB0LC".
Definition tm' := TM_from_str "1LB1RF_0LC0RD_1LD0LE_1RE0RC_0RA0LB_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDEABC") 111%N 161%N. Qed.
End TM1345.

Module TM1346.
Definition tm := TM_from_str "1RB0RA_0RC1RF_1LD0LF_0LE---_1LF0LC_1LA1RB".
Definition tm' := TM_from_str "1LB0LD_0LC---_1LD0LA_1LE1RF_1RF0RE_0RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 137%N 138%N. Qed.
End TM1346.

Module TM1347.
Definition tm := TM_from_str "1RB1RE_1RC0RB_1RD0RF_1LA0LD_1LB1LD_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC0LB_1RE1RD_1LE1LB_1RA0RE_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABDF") 112%N 168%N. Qed.
End TM1347.

Module TM1348.
Definition tm := TM_from_str "1RB---_1RC0RD_1LD0RE_1LB0LC_1LD1RF_0LF1RA".
Definition tm' := TM_from_str "1RB0RC_1LC0RD_1LA0LB_1LC1RE_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 151%N 134%N. Qed.
End TM1348.

Module TM1349.
Definition tm := TM_from_str "1RB1RF_1RC0RD_1LD0RE_1LB0LC_1LD1RA_0LE---".
Definition tm' := TM_from_str "1RB0RC_1LC0RD_1LA0LB_1LC1RE_1RA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 151%N 134%N. Qed.
End TM1349.

Module TM1350.
Definition tm := TM_from_str "1RB0LD_0RC0RA_1LC1RD_1LA1LE_0RE0LF_1LB---".
Definition tm' := TM_from_str "1LB---_0RC0RE_1LC1RD_1LE1LF_1RB0LD_0RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EBCDFA") 163%N 124%N. Qed.
End TM1350.

Module TM1351.
Definition tm := TM_from_str "1RB0LD_1RC0RE_0RD0RA_1LE1RC_0LA1RF_---1LA".
Definition tm' := TM_from_str "1RB0RD_0RC0RE_1LD1RB_0LE1RF_1RA0LC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 208%N 91%N. Qed.
End TM1351.

Module TM1352.
Definition tm := TM_from_str "1RB0LC_1LC1RD_0RA1LB_0RE0LA_0RF---_1RC0RA".
Definition tm' := TM_from_str "1RB0RC_0RC1LD_1RD0LB_1LB1RE_0RF0LC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDBEFA") 176%N 138%N. Qed.
End TM1352.

Module TM1353.
Definition tm := TM_from_str "1RB1RA_1RC0RF_0RD0RE_0LE---_1LF1RA_1LB0LC".
Definition tm' := TM_from_str "1RB0RE_0RC0RD_0LD---_1LE1RF_1LA0LB_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 177%N 152%N. Qed.
End TM1353.

Module TM1354.
Definition tm := TM_from_str "1RB1RD_1RC0RF_0RD0RE_0LE---_1LF1RA_1LB0LC".
Definition tm' := TM_from_str "1RB0RE_0RC0RD_0LD---_1LE1RF_1LA0LB_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 187%N 160%N. Qed.
End TM1354.

Module TM1355.
Definition tm := TM_from_str "1RB1RF_1LC1RF_---1LD_1LE0LF_0RA1RC_1RE0LD".
Definition tm' := TM_from_str "1RB0LF_0RC1RE_1RD1RA_1LE1RA_---1LF_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 212%N 147%N. Qed.
End TM1355.

Module TM1356.
Definition tm := TM_from_str "1RB1LB_1LC1LE_1RA0LD_1LE1LF_0LC0RE_0LA---".
Definition tm' := TM_from_str "1LB1LF_0LC0RB_1RD0LA_1RE1LE_1LC1LB_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DECABF") 183%N 184%N. Qed.
End TM1356.

Module TM1357.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1LD0LB_0RD1RE_1RF0LE_1RA---".
Definition tm' := TM_from_str "1LB0LF_0RB1RC_1RD0LC_1RE---_1RF0RD_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFABCD") 197%N 181%N. Qed.
End TM1357.

Module TM1358.
Definition tm := TM_from_str "1RB0LF_0RC1RD_1LD1RA_0RE1LF_---1RC_1LB0LA".
Definition tm' := TM_from_str "1LB1RF_0RC1LD_---1RA_1LE0LF_0RA1RB_1RE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEABCD") 167%N 242%N. Qed.
End TM1358.

Module TM1359.
Definition tm := TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LE0LA_0RF1RA_---1RB".
Definition tm' := TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LE0LC_0RF1RC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 236%N 194%N. Qed.
End TM1359.

Module TM1360.
Definition tm := TM_from_str "1RB1RC_1LC0RE_1LD1LB_0LE0LC_1LF1RA_0RE---".
Definition tm' := TM_from_str "1LB1RC_0RA---_1RD1RE_1LE0RA_1LF1LD_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 189%N 245%N. Qed.
End TM1360.

Module TM1361.
Definition tm := TM_from_str "1RB1LC_1LC0LE_1RD1LB_0RB0RA_0LF0RD_0LB---".
Definition tm' := TM_from_str "1RB1LC_0RC0RD_1LA0LE_1RC1LA_0LF0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCABEF") 157%N 286%N. Qed.
End TM1361.

Module TM1362.
Definition tm := TM_from_str "1RB---_1RC1LD_0RD1LA_1LE0RF_0LB0LF_0LB0LC".
Definition tm' := TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LE_0LA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 286%N 159%N. Qed.
End TM1362.

Module TM1363.
Definition tm := TM_from_str "1RB---_1LC1LE_0LD0LB_1LA1RF_1LB0RD_1RE1RB".
Definition tm' := TM_from_str "1RB1RC_1LC0RE_1LD1LB_0LE0LC_1LF1RA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEBA") 254%N 196%N. Qed.
End TM1363.

Module TM1364.
Definition tm := TM_from_str "1RB0RC_1RC---_0RD1RA_1LD0LE_0LF0LA_1RA0LC".
Definition tm' := TM_from_str "1RB---_0RC1RF_1LC0LD_0LE0LF_1RF0LB_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 347%N 129%N. Qed.
End TM1364.

Module TM1365.
Definition tm := TM_from_str "1RB1LD_1LC0RD_1LA0LB_0LF0RE_0RC1RA_0LA---".
Definition tm' := TM_from_str "1LB0LC_1RC1LD_1LA0RD_0LE0RF_0LB---_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADFE") 261%N 225%N. Qed.
End TM1365.

Module TM1366.
Definition tm := TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LF1LC_1RD0RC_---1LA".
Definition tm' := TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RE0RA_0LF1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCAEDF") 219%N 272%N. Qed.
End TM1366.

Module TM1367.
Definition tm := TM_from_str "1RB1RD_1LC1LD_1RF1RA_1LE0RA_0LA0LB_---1RC".
Definition tm' := TM_from_str "1LB0RC_0LC0LD_1RD1RA_1LE1LA_1RF1RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 229%N 264%N. Qed.
End TM1367.

Module TM1368.
Definition tm := TM_from_str "1RB1LC_1RC1RD_0LA1RB_1LD0RE_---1RF_1LF0LC".
Definition tm' := TM_from_str "1RB1RD_0LC1RA_1RA1LB_1LD0RE_---1RF_1LF0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 241%N 285%N. Qed.
End TM1368.

Module TM1369.
Definition tm := TM_from_str "1RB1LA_1RC0LF_1RD---_1RE0LA_0LD0RB_0RD0LD".
Definition tm' := TM_from_str "1RB0LF_1RC---_1RD0LE_0LC0RA_1RA1LE_0RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 240%N 291%N. Qed.
End TM1369.

Module TM1370.
Definition tm := TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LF0LA_---1RB_0RE1RA".
Definition tm' := TM_from_str "1RB0RE_1LC0LF_1RA1LD_1LE0LC_0RF1RC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDFE") 303%N 241%N. Qed.
End TM1370.

Module TM1371.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD1RA_1LB0LF_0LA0LD_1LB0RA".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_0LD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DBCEFA") 327%N 227%N. Qed.
End TM1371.

Module TM1372.
Definition tm := TM_from_str "1RB0LD_1LC0LE_1RD1LB_0RB0RA_0LF0RD_0LB---".
Definition tm' := TM_from_str "1RB1LC_0RC0RD_1LA0LE_1RC0LB_0LF0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCABEF") 196%N 361%N. Qed.
End TM1372.

Module TM1373.
Definition tm := TM_from_str "1RB1LC_1RC0RD_0LA1RB_0RE1RE_1LF0LA_0LC---".
Definition tm' := TM_from_str "1RB0RD_0LC1RA_1RA1LB_0RE1RE_1LF0LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDEF") 238%N 390%N. Qed.
End TM1373.

Module TM1374.
Definition tm := TM_from_str "1RB1LF_1LC1LD_1RD1LA_---0RE_0RE1RA_1LA0LB".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_0RE1RB_1RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCFDEA") 263%N 440%N. Qed.
End TM1374.

Module TM1375.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1LD0LB_1RE1RC_---1RF_1RC1RD".
Definition tm' := TM_from_str "1LB0LE_1RC1RA_---1RD_1RA1RB_1LA0RF_1RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FEABCD") 347%N 361%N. Qed.
End TM1375.

Module TM1376.
Definition tm := TM_from_str "1RB0RE_0LC1RA_1RD1LB_0LB---_0RF1RF_1LD0LC".
Definition tm' := TM_from_str "1RB1LC_0LC---_0LA1RD_1RC0RE_0RF1RF_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCABEF") 444%N 268%N. Qed.
End TM1376.

Module TM1377.
Definition tm := TM_from_str "1RB0RF_1RC1RE_1LD1RF_1LA0LD_0RC---_0RA0LC".
Definition tm' := TM_from_str "1LB0LA_1RC0RF_1RE1RD_0RE---_1LA1RF_0RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEADF") 342%N 405%N. Qed.
End TM1377.

Module TM1378.
Definition tm := TM_from_str "1RB1LC_1RC0RC_1RD1LE_1LA0LF_1LC0LD_---0RB".
Definition tm' := TM_from_str "1RB1LF_1LC0LD_1RE1LA_---0RE_1RA0RA_1LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CEABFD") 465%N 291%N. Qed.
End TM1378.

Module TM1379.
Definition tm := TM_from_str "1RB1RD_1LC1LE_1RE1LD_1RB1LF_---0RA_1LD0LB".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_1RC1RB_1RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECFBDA") 291%N 474%N. Qed.
End TM1379.

Module TM1380.
Definition tm := TM_from_str "1RB0LD_1RC0RA_1LA1RD_0RF0LE_0LB1LC_0RC---".
Definition tm' := TM_from_str "1RB0RC_1LC1RD_1RA0LD_0RE0LF_0RB---_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CABDFE") 367%N 402%N. Qed.
End TM1380.

Module TM1381.
Definition tm := TM_from_str "1RB1LD_1LC1LE_1RE0RA_1LA0LB_---0RF_0RF1RA".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_0RE1RB_1RD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCFADE") 293%N 494%N. Qed.
End TM1381.

Module TM1382.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA0LF_1RA0LC_1RA---_1LA0RE".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEFDA") 323%N 464%N. Qed.
End TM1382.

Module TM1383.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA0LF_1RA0LC_1RA---_1LA0RD".
Definition tm' := TM_from_str "1LB0RF_1RC0LF_1RE1RD_1RB---_1LB0LA_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEFDA") 323%N 464%N. Qed.
End TM1383.

Module TM1384.
Definition tm := TM_from_str "1RB---_1RC1RF_0RD1RD_1LE1RE_0LF0RE_0RA0LD".
Definition tm' := TM_from_str "1RB1RE_0RC1RC_1LD1RD_0LE0RD_0RF0LC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 389%N 399%N. Qed.
End TM1384.

Module TM1385.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA0LF_1LB0LC_1RA---_1LA0RE".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_1LC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCEFDA") 327%N 468%N. Qed.
End TM1385.

Module TM1386.
Definition tm := TM_from_str "1RB1LF_1LC1LD_1RD1LA_---0RE_0RC1RA_1LA0LB".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_0RF1RB_1RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCFDEA") 319%N 508%N. Qed.
End TM1386.

Module TM1387.
Definition tm := TM_from_str "1RB0RC_1RC0RC_1RD1LE_1LA0LF_1LC0LD_---0RB".
Definition tm' := TM_from_str "1RB1LD_1LC0LE_1RF0RA_1LA0LB_---0RF_1RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CFABDE") 519%N 321%N. Qed.
End TM1387.

Module TM1388.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1LE1RD_---0RB_0LA0LF_0RB0LD".
Definition tm' := TM_from_str "1LB1RE_0LC0LF_1RD1LB_1LA0RC_---0RD_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDAEBF") 362%N 479%N. Qed.
End TM1388.

Module TM1389.
Definition tm := TM_from_str "1RB1LE_1RC1LE_1LD0LD_1RF0RA_1LB0LC_---0RB".
Definition tm' := TM_from_str "1RB1LE_1LC0LC_1RF0RD_1RA1LE_1LA0LB_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 524%N 321%N. Qed.
End TM1389.

Module TM1390.
Definition tm := TM_from_str "1RB---_1RC1LE_1LD0LF_1RD0RB_1LB0LC_---0RA".
Definition tm' := TM_from_str "1RB1LD_1LC0LE_1RC0RA_1LA0LB_---0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 524%N 321%N. Qed.
End TM1390.

Module TM1391.
Definition tm := TM_from_str "1RB1RD_1LC1LF_1RF0RD_1RB1LE_1LD0LB_---0RA".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_1RC1RB_1RD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECFBAD") 321%N 528%N. Qed.
End TM1391.

Module TM1392.
Definition tm := TM_from_str "1RB1LD_1LC1LE_1RC0RA_1LA0LB_---0RF_---1RA".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF1LD_---0RE_---1RB_1RF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCFADE") 321%N 528%N. Qed.
End TM1392.

Module TM1393.
Definition tm := TM_from_str "1RB1LC_0RC0LD_0RD0RB_1LE1RA_0LF1LC_1LC---".
Definition tm' := TM_from_str "1LB1RE_0LC1LD_1LD---_0RA0RF_1RF1LD_0RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFDABC") 336%N 518%N. Qed.
End TM1393.

Module TM1394.
Definition tm := TM_from_str "1RB0RC_1LC1RA_0RD1RD_1LF0LE_1RF1LB_0LB---".
Definition tm' := TM_from_str "1RB1LC_0LC---_1LE1RD_1RC0RE_0RF1RF_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DCEFAB") 582%N 348%N. Qed.
End TM1394.

Module TM1395.
Definition tm := TM_from_str "1RB0LF_0RC0RF_0LD1RF_1LE1LA_1RE0LC_0RA---".
Definition tm' := TM_from_str "1LB1LE_1RB0LC_0LA1RD_0RE---_1RF0LD_0RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EFCABD") 446%N 522%N. Qed.
End TM1395.

Module TM1396.
Definition tm := TM_from_str "1RB1RC_1RC0LD_1LD0RF_0LA0LE_1RF1LB_0RD---".
Definition tm' := TM_from_str "1RB0LC_1LC0RE_0LF0LD_1RE1LA_0RC---_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 500%N 527%N. Qed.
End TM1396.

Module TM1397.
Definition tm := TM_from_str "1RB---_1RC1RF_1RD0RC_1RE0RA_1LB0LE_1LC1LE".
Definition tm' := TM_from_str "1RB1RE_1RC0RB_1RD0RF_1LA0LD_1LB1LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 440%N 650%N. Qed.
End TM1397.

Module TM1398.
Definition tm := TM_from_str "1RB---_1LC0RF_1RC0LD_0LC1LE_0RB1RF_1RE0RA".
Definition tm' := TM_from_str "1RB0RF_0RC1RA_1LD0RA_1RD0LE_0LD1LB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCDEBA") 632%N 531%N. Qed.
End TM1398.

Module TM1399.
Definition tm := TM_from_str "1RB0LD_1RC1RC_1LA1RF_0LA0RE_1LD---_0RA0RD".
Definition tm' := TM_from_str "1LB---_0LC0RA_1RD0LB_1RE1RE_1LC1RF_0RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBAF") 594%N 658%N. Qed.
End TM1399.

Module TM1400.
Definition tm := TM_from_str "1RB0LD_1RC0LF_1LA1RF_0LA0RE_1LD---_0RA0RD".
Definition tm' := TM_from_str "1LB---_0LC0RA_1RD0LB_1RE0LF_1LC1RF_0RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEBAF") 596%N 664%N. Qed.
End TM1400.
