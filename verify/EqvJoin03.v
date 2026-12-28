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

Module TM2801.
Definition tm := TM_from_str "1LB1RF_1RC0LE_---0RD_0LD1RA_1RB1LA_0RA0RE".
Definition tm' := TM_from_str "1LB1RF_1RC0LE_---0RD_0LA1RA_1RB1LA_0RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2801.

Module TM2802.
Definition tm := TM_from_str "1LB1RC_1RC0LA_0RC0RD_1LD1LE_0LF1LB_0LB---".
Definition tm' := TM_from_str "1LB0RF_1RC0LA_0RC0RD_1LD1LE_0LF1LB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2802.

Module TM2803.
Definition tm := TM_from_str "1LB0LF_1RC0LA_0LB0RD_0RE---_1RF1RC_1RA0RB".
Definition tm' := TM_from_str "1LB0LF_1RC0LA_0LB0RD_0RE---_1RF1LF_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2803.

Module TM2804.
Definition tm := TM_from_str "1LB1RC_1RC0LE_1LE0RD_0RE0RC_0LF0LA_1RB---".
Definition tm' := TM_from_str "1LB1RC_1RC0LE_1LE0RD_0RE0RC_1LF0LA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2804.

Module TM2805.
Definition tm := TM_from_str "1RB1RA_1LC0RB_1LF0LD_0LE0LA_1RE0RA_0RD---".
Definition tm' := TM_from_str "1RB---_1LC0RB_0LA0LD_0LE0LF_1RE0RF_1RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2805.

Module TM2806.
Definition tm := TM_from_str "1RB1RA_1LC0RB_1LF0LD_0LE0LA_1RE0RA_0LD---".
Definition tm' := TM_from_str "1RB---_1LC0RB_0LA0LD_0LE0LF_1RE0RF_1RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2806.

Module TM2807.
Definition tm := TM_from_str "1RB0LE_1LC0RF_1RE0LD_0LE1LD_1RC0RA_---1RB".
Definition tm' := TM_from_str "1RB0LE_1LC1RF_1RE0LD_0LE1LD_1RC0RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2807.

Module TM2808.
Definition tm := TM_from_str "1LB1LE_1RC0LF_1LA0RD_0RE1RA_0LC1RC_1LC---".
Definition tm' := TM_from_str "1LB1LC_1RA0LF_0LD1RD_1LA0RE_0RC1RA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2808.

Module TM2809.
Definition tm := TM_from_str "1LB0LE_1RC1LD_1LA0RD_0RE1RC_0RC0LF_0LA---".
Definition tm' := TM_from_str "1LB0LE_1RB1LC_0RE1RD_1LA0RC_0RD0LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2809.

Module TM2810.
Definition tm := TM_from_str "1LB0RC_1RC0LF_1RA0RD_0RE1RB_1RB---_0LB0LA".
Definition tm' := TM_from_str "1LB0RC_1RC0LF_1RA0RD_0RE0LD_1RB---_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2810.

Module TM2811.
Definition tm := TM_from_str "1LB1LE_1RC1LD_0RF0RD_0RE1RC_1LA0LA_1RE---".
Definition tm' := TM_from_str "1LB1LE_1RB1LC_0RE1RD_0RF0RC_1LA0LA_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2811.

Module TM2812.
Definition tm := TM_from_str "1LB0RC_1RC0LB_0RF0RD_0RE---_1RA1RE_0LA1LD".
Definition tm' := TM_from_str "1LB0RC_1RC0LB_0RF0RD_0RE---_1RA1RE_0LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2812.

Module TM2813.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA0LD_0RE1LD_0LC1LB_---0RB".
Definition tm' := TM_from_str "1RB0RF_1LC1RB_1RA0LD_1RA1LE_1LC1LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2813.

Module TM2814.
Definition tm := TM_from_str "1LB1LE_1RC0RE_1RF0RD_0LE---_1RB0LA_1LE0RC".
Definition tm' := TM_from_str "1LB1LF_1RC0RF_1RE1RD_1RC---_1LF0RC_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2814.

Module TM2815.
Definition tm := TM_from_str "1LB0LF_1RC1RF_1RA0RD_0LE---_0RB1RE_1RE1LA".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1RC---_1RF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2815.

Module TM2816.
Definition tm := TM_from_str "1LB0LF_1RC1RF_1RA0RD_0LE---_0RB0LB_1RE1LA".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1RC---_1RF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2816.

Module TM2817.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA0LD_0RE1LD_1LA1LB_---0RB".
Definition tm' := TM_from_str "1RB0RF_1LC1RB_1RA0LD_1RA1LE_1LC1LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2817.

Module TM2818.
Definition tm := TM_from_str "1LB1LA_1RC1RF_---0RD_1RE1LB_1LF0LC_1RA0LE".
Definition tm' := TM_from_str "1LB1LA_1RC1RF_---0RD_1RE1LB_1LF0LC_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2818.

Module TM2819.
Definition tm := TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RA_1RF1LF_1RA1RC".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1LD_1RE0RA_1RF0RD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2819.

Module TM2820.
Definition tm := TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RA_1RF0LD_1RA1RC".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1LD_1RE0RA_1RF0RD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2820.

Module TM2821.
Definition tm := TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RA_0RF0LD_1RA0RB".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1LD_1RE0RA_0RF0RD_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2821.

Module TM2822.
Definition tm := TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RA_0RF0RD_1RA0RB".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_---1LD_1RE0RA_0RF0RD_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2822.

Module TM2823.
Definition tm := TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LE0LF_1RE0LB_1LC---".
Definition tm' := TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LE1LF_1RE0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2823.

Module TM2824.
Definition tm := TM_from_str "1LB0RC_1RC0LF_1RA0RD_1RE1RB_1LC---_0LB0LA".
Definition tm' := TM_from_str "1LB0RC_1RC0LF_1RA0RD_0RE0LD_1RB---_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2824.

Module TM2825.
Definition tm := TM_from_str "1LB0LC_1RC1LA_1LF0RD_1RE1RD_1RB0RA_---0RB".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LF0RD_1RE1RD_1RB0RA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2825.

Module TM2826.
Definition tm := TM_from_str "1LB---_1RC0LF_1RF0RD_1RE0RA_0RB0RE_1LB0LF".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1RA0LD_1RF1RE_0RD---_0RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2826.

Module TM2827.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RE_0RB0RF_0RB---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RE_0RB1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2827.

Module TM2828.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1RF_0RB0RE_0RD---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1RA0LD_1RF1RE_0RD---_0RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2828.

Module TM2829.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RF_0RB0RE_0RE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1RF_0RB0RE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2829.

Module TM2830.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_0RA---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2830.

Module TM2831.
Definition tm := TM_from_str "1RB1RF_1LC0RA_---0LD_1LE0LB_1RA0RF_1RA0LA".
Definition tm' := TM_from_str "1RB1RF_0LC0RA_---1RD_1LE0LB_1RA0LD_1RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2831.

Module TM2832.
Definition tm := TM_from_str "1RB1RF_1LC0RA_---0LD_1LE0LB_1RA0LD_1RA0LA".
Definition tm' := TM_from_str "1RB1RF_0LC0RA_---1RD_1LE0LB_1RA0LD_1RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2832.

Module TM2833.
Definition tm := TM_from_str "1LB0LB_1RC1LF_0RF0RD_1RE0RC_1LA---_1LE0LB".
Definition tm' := TM_from_str "1LB1RB_1RC1LF_0RF0RD_1RE0RC_1LA---_1LE0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2833.

Module TM2834.
Definition tm := TM_from_str "1LB0LA_1RC0RB_1LE0RD_1RE0RF_1RA0LC_1RC---".
Definition tm' := TM_from_str "1LB0LA_1RC0RB_1LE0RD_1RE1RF_1RA0LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2834.

Module TM2835.
Definition tm := TM_from_str "1LB1LF_1RC0LA_---0RD_1RE0RB_1RA0LF_1LA0RA".
Definition tm' := TM_from_str "1LB1LF_0RC0LA_---1LD_1RE0RB_1RA0RD_1LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2835.

Module TM2836.
Definition tm := TM_from_str "1RB0LF_1LC0RA_---0LD_1LE1LB_0RA1LD_1RF1LA".
Definition tm' := TM_from_str "1RB0LF_1LC0RA_---0LD_1LE1LB_1RD1LD_1RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2836.

Module TM2837.
Definition tm := TM_from_str "1RB1LB_1LC---_1RA0LD_1RE0LC_0RE1RF_1LA1LC".
Definition tm' := TM_from_str "1RB---_1LC0LD_1RA0LD_1RE0LC_0RE1RF_1LF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2837.

Module TM2838.
Definition tm := TM_from_str "1RB1LB_1LC---_1RA0LD_1RE0LC_0RE1RF_1LA1LC".
Definition tm' := TM_from_str "1RB---_1LC1LB_1RA0LD_1RE0LC_0RE1RF_1LB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2838.

Module TM2839.
Definition tm := TM_from_str "1RB---_1LC1LB_1RA0LD_1RE0LC_0RE0RF_1LA0LA".
Definition tm' := TM_from_str "1RB---_1LC0LD_1RA0LD_1RE0LC_0RE1RF_1LF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2839.

Module TM2840.
Definition tm := TM_from_str "1RB0RF_1LC1RB_---0LD_1RE1LD_0RE1RA_1RC1RB".
Definition tm' := TM_from_str "1RB0RF_1LC0LE_---0LD_1RE1LD_0RE1RA_1RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2840.

Module TM2841.
Definition tm := TM_from_str "1LB0RF_1RC0LA_---0RD_1LE1RD_0LD1LB_1RA1RB".
Definition tm' := TM_from_str "1LB0RF_1RC0LA_---0RD_1LE1RD_1LE1LB_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2841.

Module TM2842.
Definition tm := TM_from_str "1RB0LF_1LC1RB_1LA0LD_1RE1LD_0RD0RB_---1LC".
Definition tm' := TM_from_str "1RB0LF_1LC1RB_1LA0LD_1RE1LD_1RE0RB_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2842.

Module TM2843.
Definition tm := TM_from_str "1RB1LC_1LC1RF_1RA0LD_1RE0LA_0RC0LB_1RD---".
Definition tm' := TM_from_str "1RB1LC_1LC1RF_1RA0LD_1RE0LA_0RC1RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2843.

Module TM2844.
Definition tm := TM_from_str "1RB1LC_1LC0RF_1RA0LD_1RE0LA_0RC1RD_1LD---".
Definition tm' := TM_from_str "1RB1LC_1LC1RF_1RA0LD_1RE0LA_0RC1RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2844.

Module TM2845.
Definition tm := TM_from_str "1LB0LE_1RC1LA_---0RD_1LE0RF_0LB1LA_1RA1LB".
Definition tm' := TM_from_str "1LB0LE_1RC1LA_---0RD_1LE0RF_0LB1RE_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2845.

Module TM2846.
Definition tm := TM_from_str "1LB0RD_1RC1LF_0LE0RD_1LE1RE_0RB1LA_0LC---".
Definition tm' := TM_from_str "1LB0RD_1RC1LE_0LF0RD_1LE1RF_0LC---_0RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2846.

Module TM2847.
Definition tm := TM_from_str "1LB1RB_1RC1LF_0RF0RD_1LE0RC_1LA---_1LE0LB".
Definition tm' := TM_from_str "1LB1RB_1RC1LE_0RE0RD_0LC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2847.

Module TM2848.
Definition tm := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_1LA---_1RE1LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_0LF---_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2848.

Module TM2849.
Definition tm := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_1LA---_1LA1LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_0LF---_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2849.

Module TM2850.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1RF0RD_1LE0RA_1LA0RF_0LE---".
Definition tm' := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_0LF---_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2850.

Module TM2851.
Definition tm := TM_from_str "1LB1RB_1RC0LE_0RF0RD_1LE0RA_1LA0RF_0LE---".
Definition tm' := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_0LF---_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2851.

Module TM2852.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1RE0RD_1LE0RA_1LA0RF_0LE---".
Definition tm' := TM_from_str "1LB1RB_1RC0LF_1RF0RD_1LE0RA_0LF---_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2852.

Module TM2853.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1RF0RD_1LE0RA_1LA1LA_0LE---".
Definition tm' := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_0LF---_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2853.

Module TM2854.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1RF0RD_1LE0RA_1LA1LA_0LB---".
Definition tm' := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_0LF---_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2854.

Module TM2855.
Definition tm := TM_from_str "1LB1RB_1RC0LE_0RF0RD_1LE0RA_1LA1LA_0LE---".
Definition tm' := TM_from_str "1LB1RB_1RC0LF_1RE0RD_1LE0RA_0LF---_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2855.

Module TM2856.
Definition tm := TM_from_str "1RB1LB_1LC1RB_1LC0LD_1RE1LD_1RA0RF_---0RC".
Definition tm' := TM_from_str "1RB1RB_1LC1RB_1LC0LD_1RE1LD_1RA0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2856.

Module TM2857.
Definition tm := TM_from_str "1LB0LB_1RC1LF_0RF0RD_1LE0RC_1LA---_1LE0LB".
Definition tm' := TM_from_str "1LB1RB_1RC1LE_0RE0RD_0LC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2857.

Module TM2858.
Definition tm := TM_from_str "1RB0LB_1LC0RF_0LC0LD_1RE1LC_1RA---_1RA1RD".
Definition tm' := TM_from_str "1RB0LB_1LC0RC_1RA1RD_1RF1LE_0LE0LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2858.

Module TM2859.
Definition tm := TM_from_str "1RB1LA_1LC1RF_0LF0LD_1RE0LC_1RA---_1RE0RB".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_0LE0LD_0RC0LC_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2859.

Module TM2860.
Definition tm := TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RE0RA_0LF1LA_---1LB".
Definition tm' := TM_from_str "1LB1RD_0LC0LE_1RD0RA_1RE0RA_0LF1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2860.

Module TM2861.
Definition tm := TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LC---_0RD0RF".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LC---_0RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2861.

Module TM2862.
Definition tm := TM_from_str "1RB0LD_1LC1RE_1LA1RC_1LB1LD_---1RF_1LA0RC".
Definition tm' := TM_from_str "1RB0LD_1LC1RE_1LA1RC_1LB1LD_---1RF_0LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2862.

Module TM2863.
Definition tm := TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_0LF1LA_0RB---".
Definition tm' := TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_1LF1LA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2863.

Module TM2864.
Definition tm := TM_from_str "1RB1LA_1LC0RC_1LD1RC_0RC1LE_0LF0LA_---0RB".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_0RC1LE_1LF0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2864.

Module TM2865.
Definition tm := TM_from_str "1LB1RA_1RC0LC_1RD1LC_0RC1RE_0RF0RA_---0LA".
Definition tm' := TM_from_str "1LB1RA_1RC0LC_1RD1LC_1RD1RE_0RF0RA_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2865.

Module TM2866.
Definition tm := TM_from_str "1RB1LA_1LC0RC_1LD1RC_0LF1LE_1RB0LA_---0RB".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_1RB0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2866.

Module TM2867.
Definition tm := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_0RA0LA_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_1RB0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2867.

Module TM2868.
Definition tm := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_0RA0LA_---0LC".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_1RB0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2868.

Module TM2869.
Definition tm := TM_from_str "1RB1LA_1LC0RC_1LD1RC_0LF1LE_0RA0LA_---0RB".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_1RB0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2869.

Module TM2870.
Definition tm := TM_from_str "1RB0LF_1LC0RA_1LD1RC_1LF0LE_---0RD_1LA0LD".
Definition tm' := TM_from_str "1RB0LF_1LC0RA_1LD1RC_1LF1LE_---1LA_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2870.

Module TM2871.
Definition tm := TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RC0LA_---1LA".
Definition tm' := TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1RD0LA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2871.

Module TM2872.
Definition tm := TM_from_str "1LB1LE_1RC---_1RD1LC_1RC0LA_1RF1LD_0RA0RF".
Definition tm' := TM_from_str "1LB1LC_0RC---_1RF1LD_0LE0LA_1LC0RA_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2872.

Module TM2873.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD1RC_0LC0LA_1RF0RC_---0RB".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2873.

Module TM2874.
Definition tm := TM_from_str "1RB0LD_1LC1RE_0RA1LC_1LA0LD_0RF---_0RC1RC".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE---_0RF1RF_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2874.

Module TM2875.
Definition tm := TM_from_str "1RB0LE_1LC0RD_1LA1LC_0RB1RB_0LC0LF_0LB---".
Definition tm' := TM_from_str "1RB0LE_1LC0RD_1LA0LD_0RB1RB_0LC0LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2875.

Module TM2876.
Definition tm := TM_from_str "1RB0RD_1LC1RC_0LD1LC_1RE0LC_0RF---_0RA1RF".
Definition tm' := TM_from_str "1RB0RD_1LB1RC_0LD1LC_1RE0LC_0RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2876.

Module TM2877.
Definition tm := TM_from_str "1LB---_1RC0RA_0RD1RC_1RE1RB_1LF0LF_0RB0LE".
Definition tm' := TM_from_str "1LB---_1RC0RA_0RD0LD_1RE1RB_1LF0LF_0RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2877.

Module TM2878.
Definition tm := TM_from_str "1LB0LB_1RC0LA_0RD1RC_1RE1RB_1LB1RF_0RA---".
Definition tm' := TM_from_str "1LB0LB_1RC0LA_0RD0LD_1RE1RB_1LB1RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2878.

Module TM2879.
Definition tm := TM_from_str "1RB0LA_1LC1RF_0LD1LC_0RE0RB_1LA---_1LA1RD".
Definition tm' := TM_from_str "1RB0LA_1LC1RF_0LD1LC_1RE0RB_1RF---_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2879.

Module TM2880.
Definition tm := TM_from_str "1LB1LD_1RC0LE_0RD1RC_1RA0RF_1LA0RE_---1RA".
Definition tm' := TM_from_str "1LB1LD_1RC0LE_0RD1RC_1RA0RF_1LA0RE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2880.

Module TM2881.
Definition tm := TM_from_str "1LB0RE_1RC0LE_0RD1RC_0LA0RE_1RA1LF_0LC---".
Definition tm' := TM_from_str "1LB1RA_1RC0LE_0RD1RC_0LA0RE_1RD1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2881.

Module TM2882.
Definition tm := TM_from_str "1LB0RC_1RC0LF_0LD1RC_1RB1RE_1RA1LE_---0LE".
Definition tm' := TM_from_str "1LB1RC_1RA0LE_1RD0LD_1LB0RA_---0LF_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2882.

Module TM2883.
Definition tm := TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_---0LE".
Definition tm' := TM_from_str "1LB1RC_1RA0LE_1RD0LD_1LB0RA_---0LF_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2883.

Module TM2884.
Definition tm := TM_from_str "1LB1LF_1RC0LA_1RD1RC_0RE0RD_1LA0LA_---1LE".
Definition tm' := TM_from_str "1LB1LF_1RC1RF_1RD1RC_0RE0RD_1LA0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2884.

Module TM2885.
Definition tm := TM_from_str "1RB0LA_1LC0RF_1RD1LC_1LA1RE_1RC0RD_0LB---".
Definition tm' := TM_from_str "1RB0LA_1LC1RF_1RD1LC_1LA1RE_1RC0RD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2885.

Module TM2886.
Definition tm := TM_from_str "1RB0LF_1LC0RC_1RD1LC_---1RE_1RA1RA_0RE1LF".
Definition tm' := TM_from_str "1RB0LF_1LC0RC_1RD1LC_---1RE_1LD1RA_0RE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2886.

Module TM2887.
Definition tm := TM_from_str "1LB0LD_1RC---_1LD1RC_1RF1LE_1LC1LA_1RC0RF".
Definition tm' := TM_from_str "1LB0LC_0RA---_1RD1LF_1RE0RD_1LC1RE_1LE1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2887.

Module TM2888.
Definition tm := TM_from_str "1LB1LE_1RC0LC_1LD1RC_---0RA_1LA0RF_1RC1RE".
Definition tm' := TM_from_str "1LB1LE_1RC0LC_1LD1RC_---1LA_1LA0RF_1RC1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2888.

Module TM2889.
Definition tm := TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE0RA".
Definition tm' := TM_from_str "1LB---_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2889.

Module TM2890.
Definition tm := TM_from_str "1RB---_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD".
Definition tm' := TM_from_str "1RB---_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM2890.

Module TM2891.
Definition tm := TM_from_str "1RB0LF_1LC1RC_1LD0RC_1LE0LB_1LA0LB_---1LA".
Definition tm' := TM_from_str "1RB0LF_1LC1RC_1LD0RC_1LE0LB_1LA1RD_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2891.

Module TM2892.
Definition tm := TM_from_str "1LB---_1RC1RB_1LD0LC_1RD1LE_1LA1RF_0RB0RF".
Definition tm' := TM_from_str "1LB---_1RC1RB_1LD0LC_1RE1LF_0RB0RE_1LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2892.

Module TM2893.
Definition tm := TM_from_str "1LB0RD_1RC0RB_1LD0LC_1RA0LE_1LA0LF_1LD---".
Definition tm' := TM_from_str "1LB0RD_1RC0RB_1LD0LC_1RA0LE_1LA1LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2893.

Module TM2894.
Definition tm := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0LE_1RA1RF_0RB---".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2894.

Module TM2895.
Definition tm := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_0RB---".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2895.

Module TM2896.
Definition tm := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LB1LF_1RA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LB1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2896.

Module TM2897.
Definition tm := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LA1LF_1RA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2897.

Module TM2898.
Definition tm := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LA0LF_1RE---".
Definition tm' := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2898.

Module TM2899.
Definition tm := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_1RD---".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2899.

Module TM2900.
Definition tm := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LB0LF_1RC---".
Definition tm' := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LB1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2900.

Module TM2901.
Definition tm := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LA0LF_1RC---".
Definition tm' := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LE0LB_1LA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2901.

Module TM2902.
Definition tm := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA0RF_0LC---".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RA1RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2902.

Module TM2903.
Definition tm := TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE1RD_1RB0RB_---0LC".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_1LA0LC_0RE1LF_1RB0RB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2903.

Module TM2904.
Definition tm := TM_from_str "1RB0LF_1LC1RD_1LA0LC_0RE1RD_1RB0RB_---1RB".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_1LA0LC_0RE1LF_1RB0RB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2904.

Module TM2905.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RE_0RF1RB_0LA---".
Definition tm' := TM_from_str "1RB1RC_0LA---_1LD1RF_1LE0LD_1RC0RA_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2905.

Module TM2906.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RE_0RF1RB_0LA---".
Definition tm' := TM_from_str "1RB1RE_1LC---_1LD0LC_1RE0RA_1LC1RF_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2906.

Module TM2907.
Definition tm := TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA0LF_0RD0RB_1LB---".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA0LF_0RD0RB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2907.

Module TM2908.
Definition tm := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB1LE_0LB0LF_0LC---".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB1LE_0LB1LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2908.

Module TM2909.
Definition tm := TM_from_str "1RB0RD_1LC0RA_1LA0LC_0RE0LB_1LB0RF_1RB---".
Definition tm' := TM_from_str "1RB0RD_1LC0RA_1LA0LC_0RE0LB_1LB1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2909.

Module TM2910.
Definition tm := TM_from_str "1LB0RD_1RC1LE_0RD0RC_1LE0LA_1LF0RD_1LA---".
Definition tm' := TM_from_str "1LB1RD_1RC1LE_0RD0RC_1LE0LA_1LF0RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2910.

Module TM2911.
Definition tm := TM_from_str "1RB1RC_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Definition tm' := TM_from_str "1RB1RC_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2911.

Module TM2912.
Definition tm := TM_from_str "1LB1RB_1RC1LE_0RD0RC_1LE0LA_1LF0RD_1LA---".
Definition tm' := TM_from_str "1LB1RD_1RC1LE_0RD0RC_1LE0LA_1LF0RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2912.

Module TM2913.
Definition tm := TM_from_str "1RB1LB_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Definition tm' := TM_from_str "1RB1LB_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2913.

Module TM2914.
Definition tm := TM_from_str "1RB0RB_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Definition tm' := TM_from_str "1RB1LB_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2914.

Module TM2915.
Definition tm := TM_from_str "1RB0RB_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Definition tm' := TM_from_str "1RB1LB_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2915.

Module TM2916.
Definition tm := TM_from_str "1RB0LE_1LC1RF_0LD0LC_1RE1RB_1RF---_0RA0RE".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE0RF_1RB0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2916.

Module TM2917.
Definition tm := TM_from_str "1RB0RF_1LC0RF_0LD0LC_1RE1RB_1RE0RA_0RA---".
Definition tm' := TM_from_str "1LB0RF_0RC0LD_1RE1RA_0LC0LD_1RE0RA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2917.

Module TM2918.
Definition tm := TM_from_str "1RB1RF_1LC1RA_0LD0LC_1RE0RB_1LB---_0RD0RA".
Definition tm' := TM_from_str "1RB1RF_1LC1RA_0LD0LC_1RE0RB_1RF---_0RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2918.

Module TM2919.
Definition tm := TM_from_str "1RB0RF_1LC0RD_0LD0LC_1RE1LC_0RB1RA_1RE---".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_0LD0LC_1RE1LC_0RB1RA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2919.

Module TM2920.
Definition tm := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0LA---_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2920.

Module TM2921.
Definition tm := TM_from_str "1RB0RC_1LC0RF_0LD0LC_1RE0LA_0RA---_0RC1RD".
Definition tm' := TM_from_str "1RB0RC_1LC0RF_0LD0LC_1RE0LA_0RA---_1LE1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2921.

Module TM2922.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0RD0RC_1LE1LB_0LA0LF_1LE---".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RC0RD_1LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2922.

Module TM2923.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0RD0RC_1LE1LB_0LA0LF_1LE---".
Definition tm' := TM_from_str "1LB0RF_1RC1LE_0LD0RC_0RB1RE_0LA0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2923.

Module TM2924.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0RD0RC_1LE1LB_0LA0LF_1LE---".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_0LD0RC_0RB0RE_1LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2924.

Module TM2925.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0RD0RC_1LE1LB_0LA0LF_1LE---".
Definition tm' := TM_from_str "1LB1RC_1RC1LF_0LD0RC_0RB0RE_1LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2925.

Module TM2926.
Definition tm := TM_from_str "1LB0RD_1RC1LE_0RD0RC_1LE1LB_0LA0LF_1LA---".
Definition tm' := TM_from_str "1LB1RC_1RC1LE_1LD0RC_0RA0RB_0LA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2926.

Module TM2927.
Definition tm := TM_from_str "1LB0RD_1RC1LE_0RD0RC_1LE1LB_0LA0LF_1LA---".
Definition tm' := TM_from_str "1LB1RC_1RC1LE_1LD0RC_0RA0LA_1RD0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2927.

Module TM2928.
Definition tm := TM_from_str "1LB0RD_1RC1LE_0RD0RC_1LE1LB_0LA0LF_1LA---".
Definition tm' := TM_from_str "1LB1RC_1RC1LE_1LD0RC_0RA0LA_0LA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2928.

Module TM2929.
Definition tm := TM_from_str "1LB0RE_1RC1LF_0RD0RC_0LE1LB_1LF---_0LA0LE".
Definition tm' := TM_from_str "1LB0RF_0RC1LE_1RD1LC_0LB0RD_0LA0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2929.

Module TM2930.
Definition tm := TM_from_str "1LB0LA_1RC---_0RD0RC_0LE1LA_1LE1LF_0LA1RA".
Definition tm' := TM_from_str "1LB0LA_1RC---_0RD0RC_0LE1LA_1LE1LF_1RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2930.

Module TM2931.
Definition tm := TM_from_str "1RB0RF_1LC0RA_0LD0LC_0RE1RA_1RE0RB_---0RA".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_0LD0LC_0RE1RA_1RE0RB_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2931.

Module TM2932.
Definition tm := TM_from_str "1RB1RE_1LC1RE_0LD0LC_0RE0RF_0RA---_1RF1RA".
Definition tm' := TM_from_str "1RB1RE_1LC1LF_0LD0LC_0RE0RF_0RA---_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2932.

Module TM2933.
Definition tm := TM_from_str "1RB1RA_1LC1RE_0LD0LC_0RE0RF_0RA---_1RF1LA".
Definition tm' := TM_from_str "1RB1RA_1LC1RE_0LD0LC_0RE0RF_0RA---_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2933.

Module TM2934.
Definition tm := TM_from_str "1RB0RB_1LC1RE_0LD0LC_1RD0RB_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LB_1LC1RE_0LD0LC_1RD0RB_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2934.

Module TM2935.
Definition tm := TM_from_str "1LB1RA_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB0RE_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2935.

Module TM2936.
Definition tm := TM_from_str "1LB1LA_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1RA---".
Definition tm' := TM_from_str "1LB1LA_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2936.

Module TM2937.
Definition tm := TM_from_str "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---".
Definition tm' := TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2937.

Module TM2938.
Definition tm := TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_1RC---".
Definition tm' := TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2938.

Module TM2939.
Definition tm := TM_from_str "1RB0RD_1LC0RE_0RD0LC_1LE1RA_1LF---_1RD0RC".
Definition tm' := TM_from_str "1RB0RD_1LC0RE_0RD0LC_1LE1RA_1LF---_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2939.

Module TM2940.
Definition tm := TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE1LE_1RA---_1RE0RB".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1RA0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2940.

Module TM2941.
Definition tm := TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE0LC_1RA---_1RE0RB".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1RA0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2941.

Module TM2942.
Definition tm := TM_from_str "1LB1RA_1RC1LF_0LD0RC_1RE1LE_1LA---_1LA0LB".
Definition tm' := TM_from_str "1LB1RA_1RC1LF_0LD0RC_1RE1LE_1LA---_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2942.

Module TM2943.
Definition tm := TM_from_str "1LB1RA_1RC1LE_0LD0RC_1RE1LF_1LA0LB_0RB---".
Definition tm' := TM_from_str "1LB1RA_1RC1LF_0LD0RC_1RE1LE_1LA---_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2943.

Module TM2944.
Definition tm := TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LC1LE_1RA---_1RE0RB".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1RA0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2944.

Module TM2945.
Definition tm := TM_from_str "1LB0RE_1RC0RD_0LD0RC_0RB1LE_1LF---_0LA0LE".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_0LD0RC_0RB1LE_1LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2945.

Module TM2946.
Definition tm := TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_1RD0LA_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC1LB_0LC1LD_0LA1RE_1RC0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2946.

Module TM2947.
Definition tm := TM_from_str "1LB0LF_1RC0RE_0LD0RC_0RB1LE_0LA1LA_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC1LB_0LC1LD_0LA1RE_1RC0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2947.

Module TM2948.
Definition tm := TM_from_str "1LB0LF_1RC1RD_0LD0RC_0RB1LE_0LA1LB_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC1LB_0LC1LD_0LA1RE_1RC0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2948.

Module TM2949.
Definition tm := TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA---_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC1LB_0LC1LD_0LA1RE_1RC0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2949.

Module TM2950.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0LD0RC_0RB1LE_0LA0LF_1LE---".
Definition tm' := TM_from_str "1LB0RF_0RC1LE_1RD1LC_0LB0RD_0LA0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2950.

Module TM2951.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RE_0RA1RF_0RE---".
Definition tm' := TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2951.

Module TM2952.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0LD0RC_0RB1RE_0LA0LF_1LD---".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_0LD0RC_0RB0RE_1LD---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2952.

Module TM2953.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0LD0RC_0RB1RE_0LA0LF_1LD---".
Definition tm' := TM_from_str "1LB1RC_1RC1LF_0LD0RC_0RB0RE_1LD---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2953.

Module TM2954.
Definition tm := TM_from_str "1RB0RF_1LC0RF_0RD0LC_0LB0LE_1RE0RA_0RA---".
Definition tm' := TM_from_str "1LB0RF_0RC0LD_1RE1RA_0LC0LD_1RE0RA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2954.

Module TM2955.
Definition tm := TM_from_str "1LB0RF_1RC1LE_0LD0RC_0RB1LD_0LA0LF_1LE---".
Definition tm' := TM_from_str "1LB0RF_0RC1LE_1RD1LC_0LB0RD_0LA0LF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2955.

Module TM2956.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RD_0RA1RF_0RE---".
Definition tm' := TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2956.

Module TM2957.
Definition tm := TM_from_str "1RB0LF_1LC1RE_0RD0LC_0LB1LA_0RA0RF_1RE---".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE0RF_1RB0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2957.

Module TM2958.
Definition tm := TM_from_str "1RB0RB_1LC1RE_1LD0LC_1RE0LF_0RA1LF_---1RB".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_1LA0LC_0RE1LF_1RB0RB_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2958.

Module TM2959.
Definition tm := TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE0LB_1LB0RF_---1LB".
Definition tm' := TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RD_1RF0LB_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2959.

Module TM2960.
Definition tm := TM_from_str "1LB0LA_1RC1LF_1RD0RC_0RE0RB_1LF---_0LB1LA".
Definition tm' := TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE0RB_1LD---_0LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2960.

Module TM2961.
Definition tm := TM_from_str "1LB---_1RC0RF_1RD0RC_0RE0RB_0LF1LB_1LF0LA".
Definition tm' := TM_from_str "1LB---_1RC0RF_0LE0RD_1RB1RE_0LC1LF_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2961.

Module TM2962.
Definition tm := TM_from_str "1RB1LD_1LC0RF_1LD0LC_0LE0LD_1RE0RA_0RC---".
Definition tm' := TM_from_str "1RB0LF_1LC0RF_1LD0LC_0LE0LD_1RE0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2962.

Module TM2963.
Definition tm := TM_from_str "1RB1LF_1LC0RA_1LD0LC_0LE0LA_0RA1LA_0RB---".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_1LD0LC_0LE0LA_0RE1LA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2963.

Module TM2964.
Definition tm := TM_from_str "1RB0LF_1LC0RA_1LD0LC_0LE0LA_0RA1LA_0RE---".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_1LD0LC_0LE0LA_0RE1LA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2964.

Module TM2965.
Definition tm := TM_from_str "1RB0RF_1LC---_1LD0LC_1RD1RE_1RF0LD_0RA1RB".
Definition tm' := TM_from_str "1RB0RF_1LC---_1LD0LC_1RD1RE_1RF1RF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2965.

Module TM2966.
Definition tm := TM_from_str "1RB0RF_1LC---_1LD0LC_1RD1RE_1LD1RF_0RA1RB".
Definition tm' := TM_from_str "1RB0RF_1LC---_1LD0LC_1RD1RE_1RF1RF_0RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2966.

Module TM2967.
Definition tm := TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA1RC_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC1LB_0LC1LD_0LA1RE_1RC0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2967.

Module TM2968.
Definition tm := TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RB_1LA---".
Definition tm' := TM_from_str "1LB0LF_1RC1LB_0LC1LD_0LA1RE_1RC0RE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2968.

Module TM2969.
Definition tm := TM_from_str "1LB0RB_1RC1LD_1RD0RC_0LB0LE_---1LF_1LF1LA".
Definition tm' := TM_from_str "1LB0LB_1RC1LD_1RD0RC_0LB0LE_---1LF_1LF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2969.

Module TM2970.
Definition tm := TM_from_str "1RB1RA_1LC1RD_1LD0LC_0RB0RE_---1RF_1RF1RA".
Definition tm' := TM_from_str "1RB1LE_1LC1RD_1LD0LC_0RB0RE_---1RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2970.

Module TM2971.
Definition tm := TM_from_str "1RB1RA_1LC1RD_1LD0LC_0RB0RE_---1RF_1RF1LA".
Definition tm' := TM_from_str "1RB1LE_1LC1RD_1LD0LC_0RB0RE_---1RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2971.

Module TM2972.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RF_1LF---_1RB1RB".
Definition tm' := TM_from_str "1RB1RB_1LC0LE_1LD0LC_1RE0RA_1RB1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2972.

Module TM2973.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RF_1LF---_1RB1RB".
Definition tm' := TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RF_1RD---_1RB1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2973.

Module TM2974.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RF_1LF---_1RB1RB".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0RF_1LF---_1RB1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2974.

Module TM2975.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA0RF_1RD0RB_---1LC".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA1RF_1RD0RB_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2975.

Module TM2976.
Definition tm := TM_from_str "1RB0LF_1LC1RE_1LD0LC_1LA---_0RA0RE_1RD1RB".
Definition tm' := TM_from_str "1RB1LC_1LC1RF_1LC0LD_1LE0LD_1LA---_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2976.

Module TM2977.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1RD0RC_1RA0RE_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RD0RC_1LA0RE_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2977.

Module TM2978.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1LA1LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA1LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2978.

Module TM2979.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RD0RC_0LA0LE_1LF0RA_0RB---".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RD0RC_0LA0LE_1LF0RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2979.

Module TM2980.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RD0LC_1LE---_1RF1LE_1LD1RA".
Definition tm' := TM_from_str "1RB0RD_1LC0RE_0RD0LC_1LE1RA_1LF---_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2980.

Module TM2981.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1RD0LC_1LE---_1RF1LE_0LC1RA".
Definition tm' := TM_from_str "1RB0RD_1LC0RE_0RD0LC_1LE1RA_1LF---_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2981.

Module TM2982.
Definition tm := TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_1RC0RE_1LA---".
Definition tm' := TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_1RC0RE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2982.

Module TM2983.
Definition tm := TM_from_str "1LB---_1RC1LE_1LD0RC_1RE0LC_1LF0RD_1RB1LA".
Definition tm' := TM_from_str "1LB---_1RC1LE_1LD0RC_1RE0LC_1LF0RD_0RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2983.

Module TM2984.
Definition tm := TM_from_str "1LB1RC_1RC0LF_1LD0RC_0LE---_0RB1LA_1RD1LC".
Definition tm' := TM_from_str "1LB1RC_1RC0LF_1LD0RC_1LE---_0RA0RB_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2984.

Module TM2985.
Definition tm := TM_from_str "1LB1RC_1RC0LF_1LD0RC_0LE---_0RB1LA_1LA1LC".
Definition tm' := TM_from_str "1LB1RC_1RC0LF_1LD0RC_1LE---_0RA0RB_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2985.

Module TM2986.
Definition tm := TM_from_str "1RB0RB_1LC0RF_1RD0LC_0RE0RA_0LB1RA_1RA---".
Definition tm' := TM_from_str "1RB0RB_1LC0RF_1RD0LC_0RE0RA_0LB1RA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2986.

Module TM2987.
Definition tm := TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD0LB".
Definition tm' := TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LD_0LF0RA_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2987.

Module TM2988.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1RD0LC_0LE1LA_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1RA0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2988.

Module TM2989.
Definition tm := TM_from_str "1RB1LF_1LC0RE_1RD0LC_1LB0RA_1RA0LB_---0RD".
Definition tm' := TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LD_0LF0RA_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2989.

Module TM2990.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1LD0RC_1RA1RE_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LF_0LD0RC_1RE1LF_1LA---_1LE0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2990.

Module TM2991.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1LD0RC_1RA0LF_1LA0LB_0RD---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1LD0RC_1RA1LF_1LA0LB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2991.

Module TM2992.
Definition tm := TM_from_str "1LB---_1RC0LD_0RE1LB_0LB0LC_0RF0RA_0LA0RD".
Definition tm' := TM_from_str "1LB---_1RC0LD_0RE1LB_0LB0LC_0RF1RA_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2992.

Module TM2993.
Definition tm := TM_from_str "1RB---_1LC0RD_0LE1RB_0RB0RC_0LF0LA_0RA1LC".
Definition tm' := TM_from_str "1RB---_1LC0RD_0LE1RB_0RB0RC_0LF1LA_0RA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2993.

Module TM2994.
Definition tm := TM_from_str "1LB0LD_1RC0RE_0LA1RB_---1LB_0RC0RF_1LC0LF".
Definition tm' := TM_from_str "1LB0LD_1RC0RE_0LA1RB_---0RC_0RC0RF_1LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2994.

Module TM2995.
Definition tm := TM_from_str "1LB1LF_1RC1LD_1RA1RB_0LE0LD_1RE0RA_0RE---".
Definition tm' := TM_from_str "1LB---_1RC1LD_1RA1RB_0LE0LD_1RE0RF_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2995.

Module TM2996.
Definition tm := TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LB0LA_0RC0RF_1RB---".
Definition tm' := TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LB0LA_0RC0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2996.

Module TM2997.
Definition tm := TM_from_str "1RB1LD_1LC0LC_1RA1LB_1RE0RA_0RF0RD_0LA---".
Definition tm' := TM_from_str "1RB0RF_1LC---_1RE1LD_1LC0LC_1RD1LF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2997.

Module TM2998.
Definition tm := TM_from_str "1RB1LC_1LC0RA_0LD1LB_1RE0LE_0RB0LF_---0RA".
Definition tm' := TM_from_str "1RB0LE_1LC0RA_0LD1LB_1RE0LE_0RB0LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2998.

Module TM2999.
Definition tm := TM_from_str "1LB0LE_1RC0RB_0RD1RB_1RE0RF_1LA0LE_0RB---".
Definition tm' := TM_from_str "1LB---_1RC0RB_0RD1RB_1RE1RA_1LF0LE_1LB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM2999.

Module TM3000.
Definition tm := TM_from_str "1LB0LA_1RC1RF_0RD1RB_0RE---_0RF1LA_1LA0LC".
Definition tm' := TM_from_str "1LB0LA_1RC1RF_0RD1RB_0RE---_0RF0LE_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3000.

Module TM3001.
Definition tm := TM_from_str "1LB1LE_1RC1LF_0RD1RB_0RE---_1RA0RE_0LA0LF".
Definition tm' := TM_from_str "1LB1LE_1RC1LF_0RD1RB_1LE---_1RA0RE_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3001.

Module TM3002.
Definition tm := TM_from_str "1LB0LA_1RC0LD_0RD1RB_1LA0RE_1RC1RF_0LC---".
Definition tm' := TM_from_str "1LB0LA_1RC0LD_0RD1RB_1LA0RE_1RC1RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3002.

Module TM3003.
Definition tm := TM_from_str "1RB0RB_1LC1RE_0LD1LB_1LA0LF_0RA0RB_1LA---".
Definition tm' := TM_from_str "1RB0RB_1LC1RE_0LD1LB_1LA0LF_0RA0RB_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3003.

Module TM3004.
Definition tm := TM_from_str "1LB0RF_1RC0LE_0RD1RB_1RA0LA_0LA0RB_1LE---".
Definition tm' := TM_from_str "1LB1RF_1RC0LE_0RD1RB_1RA0LA_0LA0RB_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3004.

Module TM3005.
Definition tm := TM_from_str "1LB1LE_1RC1LF_1RD1RB_1LE---_1RA0RE_0LA0LF".
Definition tm' := TM_from_str "1LB1LE_1RC1LF_0RD1RB_1LE---_1RA0RE_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3005.

Module TM3006.
Definition tm := TM_from_str "1RB1RE_1LC0LE_1LD1LB_1RE0LC_0LF0RA_---1RC".
Definition tm' := TM_from_str "1RB1RE_1LC0LE_1LD1LB_1RE0LC_1LF0RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3006.

Module TM3007.
Definition tm := TM_from_str "1LB1LE_1RC1RF_1RD1RB_1LE0RE_1RD0LA_---1LD".
Definition tm' := TM_from_str "1LB1LF_1RC0RE_1RD1RB_1LE0RF_---0LA_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3007.

Module TM3008.
Definition tm := TM_from_str "1LB0LD_1RC0RF_1RD1RB_1LE0LC_---0LA_0RC1RD".
Definition tm' := TM_from_str "1LB0LD_1RC0RF_1RD1RB_1LE0LC_---0LA_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3008.

Module TM3009.
Definition tm := TM_from_str "1RB---_1LC0RB_1LD1LB_0LE1LF_1RA0LF_0RA1LB".
Definition tm' := TM_from_str "1RB---_1LC0RB_1LD1RD_0LF1LE_0RA1LB_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3009.

Module TM3010.
Definition tm := TM_from_str "1LB1LC_1RC0LA_1RD1RB_1LA1RE_0RB0RF_1RA---".
Definition tm' := TM_from_str "1LB1RE_1RC0LD_1RA1RB_1LB1LC_0RB0RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3010.

Module TM3011.
Definition tm := TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA1LF_0RA0LB_---1RC".
Definition tm' := TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA1LF_0RA0LB_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3011.

Module TM3012.
Definition tm := TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA0LF_0RA0LB_---1LC".
Definition tm' := TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA1LF_0RA0LB_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3012.

Module TM3013.
Definition tm := TM_from_str "1LB0RC_1RC0LE_1RD1RB_1RA0RF_0RD1LB_1LA---".
Definition tm' := TM_from_str "1LB0RC_1RC0LE_1RD1RB_1RA1RF_0RD1LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3013.

Module TM3014.
Definition tm := TM_from_str "1RB0LD_1LC1RF_1RD1LB_0RA1RE_---0RF_0RD0LC".
Definition tm' := TM_from_str "1LB1RC_0RA1RE_1LD1RF_1RB1LC_---0RF_0RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3014.

Module TM3015.
Definition tm := TM_from_str "1RB1RB_1LC1RF_1RD1LB_0RA1RE_---0RF_0RD0LC".
Definition tm' := TM_from_str "1LB1RC_0RA1RE_1LD1RF_1RB1LC_---0RF_0RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3015.

Module TM3016.
Definition tm := TM_from_str "1LB1LF_1RC0LA_1LD1RB_1LA0LE_---0RC_0RB0RF".
Definition tm' := TM_from_str "1LB1RC_1RA1LD_1RA0LE_---1LE_1LC1LF_0RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3016.

Module TM3017.
Definition tm := TM_from_str "1RB1LC_1LC0LF_1RD1LB_---0RE_1LF0RA_0LC1LB".
Definition tm' := TM_from_str "1RB1LC_1LC0LF_1RD1LB_---0RE_1LF0RA_0LC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3017.

Module TM3018.
Definition tm := TM_from_str "1LB0LC_1RC0RC_1LD1RB_0LF0LE_---0LA_1RD0RA".
Definition tm' := TM_from_str "1LB0LE_1RC1RC_1LA1RD_1RC0RC_---0LF_1LD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3018.

Module TM3019.
Definition tm := TM_from_str "1LB0LC_1RC0RC_1LD1RB_0LF0LE_---0LA_0RA0RD".
Definition tm' := TM_from_str "1LB0LE_1RC1RC_1LA1RD_1RC0RC_---0LF_1LD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3019.

Module TM3020.
Definition tm := TM_from_str "1LB0LC_1RC0RC_1LD1RB_0LF0LE_---0LA_0RA0RA".
Definition tm' := TM_from_str "1LB0LE_1RC1RC_1LA1RD_1RC0RC_---0LF_1LD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3020.

Module TM3021.
Definition tm := TM_from_str "1RB1LE_1LC1LE_1RD1LB_---0LE_0LB1RF_1RC0RA".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LC1LF_---1RC_0LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3021.

Module TM3022.
Definition tm := TM_from_str "1LB1RF_1RC0LB_1LD1RB_1RA0RE_---1LC_1RD0RA".
Definition tm' := TM_from_str "1LB1RF_1RC0LE_1LD1RB_1RA0RE_---1LC_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3022.

Module TM3023.
Definition tm := TM_from_str "1RB0LF_1LC1LE_1RD1LB_1LE1RD_---1RF_1LA0RA".
Definition tm' := TM_from_str "1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3023.

Module TM3024.
Definition tm := TM_from_str "1RB0LF_1LC1LE_1RD1LB_0RA1RD_---1RF_1LA0RA".
Definition tm' := TM_from_str "1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3024.

Module TM3025.
Definition tm := TM_from_str "1LB0LD_1RC1RE_1LD1RB_1LA1RD_1RF0LF_---0RB".
Definition tm' := TM_from_str "1LB0LD_1RC1RE_1RD1RB_1LA1RD_1RF0LF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3025.

Module TM3026.
Definition tm := TM_from_str "1RB1LE_1LC1LE_1RD1LB_---1RC_0LB1RF_0RA0LE".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LC1LF_---1RC_0LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3026.

Module TM3027.
Definition tm := TM_from_str "1RB1LF_1LC1LE_1RD1LB_---1RC_0LB1RF_0RB0RA".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LC1LF_---1RC_0LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3027.

Module TM3028.
Definition tm := TM_from_str "1RB1LF_1LC1LE_1RD1LB_---1RC_0LB1RF_0LB0RA".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LC1LF_---1RC_0LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3028.

Module TM3029.
Definition tm := TM_from_str "1RB1LF_1LC1LE_1RD1LB_---1RC_1RA1RF_0LB0RA".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LC1LF_---1RC_0LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3029.

Module TM3030.
Definition tm := TM_from_str "1RB1LF_1LC1LE_1RD1LB_---1RC_0RA1RF_0LB0RA".
Definition tm' := TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LC1LF_---1RC_0LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3030.

Module TM3031.
Definition tm := TM_from_str "1LB1LE_1RC0LF_1LD1RB_---1LA_1RF1LB_1LD0RB".
Definition tm' := TM_from_str "1LB1LE_1RC0LF_1LD1RB_---1LA_1RF0RD_1LD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3031.

Module TM3032.
Definition tm := TM_from_str "1LB1RB_1RC0LB_1RD0LB_0RE1RF_1LA0RA_---0LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LB_1RD0LB_0RE1RF_1LA0RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3032.

Module TM3033.
Definition tm := TM_from_str "1LB0RF_1RC1LC_1RD0LB_---1RE_1LB1RA_0LF0RB".
Definition tm' := TM_from_str "1LB0RF_1RC1LC_1RD0LB_---1RE_0LE1RA_0LF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3033.

Module TM3034.
Definition tm := TM_from_str "1LB1RE_1RC1LC_1RD0LB_---1RA_0LD0RF_0LF0RB".
Definition tm' := TM_from_str "1LB0RF_1RC1LC_1RD0LB_---1RE_0LE1RA_0LF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3034.

Module TM3035.
Definition tm := TM_from_str "1RB0LB_1LC1LD_1RF0RB_0LE---_0RB0LA_1LB0RC".
Definition tm' := TM_from_str "1RB0LB_1LC1LD_1RF0RB_0LE---_0RB0LA_1LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3035.

Module TM3036.
Definition tm := TM_from_str "1LB---_1RC1LD_1RF0LB_1RE1LB_0RA0RC_0RD0RB".
Definition tm' := TM_from_str "1LB---_0RC0RD_1RF1LD_1RE1LC_1RB0LD_0RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3036.

Module TM3037.
Definition tm := TM_from_str "1LB0RC_1RC1LD_1RA0LB_0LE1LC_1RB1LF_---0LB".
Definition tm' := TM_from_str "1LB0RC_1RC1LD_1RA0LB_0LE1LC_1RB1LF_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3037.

Module TM3038.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE0RF_1RA0RD_1RE---".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE1RF_1RA0RD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3038.

Module TM3039.
Definition tm := TM_from_str "1RB1LD_1LC1RE_0RA0LB_1LA0LF_0RB0RC_---1RE".
Definition tm' := TM_from_str "1RB1LD_1LC1RE_0RA0LB_1LA1LF_0RB0RC_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3039.

Module TM3040.
Definition tm := TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LA0LF_---0RE".
Definition tm' := TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LA1LF_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3040.

Module TM3041.
Definition tm := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_---1RC".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC1RF_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3041.

Module TM3042.
Definition tm := TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_---1RB".
Definition tm' := TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC1LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3042.

Module TM3043.
Definition tm := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF1RB_---1LC".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3043.

Module TM3044.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RD0RF_---1LB".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RD1RF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3044.

Module TM3045.
Definition tm := TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RB0RC_0LB0LF_---1RB".
Definition tm' := TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RB0RC_0LB1LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3045.

Module TM3046.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0RF1LE_---1RC".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RF1LE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3046.

Module TM3047.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RF1RC_---0LC".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RF1LE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3047.

Module TM3048.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RF1RC_---1LA".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RF1LE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3048.

Module TM3049.
Definition tm := TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RB0RC_0LF1LC_---1RD".
Definition tm' := TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RB0RC_1LF1LC_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3049.

Module TM3050.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0RF1RC_---1RC".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RF1LE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3050.

Module TM3051.
Definition tm := TM_from_str "1RB0RC_1LC0RD_1LA0LB_1LC1RE_1RA1RF_0LD---".
Definition tm' := TM_from_str "1RB0RC_1LC0RD_1LA0LB_1LC1RE_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3051.

Module TM3052.
Definition tm := TM_from_str "1RB0RC_1LC0RD_1LA0LB_1LC1RE_1RA1RF_1RA---".
Definition tm' := TM_from_str "1RB0RC_1LC0RD_1LA0LB_1LC1RE_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3052.

Module TM3053.
Definition tm := TM_from_str "1RB1LD_1LC0RD_1LA0LB_0LE0RE_1RB1LF_1LA---".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_0RA0LB_1LE---_1RB1LF_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3053.

Module TM3054.
Definition tm := TM_from_str "1RB1LD_1LC0RD_1LA0LB_0LE0RE_1RB0LF_0RB---".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_0RA0LB_1LE---_1RB1LF_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3054.

Module TM3055.
Definition tm := TM_from_str "1LB1LD_1RC0LA_1RA0RB_1LE0RC_0LF0LC_1RC---".
Definition tm' := TM_from_str "1LB1LD_1RC0LA_1RA0RB_1LE0RC_1LF0LC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3055.

Module TM3056.
Definition tm := TM_from_str "1RB1LD_1LC0RD_1RA0LB_0LE0RE_1RB1LF_1LA---".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_0RA0LB_1LE---_1RB1LF_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3056.

Module TM3057.
Definition tm := TM_from_str "1LB0LD_1RC1LE_1LA0RB_1LC0LC_0LF---_0LC1LB".
Definition tm' := TM_from_str "1LB0LD_1RC1LE_1LA0RB_1LC0RE_0LF---_0LC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3057.

Module TM3058.
Definition tm := TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LB1LE_0LF0LC_0RB---".
Definition tm' := TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LB1LE_1LF0LC_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3058.

Module TM3059.
Definition tm := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB0RF_1LB0RC_---0LD".
Definition tm' := TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RB1RF_1LB0RC_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3059.

Module TM3060.
Definition tm := TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LB0LF_1RB0LC_---0RC".
Definition tm' := TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LB1LF_1RB0LC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3060.

Module TM3061.
Definition tm := TM_from_str "1LB0LD_1RC0LB_0RD0RB_1LE1LB_0LF1LA_---1RD".
Definition tm' := TM_from_str "1LB0LD_1RC0LB_0RD0RB_1LE1LB_1LF1LA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3061.

Module TM3062.
Definition tm := TM_from_str "1LB0LE_1RC0LA_0RD0RB_1RE0RF_1LA0RC_0RB---".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_0RD0RB_1RE1RF_1LA0RC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3062.

Module TM3063.
Definition tm := TM_from_str "1RB0RA_1LC1LB_0LD0LB_0LE0RD_0LF---_1RF1RA".
Definition tm' := TM_from_str "1RB0RA_1LC1LB_0LD0LB_0LE0LF_0LF---_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3063.

Module TM3064.
Definition tm := TM_from_str "1RB0RA_1LC1LB_0LD0LB_0LE0LF_1RC---_1RF1RA".
Definition tm' := TM_from_str "1RB0RA_1LC1LB_0LD0LB_0LE0LF_0LF---_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3064.

Module TM3065.
Definition tm := TM_from_str "1LB0LE_1RC0LA_0RD0RB_0RE0RF_1LA1RB_1RC---".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_0RD0RB_0RE1RF_1LA1RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3065.

Module TM3066.
Definition tm := TM_from_str "1LB0LA_1RC0LD_0RD0RB_1LA0RE_1RF---_0RB1LC".
Definition tm' := TM_from_str "1LB0LD_1RC0LD_0RD0RB_1LE0RF_1LB0LE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3066.

Module TM3067.
Definition tm := TM_from_str "1LB0RC_1RC0LB_0RD0RB_0LA1RE_1RA1RF_0LD---".
Definition tm' := TM_from_str "1LB0RC_1RC0LB_0RD0RB_0LA1RE_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3067.

Module TM3068.
Definition tm := TM_from_str "1LB0RC_1RC0LB_0RD0RB_0LA1RE_1RA1RF_1RA---".
Definition tm' := TM_from_str "1LB0RC_1RC0LB_0RD0RB_0LA1RE_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3068.

Module TM3069.
Definition tm := TM_from_str "1RB0RA_1LC0LB_0RD0LB_0RA1RE_1RD0RF_0RC---".
Definition tm' := TM_from_str "1RB0LC_1LC0LB_0RD0LB_0RA1RE_1RD0RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3069.

Module TM3070.
Definition tm := TM_from_str "1LB1RE_1RC1RE_0LD0RB_1RF1LE_1RD0LE_0RA---".
Definition tm' := TM_from_str "1LB1RE_1RC1LF_0LD0RB_1RF1LE_1RD0LE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3070.

Module TM3071.
Definition tm := TM_from_str "1LB1LD_1RC0RC_0LD0RB_1LF1LE_0RB---_0LA0RA".
Definition tm' := TM_from_str "1LB1LD_1RC0RC_0LD0RB_1LF1LE_0RB---_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3071.

Module TM3072.
Definition tm := TM_from_str "1RB1LF_1LC0RE_0RD0LB_1LC1RE_0RA1RF_0LC---".
Definition tm' := TM_from_str "1RB1LF_1LC0RE_0RD0LB_1RE1RE_0RA1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3072.

Module TM3073.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_1RF---_0RA0LA".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3073.

Module TM3074.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_0LC---_0RA1RF".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3074.

Module TM3075.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_0LC---_0RA0LA".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3075.

Module TM3076.
Definition tm := TM_from_str "1RB0RF_1LC1RB_0RD0LB_---0LE_1RE0RA_1RD1RE".
Definition tm' := TM_from_str "1LB0RB_0RC1RF_---1RD_1LE1RD_1RB0LD_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3076.

Module TM3077.
Definition tm := TM_from_str "1LB0LB_1RC0RE_0LD0RB_0LA1LD_0RF0RF_1RC---".
Definition tm' := TM_from_str "1LB0LB_1RC0RE_0LD0RB_0LA1LD_1RF1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3077.

Module TM3078.
Definition tm := TM_from_str "1LB0LB_1RC0RE_0LD0RB_0LA1LD_0RB0RF_0LE---".
Definition tm' := TM_from_str "1LB0LB_1RC0RE_0LD0RB_0LA1LD_0RB1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3078.

Module TM3079.
Definition tm := TM_from_str "1LB0LB_1RC0RE_0LD0RB_0LA1LD_0RB0RF_1RC---".
Definition tm' := TM_from_str "1LB0LB_1RC0RE_0LD0RB_0LA1LD_0RB1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3079.

Module TM3080.
Definition tm := TM_from_str "1RB1LF_1LC0RE_0RD0LB_1RE0LC_0RA1RF_0LC---".
Definition tm' := TM_from_str "1RB1LF_1LC0RE_0RD0LB_1RE1RE_0RA1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3080.

Module TM3081.
Definition tm := TM_from_str "1LB1LC_1RC1LE_1RD0RB_1LE1RC_0LA0LF_---1RA".
Definition tm' := TM_from_str "1LB1LC_1RC1LE_1RD0RB_1LE1RC_0LA1LF_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3081.

Module TM3082.
Definition tm := TM_from_str "1LB0LF_1RC0LE_1RD0RB_1LE0RC_0LA0LD_0LD---".
Definition tm' := TM_from_str "1LB1LF_1RC0LE_1RD0RB_1LE0RC_0LA0LD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3082.

Module TM3083.
Definition tm := TM_from_str "1LB1LC_1RC0LA_1RD0RB_1RE0LF_1RF---_1RA1RD".
Definition tm' := TM_from_str "1LB1LC_1RC0LA_1RD0RB_1LE1RF_1RA1RD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3083.

Module TM3084.
Definition tm := TM_from_str "1LB1LC_1RC0LA_1RD0RB_1RE1RE_1RF---_1RA1RD".
Definition tm' := TM_from_str "1LB1LC_1RC0LA_1RD0RB_1LE1RF_1RA1RD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3084.

Module TM3085.
Definition tm := TM_from_str "1LB1LC_1RC0LF_1RD0RB_0LE1RC_---1RF_1LA0LD".
Definition tm' := TM_from_str "1LB1LC_1RC0LF_1RD0RB_1LE1RC_---1LC_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3085.

Module TM3086.
Definition tm := TM_from_str "1RB0RD_1LC1LF_1LD0LB_0RE1RD_---1RA_1LC1RF".
Definition tm' := TM_from_str "1RB0RE_1LC1RB_1LE0LD_1LC1LB_0RF1RE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3086.

Module TM3087.
Definition tm := TM_from_str "1RB0RB_1LC0RA_1LD0LB_0LE1LF_1RE1RC_0LB---".
Definition tm' := TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LA_1RE1RC_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3087.

Module TM3088.
Definition tm := TM_from_str "1LB0RD_1RC0LE_1RD0RB_1RA0RF_1LC1LB_0LB---".
Definition tm' := TM_from_str "1LB0RD_1RC0LE_1RD0RB_1RA1RF_1LC1LB_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3088.

Module TM3089.
Definition tm := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_0LE1RF_1LB---".
Definition tm' := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_1LB1RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3089.

Module TM3090.
Definition tm := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_0LE1RF_1LB---".
Definition tm' := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_1LB1RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3090.

Module TM3091.
Definition tm := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_0LE1RF_1LB---".
Definition tm' := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_0LE0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3091.

Module TM3092.
Definition tm := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_0LE1RF_1LB---".
Definition tm' := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_1LB0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3092.

Module TM3093.
Definition tm := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_0LE1RF_1LB---".
Definition tm' := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_0LE0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3093.

Module TM3094.
Definition tm := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_0LE1RF_1LB---".
Definition tm' := TM_from_str "1RB1RE_1LC0RD_1LD0LB_0RA1RB_1LB0RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3094.

Module TM3095.
Definition tm := TM_from_str "1RB0RD_1LC1RB_1RD0LB_0RB1RE_1RF0RA_---1LD".
Definition tm' := TM_from_str "1LB0RB_0RC1RE_1LD1RC_1RB0LC_1RF0RA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3095.

Module TM3096.
Definition tm := TM_from_str "1RB0RD_1LC1RB_1RD0LB_0RB1RE_1RF0RA_---0RA".
Definition tm' := TM_from_str "1LB0RB_0RC1RE_1LD1RC_1RB0LC_1RF0RA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3096.

Module TM3097.
Definition tm := TM_from_str "1RB0RD_1LC1RB_1RD0LB_1RF1RE_1RE0RA_---0LE".
Definition tm' := TM_from_str "1LB0RB_0RC1RF_---1RD_1LE1RD_1RB0LD_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3097.

Module TM3098.
Definition tm := TM_from_str "1RB0RD_1LC1RB_1RD0LB_0RF1RE_1RE0RA_---1RB".
Definition tm' := TM_from_str "1LB0RB_0RC1RF_---1RD_1LE1RD_1RB0LD_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3098.

Module TM3099.
Definition tm := TM_from_str "1LB1LF_1RC1RF_1LD0RB_---1LE_0LA1LD_1RB0LA".
Definition tm' := TM_from_str "1LB1LF_1RC1RF_1LD0RB_---1LE_1RA1LD_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3099.

Module TM3100.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1LD0RB_---1LE_0RA1LF_0LE0LC".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_0LD0RB_---1RA_0RA1LF_0LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3100.

Module TM3101.
Definition tm := TM_from_str "1LB---_1RC0RD_1LD0RB_0RA0LE_1LF1RA_0LD0LF".
Definition tm' := TM_from_str "1LB---_1RC0RD_1LD0RB_0RA0LE_1LF1LF_0LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3101.

Module TM3102.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LE_1RC1RF_0LA---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LE_1RC0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3102.

Module TM3103.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LE_1RC1RF_0LA---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LE_1LC0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3103.

Module TM3104.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LE_1RC1RF_0LA---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3104.

Module TM3105.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LE_1RC1RF_0LA---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3105.

Module TM3106.
Definition tm := TM_from_str "1RB---_1LC0LB_1RD0LB_0RE0LE_1RB0RF_1RC0RA".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3106.

Module TM3107.
Definition tm := TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RE0LD_1RA1RF_1RA---".
Definition tm' := TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RE0LD_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3107.

Module TM3108.
Definition tm := TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RE0LD_1RA1RF_1LA---".
Definition tm' := TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RE0LD_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3108.

Module TM3109.
Definition tm := TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RE0LD_1RA0RF_0LD---".
Definition tm' := TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RE0LD_0LE1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3109.

Module TM3110.
Definition tm := TM_from_str "1LB1LE_1RC1RD_1LD0RB_1LE0LC_1LF0RA_1LA---".
Definition tm' := TM_from_str "1LB1LE_1RC1RD_1LD0RB_1LE0LC_1LF1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3110.

Module TM3111.
Definition tm := TM_from_str "1LB1LE_1RC1RD_1LD0RB_1LE0LC_1RA1LF_1LA---".
Definition tm' := TM_from_str "1LB1LE_1RC1RD_1LD0RB_1LE0LC_1LF1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3111.

Module TM3112.
Definition tm := TM_from_str "1RB0RF_1LC0LE_1RD0LB_0RE0RC_0LA0RA_0LC---".
Definition tm' := TM_from_str "1RB1RF_1LC0LE_1RD0LB_0RE0RC_0LA0RA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3112.

Module TM3113.
Definition tm := TM_from_str "1RB1RE_1LC0LF_1RD0LB_0LA0RC_0RF---_0LA0RA".
Definition tm' := TM_from_str "1RB1RF_1LC0LE_1RD0LB_0RE0RC_0LA0RA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3113.

Module TM3114.
Definition tm := TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RA0LA_0LE0RF_1RC---".
Definition tm' := TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RA0LE_0LE0RF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3114.

Module TM3115.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0LE0LA_1RC1RF_0RA---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3115.

Module TM3116.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0LE0LA_1RC1RF_0RA---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3116.

Module TM3117.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1RD---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3117.

Module TM3118.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_1LC---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3118.

Module TM3119.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3119.

Module TM3120.
Definition tm := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC1RF_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3120.

Module TM3121.
Definition tm := TM_from_str "1RB1LA_1LC1LD_1RE1RA_1RF0LB_---0RC_0LC1RD".
Definition tm' := TM_from_str "1RB1RE_1LC1LE_1RF1RD_1RB1LD_1RA0LB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3121.

Module TM3122.
Definition tm := TM_from_str "1LB1RA_1RC0LD_1RE1LA_1LC1LD_---0RF_1RE0RA".
Definition tm' := TM_from_str "1LB1RA_1RA0LC_1LD1LC_1RE1LA_---0RF_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3122.

Module TM3123.
Definition tm := TM_from_str "1LB1RB_1RC0LB_1RD1LA_0RE1RF_1LA0RA_---1RC".
Definition tm' := TM_from_str "1LB1RB_1RC0LB_1RD0LB_0RE1RF_1LA0RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3123.

Module TM3124.
Definition tm := TM_from_str "1LB1RB_1RC0LB_1RD1LA_0RE1RF_1LA0RA_---0LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LB_1RD0LB_0RE1RF_1LA0RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3124.

Module TM3125.
Definition tm := TM_from_str "1RB0RC_1LC0RF_0LD1RA_1LE---_0LA1LF_1RC1LE".
Definition tm' := TM_from_str "1RB0RC_0RC0RF_0LD1RA_1LE---_0LA1LF_1RC1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3125.

Module TM3126.
Definition tm := TM_from_str "1RB1RC_1LC0RD_1RD1RA_1LE0RB_0LE0LF_---0LA".
Definition tm' := TM_from_str "1RB1RC_1LC0RD_1RD1RC_1LE0RB_0LE0LF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3126.

Module TM3127.
Definition tm := TM_from_str "1LB0RD_1RC1LC_---1LA_1RF1LE_0LD0LF_0RA1RA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3127.

Module TM3128.
Definition tm := TM_from_str "1LB0RD_1RC1LC_---1LA_1RF1LE_0LD0RC_0RA1RA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3128.

Module TM3129.
Definition tm := TM_from_str "1LB0RD_1RC1LC_---1LA_1RF1LE_0LD1LB_0RA1RA".
Definition tm' := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LC0RF_0RA1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3129.

Module TM3130.
Definition tm := TM_from_str "1RB0RD_1LC1RA_0RA1RA_1LE---_0LE0LF_0RC0RF".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3130.

Module TM3131.
Definition tm := TM_from_str "1RB0RD_1LC---_1RC1RA_1LD0LE_0LF0LE_0RA0RC".
Definition tm' := TM_from_str "1RB0RC_0RC---_1LC0LD_0LE0LD_0RA0RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3131.

Module TM3132.
Definition tm := TM_from_str "1RB0RD_1LC---_0LE1RA_1LC1RD_1RF0LF_0RC0LC".
Definition tm' := TM_from_str "1RB0RC_0LC---_1LD1RC_0LE1RA_1RF0LF_0RD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3132.

Module TM3133.
Definition tm := TM_from_str "1LB1RD_1RC0LF_0RB1LA_1LE0RD_0LC---_1RE1LD".
Definition tm' := TM_from_str "1LB1RC_1RC0LF_1LD0RC_1LE---_0RA0RB_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3133.

Module TM3134.
Definition tm := TM_from_str "1LB1RD_1RC0LF_0RB1LA_1LE0RD_0LC---_1LA1LD".
Definition tm' := TM_from_str "1LB1RC_1RC0LF_1LD0RC_1LE---_0RA0RB_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3134.

Module TM3135.
Definition tm := TM_from_str "1RB0LD_1LC0RA_---1LA_1RA1LE_0RA0LF_1RF1LB".
Definition tm' := TM_from_str "1RB0LD_1LC0RA_---1LA_1RA1LE_1RF0LF_1RF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3135.

Module TM3136.
Definition tm := TM_from_str "1RB0LD_1LC0RA_---1LA_1RA1LE_0RA0LF_1RF1LB".
Definition tm' := TM_from_str "1RB0LD_1LC0RA_---1LA_1RA1LE_1RF0LF_1RE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3136.

Module TM3137.
Definition tm := TM_from_str "1RB0LD_1LC0RA_---1LA_1RA1LE_0RA0LF_1RE1LB".
Definition tm' := TM_from_str "1RB0LD_1LC0RA_---1LA_1RA1LE_1RF0LF_1RF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3137.

Module TM3138.
Definition tm := TM_from_str "1RB0LD_1LC1RA_0RB1LA_0LE1RC_---1LF_1RF1LC".
Definition tm' := TM_from_str "1RB0LF_1LC1RA_0RB0RD_---1LE_1LA1LC_0LD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3138.

Module TM3139.
Definition tm := TM_from_str "1RB0LD_1LC1RA_0RB1LA_0LE1RC_---1LF_1LA1LC".
Definition tm' := TM_from_str "1RB0LF_1LC1RA_0RB0RD_---1LE_1LA1LC_0LD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3139.

Module TM3140.
Definition tm := TM_from_str "1LB0LE_1RC0RB_0RD1RA_1LE0LF_0LA1LD_1LD---".
Definition tm' := TM_from_str "1LB0LE_1RC0RB_0RD1RA_1LE1LF_0LA1LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3140.

Module TM3141.
Definition tm := TM_from_str "1RB0LF_1LC0LB_0LD1LA_1LE0RE_1RD0RA_0RB---".
Definition tm' := TM_from_str "1RB1LF_1LC0LB_0LD1LA_1LE0RE_1RD0RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3141.

Module TM3142.
Definition tm := TM_from_str "1RB1LD_1LC0LB_0RA1LA_0LE---_1LF0RF_1RE0RA".
Definition tm' := TM_from_str "1RB1LF_1LC0LB_0LD1LA_1LE0RE_1RD0RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3142.

Module TM3143.
Definition tm := TM_from_str "1RB1LB_1LC0RB_0LD1LA_1RA0LE_1LF0LD_0RA---".
Definition tm' := TM_from_str "1RB1LB_1LC0RB_0LD1LA_1RA0LE_1LF0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3143.

Module TM3144.
Definition tm := TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_0LD---".
Definition tm' := TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0LE1RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3144.

Module TM3145.
Definition tm := TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0RA1RF_0RA---".
Definition tm' := TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0LE1RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3145.

Module TM3146.
Definition tm := TM_from_str "1RB---_1LC0LD_1LE1LA_1RF1LB_1LD0LD_0RB0RF".
Definition tm' := TM_from_str "1RB---_1LC0LD_1LE1LA_1RF1LB_1LD1RD_0RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3146.

Module TM3147.
Definition tm := TM_from_str "1RB1LA_1LC0LD_1RE1LA_1RF0LB_0RA0RD_0RE---".
Definition tm' := TM_from_str "1RB1LA_1LC0LD_1RE1RA_1RF0LB_0RA0RD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3147.

Module TM3148.
Definition tm := TM_from_str "1LB0RA_1RC0LD_0RA1RA_---1LE_1LF1RB_0LC0RC".
Definition tm' := TM_from_str "1LB1RC_1RA0LD_1LB0RC_---1LE_1LF1RB_1LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3148.

Module TM3149.
Definition tm := TM_from_str "1RB1LF_1LC0RD_---1LA_1LE0RE_1LA1RA_1LB0LD".
Definition tm' := TM_from_str "1RB1LF_0LC0RD_---0RD_1LE0RE_1LA1RA_1LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3149.

Module TM3150.
Definition tm := TM_from_str "1RB0RE_1LC0RD_0LF1LA_1RA1RD_1LA0LB_---1RB".
Definition tm' := TM_from_str "1RB0RE_1LC0RD_1LF1LA_1RA1RD_1LA0LB_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3150.

Module TM3151.
Definition tm := TM_from_str "1LB0RB_1RC1LD_---1RA_0LB1LE_1RC1LF_0RD0LA".
Definition tm' := TM_from_str "1LB0RB_1RC1LD_---1RA_0LB1LE_0RE1LF_1RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3151.

Module TM3152.
Definition tm := TM_from_str "1LB0RB_1RC1LD_---1RA_0LB1LE_1RC1LF_1RC0LA".
Definition tm' := TM_from_str "1LB0RB_1RC1LD_---1RA_0LB1LE_0RE1LF_1RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3152.

Module TM3153.
Definition tm := TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LA0LC_1LA0LF_---1LE".
Definition tm' := TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LA0LC_1LA1LF_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3153.

Module TM3154.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1LD0LA_1RA0RD_1LF0LE_0LA---".
Definition tm' := TM_from_str "1LB1RB_1RC0LE_1LD1RC_1RA0RD_1LF0LE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3154.

Module TM3155.
Definition tm := TM_from_str "1RB1LC_1LC1RA_0LD0RA_0RA0LE_---0LF_0RC0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_0LD0RA_0RA0LE_---0LF_0RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3155.

Module TM3156.
Definition tm := TM_from_str "1LB0LD_1RC1RD_1RF0LA_1RE1LA_0RB1RE_1LA---".
Definition tm' := TM_from_str "1LB---_1RC1RE_1RA0LD_1LB0LE_1RF1LD_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3156.

Module TM3157.
Definition tm := TM_from_str "1LB0LD_1RC1RD_1RF0LA_1RE1LA_0RB0LB_1LA---".
Definition tm' := TM_from_str "1LB---_1RC1RE_1RA0LD_1LB0LE_1RF1LD_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3157.

Module TM3158.
Definition tm := TM_from_str "1RB1RD_1LC1RB_0LF0RA_1LE0RA_---0LB_1LA1LD".
Definition tm' := TM_from_str "1RB1RE_1LC1RB_0LD1RD_1LA1LE_1LF0RA_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3158.

Module TM3159.
Definition tm := TM_from_str "1LB0RD_1LC0LB_1LD0LF_1RA0RE_0RC1RD_0LB---".
Definition tm' := TM_from_str "1LB0RD_1LC0LB_1LD1LF_1RA0RE_0RC1RD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3159.

Module TM3160.
Definition tm := TM_from_str "1RB1LC_1RC0RF_1RD0LC_1LA1RE_0RC0RA_---1RB".
Definition tm' := TM_from_str "1RB1LC_1RC1RF_1RD0LC_1LA1RE_0RC0RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3160.

Module TM3161.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD0RD_1LB0RA_1RC0LF_0LC0LF".
Definition tm' := TM_from_str "1RB---_1RC0LE_1RD0RD_1LB0RA_1LF1RF_0LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3161.

Module TM3162.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD0RD_1LB0RA_1LF0LE_0LB1RC".
Definition tm' := TM_from_str "1RB---_1RC0LE_1RD0RD_1LB0RA_1LF1RF_0LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3162.

Module TM3163.
Definition tm := TM_from_str "1RB---_1RC0LE_1RD0LD_1LB0RA_0LF1LB_1RA0LF".
Definition tm' := TM_from_str "1RB---_1RC1LE_1RD0LD_1LB0RA_1RF0RC_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3163.

Module TM3164.
Definition tm := TM_from_str "1RB0RB_1RC0LD_1RD0RA_1LB1RE_0RF---_0RB1RD".
Definition tm' := TM_from_str "1RB0LE_1RC0LD_1RD0RA_1LB1RE_0RF---_0RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3164.

Module TM3165.
Definition tm := TM_from_str "1LB0RF_1LC0RD_1LD0LC_1RB0RE_0RA0LB_1RB---".
Definition tm' := TM_from_str "1LB1RF_1LC0RD_1LD0LC_1RB0RE_0RA0LB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3165.

Module TM3166.
Definition tm := TM_from_str "1LB1RA_1LC1LE_1LD0RA_1RC1LD_0LF0LD_---1RA".
Definition tm' := TM_from_str "1LB1RA_1LC1LE_1LD0RA_1RC1LD_1LF0LD_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3166.

Module TM3167.
Definition tm := TM_from_str "1RB0RC_1RC1RA_1RD1LC_1LD0LE_---1LF_1RB1LA".
Definition tm' := TM_from_str "1RB0RC_1RC1RA_1RD1LC_1LD0LE_---1LF_0RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3167.

Module TM3168.
Definition tm := TM_from_str "1LB0LE_1LC---_1LD1LC_0RE1LE_0LA1RF_0RE0RF".
Definition tm' := TM_from_str "1LB0LE_1RC---_1LD1LC_0RE1LE_0LA1RF_0RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3168.

Module TM3169.
Definition tm := TM_from_str "1RB0LF_1RC0RC_1RD1RC_0LE1RB_---1LF_0LA1LD".
Definition tm' := TM_from_str "1RB0LF_1LC0RC_1RD1RC_0LE1RB_---1LF_0LA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3169.

Module TM3170.
Definition tm := TM_from_str "1LB1LF_1LC0RA_1LD0LF_0RE---_0RF1RE_1LA0RC".
Definition tm' := TM_from_str "1LB1LF_1LC1LA_1LD0LF_0RE---_0RF1RE_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3170.

Module TM3171.
Definition tm := TM_from_str "1LB0LD_1LC1LD_1LD0LF_0RE1LA_1RC1RE_---0RE".
Definition tm' := TM_from_str "1LB0LD_1LC1LD_1LD1LF_0RE1LA_1RC1RE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3171.

Module TM3172.
Definition tm := TM_from_str "1RB1LC_1RC0LA_1RD1RF_0LE0RA_0LB1LE_---0LE".
Definition tm' := TM_from_str "1RB1LC_1RC0LA_1RD1RE_1LC0RA_---0LF_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3172.

Module TM3173.
Definition tm := TM_from_str "1RB1LC_1RC0LA_1RD0RF_0LE0RA_0LB1LE_---0LC".
Definition tm' := TM_from_str "1RB1LC_1RC0LA_1RD1RE_1LC0RA_---0LF_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3173.

Module TM3174.
Definition tm := TM_from_str "1LB0RF_1LC0LD_1LD0RB_0LE---_1RF0RA_0RA1RF".
Definition tm' := TM_from_str "1LB0RF_0LC1LD_1RA0LE_0LE---_1RF0RA_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3174.

Module TM3175.
Definition tm := TM_from_str "1LB1RE_1LC---_1LD1RD_1RE1LA_0LD0RF_0RE0LF".
Definition tm' := TM_from_str "1LB1RE_1LC---_1LD1RE_1RE1LA_0LD0RF_0RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3175.

Module TM3176.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1LC0RF_0LD0RF".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_1LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3176.

Module TM3177.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_0LD0RF".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_1LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3177.

Module TM3178.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_0LA0LF_0RD0LF".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_0LA0LF_1RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3178.

Module TM3179.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD0RD_1LE1RA_0LA0LF_1RE0LE".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3179.

Module TM3180.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LC0LF_0RD0LE".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LC0LF_1RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3180.

Module TM3181.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_0RD0LE".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3181.

Module TM3182.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD0RD_1LE1RA_0LA0LF_0RD0LE".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3182.

Module TM3183.
Definition tm := TM_from_str "1LB0LE_1LC0LA_1LD1LC_1RE1RB_---0RF_1RA1LD".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_1LD1LC_1RE1RB_---0RF_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3183.

Module TM3184.
Definition tm := TM_from_str "1LB1RE_1LC---_1LD1RE_1RE1LA_0LD0RF_0RE0LD".
Definition tm' := TM_from_str "1LB1RE_1LC---_1LD1RE_1RE1LA_0LD0RF_0RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3184.

Module TM3185.
Definition tm := TM_from_str "1LB1RE_1LC---_1LD1RD_1RE1LA_0LD0RF_0RE0LD".
Definition tm' := TM_from_str "1LB1RE_1LC---_1LD1RE_1RE1LA_0LD0RF_0RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3185.

Module TM3186.
Definition tm := TM_from_str "1RB0LB_1RC1RD_1RD0RA_1LE0RA_---0LF_0LE0LA".
Definition tm' := TM_from_str "1RB0LB_1RC1RD_1RD1LB_1LE0RA_---0LF_0LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3186.

Module TM3187.
Definition tm := TM_from_str "1RB1LF_1RC0RB_1RD1LE_1LE---_1LA1RE_1LD0LA".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_1RD1RE_1LE---_1LA1RE_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3187.

Module TM3188.
Definition tm := TM_from_str "1LB0RD_1LC0LF_1LD1LC_1RE0LC_1RA1RE_---0LA".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1LD1LC_1RE0LC_1RA1RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3188.

Module TM3189.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1LF0RE_1RF1RC".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_1LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3189.

Module TM3190.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1LF0RE_0RA1RC".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_1LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3190.

Module TM3191.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RF0RE_1RC1RF".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RF0RE_1LC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3191.

Module TM3192.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1LC0LA".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3192.

Module TM3193.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1RA1LC".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3193.

Module TM3194.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RF0RE_0LA1RC".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RF0RE_0LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3194.

Module TM3195.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_0LF0RE_1RE1RB".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_1LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3195.

Module TM3196.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_0LF0RE_1RB0RE".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_1LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3196.

Module TM3197.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_0LF0RE_1RB1RB".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_1LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3197.

Module TM3198.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD0LD_1RE1LA_0RF0RE_1LF0LD".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RD_1RE1LA_0RF0RE_1LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3198.

Module TM3199.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_0LF0LE_1RF0RD".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD0LF_1LE1RA_0LF0LE_1RF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3199.

Module TM3200.
Definition tm := TM_from_str "1RB---_1RC0RD_1RD0LF_1LE1RF_1LC0LE_1RA0RD".
Definition tm' := TM_from_str "1RB---_1RC1LD_1RD0LF_1LE1RF_1LC0LE_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3200.

Module TM3201.
Definition tm := TM_from_str "1LB0LD_1LC0LF_1LD1RC_1RE1LA_1RB0RE_---1RE".
Definition tm' := TM_from_str "1LB0LD_1LC1LF_1LD1RC_1RE1LA_1RB0RE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3201.

Module TM3202.
Definition tm := TM_from_str "1RB0RC_1RC0RF_1RD0LC_1LE1RB_1LA0LE_0RB---".
Definition tm' := TM_from_str "1RB0LE_1RC0RF_1RD0LC_1LA1RB_1LA0LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3202.

Module TM3203.
Definition tm := TM_from_str "1LB0LC_1LC1LB_1LD1LA_1RE1RF_0RA1RD_---1RA".
Definition tm' := TM_from_str "1LB0LC_1LC0RC_1LD1LA_1RE1RF_0RA1RD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3203.

Module TM3204.
Definition tm := TM_from_str "1LB0RA_1LC1LF_1LD0LA_1RE0LC_1LA0RD_1LC---".
Definition tm' := TM_from_str "1LB0RA_0RB1LC_1LD---_1LE0LA_1RF0LD_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3204.

Module TM3205.
Definition tm := TM_from_str "1LB0RA_1LC1LF_1LD0LA_1RE0LC_1LA0RD_1RC---".
Definition tm' := TM_from_str "1LB0RA_0RB1LC_1LD---_1LE0LA_1RF0LD_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3205.

Module TM3206.
Definition tm := TM_from_str "1LB0RA_1LC0LF_1LD0LA_1RE0LC_1LA0RD_0RA---".
Definition tm' := TM_from_str "1LB0RA_0RB1LC_1LD---_1LE0LA_1RF0LD_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3206.

Module TM3207.
Definition tm := TM_from_str "1LB1RA_1LC1LF_1LD0LB_1RE0LC_1RA0RD_---1LD".
Definition tm' := TM_from_str "1LB1RA_1LC1LF_1LD0LB_1RE0LC_1LA0RD_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3207.

Module TM3208.
Definition tm := TM_from_str "1LB1RA_1LC0LF_1LD0LB_1RE0LC_1RA0RD_---0RB".
Definition tm' := TM_from_str "1LB1RA_1LC1LF_1LD0LB_1RE0LC_1LA0RD_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3208.

Module TM3209.
Definition tm := TM_from_str "1LB0RF_1LC0RA_1LD0LB_1RE0LC_0RA0RD_0LC---".
Definition tm' := TM_from_str "1LB1RF_1LC0RA_1LD0LB_1RE0LC_0RA0RD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3209.

Module TM3210.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1RD0LC_1LE1RA_1RD1LC_---0RD".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_1RD0LC_1LE1RA_0RE1LC_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3210.

Module TM3211.
Definition tm := TM_from_str "1LB0LD_1LC1LF_1LD1RC_1RE1LA_1LC1RB_---0RE".
Definition tm' := TM_from_str "1LB0LD_1LC1LF_1LD1RC_1RE1LA_0LE1RB_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3211.

Module TM3212.
Definition tm := TM_from_str "1LB0LD_1LC1LF_1LD1RC_1RE1LA_1RC1RB_---0RE".
Definition tm' := TM_from_str "1LB0LD_1LC1LF_1LD1RC_1RE1LA_0LE1RB_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3212.

Module TM3213.
Definition tm := TM_from_str "1RB1RF_1RC0LA_1RD---_1LE0RC_0LE1LA_0RF0RD".
Definition tm' := TM_from_str "1RB1RF_1RC0RF_1RD---_1LE0RC_0LE1LA_0RF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3213.

Module TM3214.
Definition tm := TM_from_str "1RB0LE_1RC0RA_1RD1RA_1LE1RF_1LB1LA_1RA---".
Definition tm' := TM_from_str "1RB0LE_1RC0RA_1RD0LD_1LE1RF_1LB1LA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3214.

Module TM3215.
Definition tm := TM_from_str "1RB0LE_1RC0RA_1RD1RA_1LE0RF_1LB1LA_1LB---".
Definition tm' := TM_from_str "1RB0LE_1RC0RA_1RD0LD_1LE1RF_1LB1LA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3215.

Module TM3216.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1LD0RE_1RE1LC_0RF1RA_1LD---".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1LD0RE_1RE1LC_1RF1RA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3216.

Module TM3217.
Definition tm := TM_from_str "1RB1LF_1RC0RB_1RD0RF_1LE---_1LA0LA_1LD0LA".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_1RD0RF_1LE---_1LA1RA_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3217.

Module TM3218.
Definition tm := TM_from_str "1RB1LA_1RC1RF_1RD1RC_1LE0RD_0LE0LA_---0RC".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_1RD1RC_1LE0RD_0LE0LA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3218.

Module TM3219.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1RD1RD_1RE---_1RF1RC_1LA1LB".
Definition tm' := TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE---_1RF1RC_1LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3219.

Module TM3220.
Definition tm := TM_from_str "1LB0RF_1LC0LE_1LD---_1LE0LE_1RF1LB_0RB0RA".
Definition tm' := TM_from_str "1LB0RF_1LC0LE_1LD---_1LE1RE_1RF1LB_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3220.

Module TM3221.
Definition tm := TM_from_str "1LB1RA_1LC0RF_1LD0LA_1LE0RD_0RF---_1RA1RB".
Definition tm' := TM_from_str "1LB1RA_1LC0RF_1LD0LA_0LE0RD_1RA---_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3221.

Module TM3222.
Definition tm := TM_from_str "1LB1RA_1LC0RF_1LD0LA_1LE0RD_1RC---_1RA1RB".
Definition tm' := TM_from_str "1LB1RA_1LC0RF_1LD0LA_0LE0RD_1RA---_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3222.

Module TM3223.
Definition tm := TM_from_str "1RB0LA_1RC1LB_1RD1LA_1RE1RF_1LB---_0RE0RD".
Definition tm' := TM_from_str "1RB0LA_1RC1LB_1RD1LA_0RE1RF_1LA---_1RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3223.

Module TM3224.
Definition tm := TM_from_str "1LB1RE_1LC0LB_1LD0LE_1LE---_1RA0RF_1RE1RF".
Definition tm' := TM_from_str "1LB0LF_1LC0LB_1LD0LE_1LE---_1RA0RF_1RE1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3224.

Module TM3225.
Definition tm := TM_from_str "1RB1LE_1RC0RC_1RD0RB_1RE0RF_1LA0LE_---1LB".
Definition tm' := TM_from_str "1RB1LE_1RC0RC_1RD0RB_1RE1RF_1LA0LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3225.

Module TM3226.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LF0LA_0RE0LC_0RA---".
Definition tm' := TM_from_str "1LB0LE_1RC---_0RC0LD_1LA0RE_1RF1LC_1RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3226.

Module TM3227.
Definition tm := TM_from_str "1LB1RE_1LC0LF_1RD1LB_0LE0RA_0RA0LD_---0LE".
Definition tm' := TM_from_str "1LB1RE_1LC1LF_1RD1LB_0LE0RA_0RA0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3227.

Module TM3228.
Definition tm := TM_from_str "1LB1RE_1LC0LF_1RD1LB_0RB0RA_0RA0LD_---0LE".
Definition tm' := TM_from_str "1LB1RE_1LC0LF_1RD1LB_1RE0RA_0RA0LD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3228.

Module TM3229.
Definition tm := TM_from_str "1LB1RE_1LC0LF_1RD1LB_0RA0RA_0RA0LD_---0LE".
Definition tm' := TM_from_str "1LB1RD_0LC0LF_1RD0RE_0RA1LC_1LA0LD_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3229.

Module TM3230.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RD1RF_1RE0RA_1RF---_1RA1LF".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RD1LF_1RE0RA_1RF---_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3230.

Module TM3231.
Definition tm := TM_from_str "1LB0RD_1LC0LE_1RD0LA_1RA0RA_1LB1LF_1LC---".
Definition tm' := TM_from_str "1LB1LC_0RA0LA_1LD---_1RE0LF_1RF0RF_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3231.

Module TM3232.
Definition tm := TM_from_str "1LB0RD_1LC0LE_1RD0LA_1RA0RA_1LB0LF_0RE---".
Definition tm' := TM_from_str "1LB1LC_0RA0LA_1LD---_1RE0LF_1RF0RF_1LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3232.

Module TM3233.
Definition tm := TM_from_str "1RB1LA_1RC1RE_1LD1RC_1RB0LA_1RF0RC_---1RD".
Definition tm' := TM_from_str "1RB0LD_1LC1RE_1LA1RC_1RB1LD_1RF0RC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3233.

Module TM3234.
Definition tm := TM_from_str "1RB1LA_1RC0RE_1LD0RF_1LD0LA_1LD1RE_---1RB".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD0RF_0LE0LA_1LD1RE_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3234.

Module TM3235.
Definition tm := TM_from_str "1LB1RE_1LC0LB_1RD0RD_0RA0LA_1RD1RF_0RE---".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_1RD1LB_1RE1RF_0RA1RE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3235.

Module TM3236.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD1RC_1LD1LA_0LF0LD_1RB---".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_1LD1RC_1LD1LA_1LF0LD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3236.

Module TM3237.
Definition tm := TM_from_str "1RB0RE_1RC0RA_1LD---_1LF1LA_1RA0LD_0RF0LB".
Definition tm' := TM_from_str "1RB0RF_0RC0RA_1LD1LE_1RC0LB_---1LA_1RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3237.

Module TM3238.
Definition tm := TM_from_str "1RB0RE_1RC0RD_1LD1LF_0LE1LA_0RA0LC_---1RD".
Definition tm' := TM_from_str "1RB0RE_1RC0RD_1LD1LF_0LE1LA_0RA0LC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3238.

Module TM3239.
Definition tm := TM_from_str "1RB0RE_1RC0RD_1LD0LF_0LE1LA_0RA0LC_---1LD".
Definition tm' := TM_from_str "1RB0RE_1RC0RD_1LD1LF_0LE1LA_0RA0LC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3239.

Module TM3240.
Definition tm := TM_from_str "1RB0LE_1RC0RC_1LD1RC_1LF1LA_1RB1LE_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_1RB0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3240.

Module TM3241.
Definition tm := TM_from_str "1RB0LE_1RC0RC_1LD1RC_1LF1LA_1RB1LE_---0LC".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_1RB0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3241.

Module TM3242.
Definition tm := TM_from_str "1RB0LE_1RC0RD_1LD---_1RF1LA_0LB0LA_1LA0RB".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1LD---_1LA0RB_0LB0LA_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3242.

Module TM3243.
Definition tm := TM_from_str "1LB0RD_1LC1LA_1RD0LA_0RE1RA_1RB0RF_---0LC".
Definition tm' := TM_from_str "1LB0RD_1LC1LA_1RD0LA_0RE1RA_1RB1RF_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3243.

Module TM3244.
Definition tm := TM_from_str "1RB1RC_1RC0RD_1LD1LE_0LF1LA_---0RF_0RA0LC".
Definition tm' := TM_from_str "1RB0RE_1RC0RD_1LD1LF_0LE1LA_0RA0LC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3244.

Module TM3245.
Definition tm := TM_from_str "1RB1RC_1RC0RD_1LD0LE_0LF1LA_---1LD_0RA0LC".
Definition tm' := TM_from_str "1RB0RE_1RC0RD_1LD1LF_0LE1LA_0RA0LC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3245.

Module TM3246.
Definition tm := TM_from_str "1RB0LA_1RC1RB_1LD0RE_---1LA_0RB0RF_1RC1RD".
Definition tm' := TM_from_str "1RB0LA_1RC1RB_1LD0RE_---1LA_0RB0RF_0LE1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3246.

Module TM3247.
Definition tm := TM_from_str "1RB1LE_1RC---_1LD0RC_1LF1RA_1LC0LA_0LB0LA".
Definition tm' := TM_from_str "1RB1LE_1RC---_1LD0RC_1LF0LA_1LC0LA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3247.

Module TM3248.
Definition tm := TM_from_str "1RB0RA_1RC0LD_1LD0RE_1LB0LB_1RA0RF_1RA---".
Definition tm' := TM_from_str "1RB0RA_1RC0LD_1LD0RE_1LB0LB_1RA1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3248.

Module TM3249.
Definition tm := TM_from_str "1LB0LE_1LC1RE_1RD0LF_---1RB_1RB0RC_1LA1LF".
Definition tm' := TM_from_str "1LB0LE_1LC1RE_1RD0LF_---0LB_1RB0RC_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3249.

Module TM3250.
Definition tm := TM_from_str "1RB0RE_1RC0LD_1LD0RA_0LE1LB_0RF0LC_1LA---".
Definition tm' := TM_from_str "1RB0RE_1RC0LD_1LD0RA_0LE1LB_1RF0LC_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3250.

Module TM3251.
Definition tm := TM_from_str "1LB0LF_1LC0RB_1RD1LE_1LC1RB_1LA1RE_---0LC".
Definition tm' := TM_from_str "1LB0LF_1LC0RB_1RD1LE_0LD1RB_1LA1RE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3251.

Module TM3252.
Definition tm := TM_from_str "1LB1RA_1LC0RB_1RD0LD_1LE1RB_1LA0LF_---0LD".
Definition tm' := TM_from_str "1LB1RA_1LC0RB_1RD0LE_---1RB_1LF1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3252.

Module TM3253.
Definition tm := TM_from_str "1RB1RE_1RC0LA_1LD0RB_0LA1LB_1LF1LD_---0LE".
Definition tm' := TM_from_str "1RB1RE_1RC0LA_1LD0RB_1RD1LB_1LF1LD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3253.

Module TM3254.
Definition tm := TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD---".
Definition tm' := TM_from_str "1LB1RF_0RC---_0LE1RD_1RE1LF_1LF0RA_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3254.

Module TM3255.
Definition tm := TM_from_str "1RB---_1RC0RD_1LD1RE_0LF0LC_0LE0RA_0RB0LE".
Definition tm' := TM_from_str "1RB---_1RC0RD_1LD1RE_0LF0LC_0LE0RA_0RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3255.

Module TM3256.
Definition tm := TM_from_str "1RB1RC_1RC0RD_1LD0RE_1RF0LC_1LC1RA_---0RA".
Definition tm' := TM_from_str "1RB1RD_1LC0RE_1LD1RA_1LE0RC_1RF0LD_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3256.

Module TM3257.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD0LE_1RF0LC_0RF1LD_1LB0RA".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0LE_1RF0LC_0RF1LD_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3257.

Module TM3258.
Definition tm := TM_from_str "1RB0RE_1RC1RE_1LD0LD_0RB0LC_1RA0RF_1RA---".
Definition tm' := TM_from_str "1RB0RE_1RC1RE_1LD0LD_0RB0LC_1RA1RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3258.

Module TM3259.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0RF0LC_0LC0RA".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0RF0LE_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3259.

Module TM3260.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0RF0LC_1LB0RA".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0RF0LE_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3260.

Module TM3261.
Definition tm := TM_from_str "1LB0LF_1LC0LA_1RD0LB_1LE0RC_1LA1RE_---0RA".
Definition tm' := TM_from_str "1LB1LF_1LC0LA_1RD0LB_1LE0RC_1LA1RE_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3261.

Module TM3262.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD0RB_1RE0LC_1RF0LE_1RB1RA".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0RB_1RE0LC_1RF0LE_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3262.

Module TM3263.
Definition tm := TM_from_str "1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_1LB---".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0RB_1RE0LC_1RF0LE_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3263.

Module TM3264.
Definition tm := TM_from_str "1RB0RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0LE---".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0RB_1RE0LC_1RF0LE_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3264.

Module TM3265.
Definition tm := TM_from_str "1LB1RE_1LC0LF_1RD0LB_1LE0RC_1RA0LD_---0RA".
Definition tm' := TM_from_str "1LB1RE_1LC1LF_1RD0LB_1LE0RC_1RA0LD_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3265.

Module TM3266.
Definition tm := TM_from_str "1LB1LF_1LC0LA_1RD0LB_1RE0RC_1LA1RE_---1LC".
Definition tm' := TM_from_str "1LB1LF_1LC0LA_1RD0LB_1LE0RC_1LA1RE_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3266.

Module TM3267.
Definition tm := TM_from_str "1LB0LF_1LC0LA_1RD0LB_1RE0RC_1LA1RE_---0RA".
Definition tm' := TM_from_str "1LB1LF_1LC0LA_1RD0LB_1LE0RC_1LA1RE_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3267.

Module TM3268.
Definition tm := TM_from_str "1RB0LF_1RC0RE_1LD0RB_1LE0LC_0LA0LD_0RD---".
Definition tm' := TM_from_str "1RB1LF_1RC0RE_1LD0RB_1LE0LC_0LA0LD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3268.

Module TM3269.
Definition tm := TM_from_str "1LB0RE_1LC0LA_1RD0LB_0RE0RC_1LA0RF_0LB---".
Definition tm' := TM_from_str "1LB0RE_1LC0LA_1RD0LB_0RE0RC_1LA1RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3269.

Module TM3270.
Definition tm := TM_from_str "1RB0RA_1RC1RF_1LD0RB_0LE0LC_0LA0LC_0LA---".
Definition tm' := TM_from_str "1RB---_1RC0RA_1LD0RB_0LE0LC_0LF0LC_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3270.

Module TM3271.
Definition tm := TM_from_str "1RB0RA_1RC1RE_1LD0RB_0LE0LC_0LA0LF_1LD---".
Definition tm' := TM_from_str "1RB0RA_1RC1RE_1LD0RB_0LE0LC_0LA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3271.

Module TM3272.
Definition tm := TM_from_str "1RB0RA_1RC0RA_1LD0RB_0LE0LC_0LA0LF_1LD---".
Definition tm' := TM_from_str "1RB0RA_1RC0RA_1LD0RB_0LE0LC_0LA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3272.

Module TM3273.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA1RE_1LB---".
Definition tm' := TM_from_str "1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3273.

Module TM3274.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD0RB_1LB0LC_1RF0LD_1RB1RA".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0RB_1LB0LC_1RF0LD_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3274.

Module TM3275.
Definition tm := TM_from_str "1RB0RF_1RC0RE_1LD0RB_1LB0LC_1RA0LD_0LE---".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0RB_1LB0LC_1RF0LD_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3275.

Module TM3276.
Definition tm := TM_from_str "1RB0RD_1RC1RA_1LD1LA_0RE0LC_1RC1RF_0RB---".
Definition tm' := TM_from_str "1RB0RD_1RC1RA_1LD1LA_0RE0LC_0LF1RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3276.

Module TM3277.
Definition tm := TM_from_str "1LB0RE_1LC0LB_1RD0LA_0RA0RC_0RF---_1LC0LA".
Definition tm' := TM_from_str "1LB0RE_1LC0LB_1RD0LA_0RA0RC_1RF---_0RC1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3277.

Module TM3278.
Definition tm := TM_from_str "1RB0RD_1RC0LE_1LD0RB_1RF1LC_1LD1RA_---0RA".
Definition tm' := TM_from_str "1RB0RD_1RC1RB_1LD0RE_1RF1LC_1RC0LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3278.

Module TM3279.
Definition tm := TM_from_str "1LB0LD_1LC0LB_1RD1RA_0RE1RC_0RF---_0RA1LB".
Definition tm' := TM_from_str "1LB0LD_1LC0LB_1RD1RA_0RE1RC_0RF---_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3279.

Module TM3280.
Definition tm := TM_from_str "1RB0LF_1RC0RA_1LD1RE_1RF1RC_1RD---_1LA1LB".
Definition tm' := TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE---_1RF1RC_1LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3280.

Module TM3281.
Definition tm := TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF---_0LB0LC".
Definition tm' := TM_from_str "1LB1RF_0RC---_0LE1RD_1RE1LF_1LF0RA_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3281.

Module TM3282.
Definition tm := TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_0RF---_0LC1RB".
Definition tm' := TM_from_str "1LB1RF_0RC---_0LE1RD_1RE1LF_1LF0RA_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3282.

Module TM3283.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD0RA_1RE0LD_0RF0RB_0LC1RB".
Definition tm' := TM_from_str "1LB---_0RC0RD_0LE1RD_1RE0RE_1LF0RA_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3283.

Module TM3284.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_1LC1LB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3284.

Module TM3285.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RF_1RD1LE_1RB0RD_1LA0LC_0LF1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3285.

Module TM3286.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RF_1RD1LE_1RB0RD_1LA0LC_1LC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3286.

Module TM3287.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC0RF_1RD1LE_1RB0RD_1LA0LC_0LD1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3287.

Module TM3288.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC0RF_1RD1LE_1RB0RD_1LA0LC_1LF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3288.

Module TM3289.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC0RF_1RD1LE_1RB0RD_1LA0LC_0LD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3289.

Module TM3290.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LE_1RB0RD_1LA0LF_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3290.

Module TM3291.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LE_1RB0RD_1LA0RF_0LC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3291.

Module TM3292.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0RF1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0RF1LB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3292.

Module TM3293.
Definition tm := TM_from_str "1LB---_1LC1RE_1RD1LF_1RE0RD_0LE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3293.

Module TM3294.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0LE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3294.

Module TM3295.
Definition tm := TM_from_str "1LB---_1LC0RF_1RD1LF_1RE0RD_1LC1RE_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3295.

Module TM3296.
Definition tm := TM_from_str "1LB---_1LC0RF_1RD1LF_1RE0RD_1LC1LB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3296.

Module TM3297.
Definition tm := TM_from_str "1LB---_1LC0LC_1RD1LF_1RE0RD_0LC0RF_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RC_1RD1LF_1RE0RD_0LC0RF_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3297.

Module TM3298.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0LB1RE_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3298.

Module TM3299.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0LB1LB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3299.

Module TM3300.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_1LE0LD_1LA0LF_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_1LA0LF_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3300.

Module TM3301.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_1RA1RB_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_1RA1LB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3301.

Module TM3302.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0LA1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0LA1RB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3302.

Module TM3303.
Definition tm := TM_from_str "1RB0RE_1RC1RF_1LD1RA_0RE0LD_1LF1RC_0LA---".
Definition tm' := TM_from_str "1RB0RF_1RC1RE_1LD1RA_1RE0LD_0LA---_1LE1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3303.

Module TM3304.
Definition tm := TM_from_str "1RB1LE_1RC1LB_1LD0RF_0RE0LD_1LC1RE_---1RA".
Definition tm' := TM_from_str "1RB1RE_1RC1LB_1LD0RF_0RE0LD_1LC1RE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3304.

Module TM3305.
Definition tm := TM_from_str "1LB0RD_1LC0LF_1RD0LA_0LE0RD_0RC1RB_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE0RD_1RE0LA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3305.

Module TM3306.
Definition tm := TM_from_str "1LB0RC_1LC0LF_1RD0LA_0LE0RD_0RC1RB_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE0RD_1RE0LA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3306.

Module TM3307.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_0LE0RD_1RA1LF_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_1RB1RF_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3307.

Module TM3308.
Definition tm := TM_from_str "1LB---_1LC0LE_1RD0LA_0RE0RD_1LF1LC_0LB0LA".
Definition tm' := TM_from_str "1LB---_1LC0LE_1RD0LA_0RE0RD_1LF1LC_0LB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3308.

Module TM3309.
Definition tm := TM_from_str "1RB0RF_1RC0LC_1LD0RA_0LE0LD_0RF0LA_1LB---".
Definition tm' := TM_from_str "1RB1RF_1RC0LC_1LD0RA_0LE0LD_1RF0LA_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3309.

Module TM3310.
Definition tm := TM_from_str "1LB1RB_1LC1RB_1RD1LE_1RB0RD_1LF0LC_1LA---".
Definition tm' := TM_from_str "1LB0RE_1LC1RB_1RD1LE_1RB0RD_1LF0LC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3310.

Module TM3311.
Definition tm := TM_from_str "1LB1LA_1LC1RB_1RD1LE_1RB0RD_1LF0LC_0RA---".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3311.

Module TM3312.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LE_1RB0RD_0RF0LC_1LA1LF".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3312.

Module TM3313.
Definition tm := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_0RE0RE".
Definition tm' := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_1RF0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3313.

Module TM3314.
Definition tm := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_0RE0RB".
Definition tm' := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_1RF0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3314.

Module TM3315.
Definition tm := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_0LC0RE".
Definition tm' := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_1RC0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3315.

Module TM3316.
Definition tm := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_1RB0RE".
Definition tm' := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_1RF0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3316.

Module TM3317.
Definition tm := TM_from_str "1LB---_1LC0LF_1RD1LE_1RB0RD_1LA0LC_1LE1RD".
Definition tm' := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_1RE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3317.

Module TM3318.
Definition tm := TM_from_str "1LB---_1LC0LF_1RD1LE_1RB0RD_1LA0LC_1RD1RD".
Definition tm' := TM_from_str "1LB---_1LC1LF_1RD1LE_1RB0RD_1LA0LC_1RF0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3318.

Module TM3319.
Definition tm := TM_from_str "1RB---_1RC0RF_1LD1RE_1LB0LD_1RA0RC_0LD1LD".
Definition tm' := TM_from_str "1RB---_1RC1RF_1LD1RE_1LB0LD_1RA0RC_0LF0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3319.

Module TM3320.
Definition tm := TM_from_str "1LB---_1LC0LF_1RD1LE_1RB0RD_1LA0LC_0LC1RD".
Definition tm' := TM_from_str "1LB---_1LC0LF_1RD1LE_1RB0RD_1LA0LC_0LC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3320.

Module TM3321.
Definition tm := TM_from_str "1RB1LF_1RC1LB_1LD1RE_1LB0LD_1RA0RA_0RC---".
Definition tm' := TM_from_str "1RB1RE_1RC1LB_1LD1RE_1LB0LD_1RF0RA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3321.

Module TM3322.
Definition tm := TM_from_str "1LB0LF_1LC0RC_1RD1LE_1RB0RD_0LA0LD_0RD---".
Definition tm' := TM_from_str "1LB1LF_1LC0RC_1RD1LE_1RB0RD_0LA0LD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3322.

Module TM3323.
Definition tm := TM_from_str "1LB0LE_1LC1LE_1RD1LB_1RA0RD_0LA0RF_1RD---".
Definition tm' := TM_from_str "1LB0LF_1LC1LE_1RD1LB_1RA0RD_0LA---_0LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3323.

Module TM3324.
Definition tm := TM_from_str "1LB0LE_1LC1LE_1RD1LF_1RA0RD_0LA0RC_1LC---".
Definition tm' := TM_from_str "1LB0LC_1RB1LC_0LA0RD_1RF1LE_1LD---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3324.

Module TM3325.
Definition tm := TM_from_str "1LB0LE_1LC1LE_1RD0LF_1RA0RD_0LA0RC_0RA---".
Definition tm' := TM_from_str "1LB0LC_1RB1LC_0LA0RD_1RF1LE_1LD---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3325.

Module TM3326.
Definition tm := TM_from_str "1RB1LF_1RC0RE_1LD---_1LA0LD_1RF0RF_1RA1LD".
Definition tm' := TM_from_str "1RB1LE_0RC0RD_1LD---_1RE0RE_1RA1LF_1LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3326.

Module TM3327.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD1LE_1LA0LD_1LF1RB_0LC0RC".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD1LE_1LA0LD_1LF1RB_0LC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3327.

Module TM3328.
Definition tm := TM_from_str "1LB0RC_1LC0LE_1RD0LD_1RA0RD_1LA0LF_1RB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LE_1RD0LD_1RA0RD_1LA1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3328.

Module TM3329.
Definition tm := TM_from_str "1LB0LF_1LC0RE_1RD0RC_1LE0LD_1RB0LA_1LE---".
Definition tm' := TM_from_str "1LB1LF_1LC0RE_1RD0RC_1LE0LD_1RB0LA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3329.

Module TM3330.
Definition tm := TM_from_str "1LB0RB_1LC0RB_1RD0LC_1RE0LD_0RA0RF_---1RC".
Definition tm' := TM_from_str "1LB0RB_1LC1LE_1RD0LC_1RE0LD_0RA0RF_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3330.

Module TM3331.
Definition tm := TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_---1RA_0RB1LA".
Definition tm' := TM_from_str "1RB0LF_1RC1LC_1LD0RD_1RE1LD_---1RA_0RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3331.

Module TM3332.
Definition tm := TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_---1LA_0RB1LA".
Definition tm' := TM_from_str "1RB0LF_1RC1LC_1LD0RD_1RE1LD_---1RA_0RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3332.

Module TM3333.
Definition tm := TM_from_str "1LB0LE_1LC0RB_1RD0LF_0RE1RD_1LE1LA_---1LE".
Definition tm' := TM_from_str "1LB0LE_1LC0RB_1RD1LF_0RE1RD_1LE1LA_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3333.

Module TM3334.
Definition tm := TM_from_str "1RB1LE_1RC1RA_1LD1RE_1RC1LD_0RF0LA_---1RA".
Definition tm' := TM_from_str "1RB1LF_0LC1RA_---1RD_1RE1LD_1LD1RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3334.

Module TM3335.
Definition tm := TM_from_str "1LB0LC_1LC0LF_1RD1LE_1RB1RD_1LB1LA_---0RD".
Definition tm' := TM_from_str "1LB0LC_1LC0LF_1RD1LE_1RB1RD_0RE1LA_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3335.

Module TM3336.
Definition tm := TM_from_str "1RB0LF_1RC1RA_1LD0RE_1LB1LD_---1RC_1LA1LA".
Definition tm' := TM_from_str "1RB0LF_1RC1RA_1LD0RE_1LB1LD_---1RC_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3336.

Module TM3337.
Definition tm := TM_from_str "1LB1LE_1LC0LF_1RD1LA_1RB1RD_0RC0LC_---0RD".
Definition tm' := TM_from_str "1LB0LC_1LC0LF_1RD1LE_1RB1RD_0RE1LA_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3337.

Module TM3338.
Definition tm := TM_from_str "1LB1LE_1LC0LF_1RD1LA_1RB1RD_1RA0LC_---0RD".
Definition tm' := TM_from_str "1LB1LE_1LC0LF_1RD1LA_1RB1RD_0LC0LC_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3338.

Module TM3339.
Definition tm := TM_from_str "1LB1LE_1LC0LF_1RD1LA_1RB1RD_0LC0RA_---0RD".
Definition tm' := TM_from_str "1LB1LE_1LC0LF_1RD1LA_1RB1RD_0LC0LC_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3339.

Module TM3340.
Definition tm := TM_from_str "1RB1RC_1RC1LE_1LD0RA_1LB1LD_0LD0LF_0RD---".
Definition tm' := TM_from_str "1RB1RC_1RC1LE_1LD0RA_1LB1LD_0LD1LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3340.

Module TM3341.
Definition tm := TM_from_str "1LB0RE_1LC1LA_1RD1LF_1RA1RD_0RD0LA_---1RB".
Definition tm' := TM_from_str "1LB0RE_1LC1LA_1RD1LF_1RA1RD_0RD0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3341.

Module TM3342.
Definition tm := TM_from_str "1LB0RE_1LC1LA_1RD0LF_1RA1RD_0RD0LA_---1LB".
Definition tm' := TM_from_str "1LB0RE_1LC1LA_1RD1LF_1RA1RD_0RD0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3342.

Module TM3343.
Definition tm := TM_from_str "1RB0LB_1RC0LF_1LD0LE_0LA1LD_---0RA_1RF0RC".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD1RB_1LE---_0LA0RA_1RF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3343.

Module TM3344.
Definition tm := TM_from_str "1RB1LA_1RC0RD_1LD---_1RE1RD_1LF0RE_0LF0LA".
Definition tm' := TM_from_str "1RB1LA_1RC0RD_1RD---_1RE1RD_1LF0RE_0LF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3344.

Module TM3345.
Definition tm := TM_from_str "1LB0LA_1LC1RF_1RD---_1RE1LD_1LA1RF_1RC0RB".
Definition tm' := TM_from_str "1LB0LA_1LC1RE_1LD0LA_1RB1LD_1RF0RB_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3345.

Module TM3346.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1LD1RD_1LE1RD_1LE0LA_---0RE".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_1RD1RD_1LE1RD_1LE0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3346.

Module TM3347.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1LD1LD_1LE1RD_1LE0LA_---0RE".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_1RD1RD_1LE1RD_1LE0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3347.

Module TM3348.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1LD1RD_1LE1RD_1LC0LA_---0RE".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_1RD1RD_1LE1RD_1LE0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3348.

Module TM3349.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1LD1LD_1LE1RD_1LC0LA_---0RE".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_1RD1RD_1LE1RD_1LE0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3349.

Module TM3350.
Definition tm := TM_from_str "1RB1LA_1RC1RC_1LD0RD_1LE1RD_1RF0LA_---1RE".
Definition tm' := TM_from_str "1RB1LA_1RC1RC_1RD0RD_1LE1RD_1RF0LA_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3350.

Module TM3351.
Definition tm := TM_from_str "1LB0RF_1LC0LD_1RD---_0LE1LD_0RF1LA_1RA1RF".
Definition tm' := TM_from_str "1LB0RF_1LC0LD_1LD---_0LE1LD_0RF1LA_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3351.

Module TM3352.
Definition tm := TM_from_str "1LB1RA_1LC1LE_1RD0RA_1RC1LD_0LF0LD_---1RA".
Definition tm' := TM_from_str "1LB1RA_1LC1LE_1RD0RA_1RC1LD_1LF0LD_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3352.

Module TM3353.
Definition tm := TM_from_str "1LB1RE_1LC0LB_1RD0LE_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_1LD0LE_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3353.

Module TM3354.
Definition tm := TM_from_str "1RB0RE_1RC---_1LD0RD_1LA1RD_1LF1RE_0LA0LF".
Definition tm' := TM_from_str "1RB0RE_1RC---_1RD0RD_1LA1RD_1LF1RE_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3354.

Module TM3355.
Definition tm := TM_from_str "1LB0LC_1LC0LE_1RD1LA_1LF0RE_---1RF_1RB1LD".
Definition tm' := TM_from_str "1LB0LC_1LC0LF_1RD1LA_1LE0RD_1RB1LD_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3355.

Module TM3356.
Definition tm := TM_from_str "1RB1RC_1RC1RA_1LD---_0RA0LE_0LE0LF_0RD0RF".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD---_0RE0RD_0RA1LF_0LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3356.

Module TM3357.
Definition tm := TM_from_str "1RB0LF_1RC1RF_1LD0RF_---0LE_1RA1LE_0RD1RC".
Definition tm' := TM_from_str "1RB1LE_1LB1RC_0RE1RD_1LE0RC_---0LF_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3357.

Module TM3358.
Definition tm := TM_from_str "1RB1LD_1RC1RF_1LD0RF_---0LE_1RA1LE_0RD1RC".
Definition tm' := TM_from_str "1RB1LE_1LB1RC_0RE1RD_1LE0RC_---0LF_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3358.

Module TM3359.
Definition tm := TM_from_str "1LB0LA_1LC0LC_1RD1LA_---0RE_1RF0RE_1RA1RE".
Definition tm' := TM_from_str "1LB0LA_1LC0LF_1RD1LA_1RE0RD_1RA1RD_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3359.

Module TM3360.
Definition tm := TM_from_str "1RB0RC_1RC0RE_1LD1RA_1LB0LE_0RF0LE_1LD---".
Definition tm' := TM_from_str "1RB0RC_1RC0RE_1LD1RA_1LB0LE_1RF0LE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3360.

Module TM3361.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LE_0RF0LE_0LC0RA".
Definition tm' := TM_from_str "1RB---_1RC0RF_1LD1LB_1RE0LD_1LB0RA_0RE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3361.

Module TM3362.
Definition tm := TM_from_str "1LB0RE_1LC0LF_1RD0LA_1LC0RE_1RD0RE_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_1RD0LA_1LE0RD_1RE0LA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3362.

Module TM3363.
Definition tm := TM_from_str "1LB---_1LC0LC_1RD1LF_0RF0RE_1RC0RE_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RC_1RD1LF_0RF0RE_1RC0RE_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3363.

Module TM3364.
Definition tm := TM_from_str "1LB1LF_1LC1LA_1RD0LD_1LC0RE_1RA1RD_---1RC".
Definition tm' := TM_from_str "1LB0LD_1LC1LA_1RD0LF_---0RE_1RA1RF_1LC0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3364.

Module TM3365.
Definition tm := TM_from_str "1LB---_1LC0LC_1RD1LF_0RF0RE_0LF0RD_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RC_1RD1LF_0RF0RE_0LF0RD_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3365.

Module TM3366.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_1RD0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RD0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3366.

Module TM3367.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_1LC0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1LC0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3367.

Module TM3368.
Definition tm := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_0RC0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RD0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3368.

Module TM3369.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_0RC0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RD0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3369.

Module TM3370.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_0RF0RE_0LC0RD_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_0RF0RE_1LD0RD_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3370.

Module TM3371.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_1LA0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1LA0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3371.

Module TM3372.
Definition tm := TM_from_str "1LB0LF_1LC1LD_1RD0LA_1LB0RE_1RB1RC_0RB---".
Definition tm' := TM_from_str "1LB1LF_1LC1LD_1RD0LA_1LB0RE_1RB1RC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3372.

Module TM3373.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LE_0RF0LC_1LB0RA".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LE_0RF0LC_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3373.

Module TM3374.
Definition tm := TM_from_str "1RB0LF_1RC1RB_1LD0RA_1LA0LE_---0LC_1LA1LF".
Definition tm' := TM_from_str "1RB0LF_1RC1RB_1LD0RA_0RF0LE_---0LC_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3374.

Module TM3375.
Definition tm := TM_from_str "1LB0RF_1LC0LC_1RD0LB_1RA0RE_1RD0RB_0RB---".
Definition tm' := TM_from_str "1LB1RF_1LC0LC_1RD0LB_1RA0RE_1RD0RB_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3375.

Module TM3376.
Definition tm := TM_from_str "1LB0LA_1LC1RF_1RD1RA_0RA0RE_0RC1RA_---0RB".
Definition tm' := TM_from_str "1LB0LA_1LC1RF_1RD1RA_0RA0RE_0RC1LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3376.

Module TM3377.
Definition tm := TM_from_str "1LB0LC_1LC---_1RD0RE_1LF0LE_1RC1RE_1LA0LF".
Definition tm' := TM_from_str "1LB0LC_1LC---_1RD0RE_1LF1RC_1RC1RE_1LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3377.

Module TM3378.
Definition tm := TM_from_str "1RB1RA_1RC0RF_1LD0RA_---1LE_1RC1LF_1LE0LC".
Definition tm' := TM_from_str "1RB1RA_1RC0RF_1LD0RA_---0RE_1RC1LF_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3378.

Module TM3379.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_1LA1LE_0RA1LF_1LA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RC_1LD0RB_0RE1LE_0RA1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3379.

Module TM3380.
Definition tm := TM_from_str "1RB0LC_1RC0RC_1LD0RB_1LA1LE_0RA0LF_0RC---".
Definition tm' := TM_from_str "1RB0LC_1RC0RC_1LD0RB_0RE1LE_0RA1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3380.

Module TM3381.
Definition tm := TM_from_str "1RB1RC_1RC1RD_1LD0RF_---1LE_1RC0LE_0RE1RA".
Definition tm' := TM_from_str "1RB1RD_1LC1RE_0RF1RA_1LE0RC_---1LF_1RD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3381.

Module TM3382.
Definition tm := TM_from_str "1RB1LE_1RC0RA_1LD1RD_0RF1LE_0LA0LB_---1LB".
Definition tm' := TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3382.

Module TM3383.
Definition tm := TM_from_str "1RB1LF_1RC0RB_1LD1RA_0LE1LE_1RC1LA_---0LD".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_0LD1LD_1RE1LA_1LC1RA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3383.

Module TM3384.
Definition tm := TM_from_str "1LB1RF_1LC1LB_1RD0RE_---1RE_0RA0LA_1RE0RC".
Definition tm' := TM_from_str "1LB1RE_1LC1LB_1RD0RF_---0LA_1RF0RC_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3384.

Module TM3385.
Definition tm := TM_from_str "1RB1LA_1RC0RC_1LD1RC_0RC1LE_1LF0LA_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_0RC1LE_1LF0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3385.

Module TM3386.
Definition tm := TM_from_str "1LB1RA_1LC0LC_1RD1LC_1RA1RE_1RF0RA_---0RD".
Definition tm' := TM_from_str "1LB1RA_1RC0LC_1RD1LC_1RA1RE_1RF0RA_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3386.

Module TM3387.
Definition tm := TM_from_str "1LB1RA_1LC0LC_1RD1LC_1RD1RE_0RF0RA_---0LA".
Definition tm' := TM_from_str "1LB1RA_1RC0LC_1RD1LC_1RD1RE_0RF0RA_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3387.

Module TM3388.
Definition tm := TM_from_str "1LB1RA_1LC0LC_1RD1LC_0RC1RE_0RF0RA_---0LA".
Definition tm' := TM_from_str "1LB1RA_1RC0LC_1RD1LC_1RD1RE_0RF0RA_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3388.

Module TM3389.
Definition tm := TM_from_str "1RB1LA_1RC0RC_1LD1RC_1LF1LE_0RA0LA_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_1RB0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3389.

Module TM3390.
Definition tm := TM_from_str "1RB1LA_1RC0RC_1LD1RC_1LF1LE_0RA0LA_---0LC".
Definition tm' := TM_from_str "1RB1LA_1LC0RC_1LD1RC_1LF1LE_1RB0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3390.

Module TM3391.
Definition tm := TM_from_str "1LB0LA_1LC0LC_1RD1LA_---1LE_1RA1RF_1RE0RF".
Definition tm' := TM_from_str "1LB0LA_1LC0LF_1RD1LA_1RE0RD_1RA1RD_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3391.

Module TM3392.
Definition tm := TM_from_str "1RB0LE_1RC0RD_1LD---_1RA1RE_0LB1LF_1LA1LD".
Definition tm' := TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LE_1RA1RF_0LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3392.

Module TM3393.
Definition tm := TM_from_str "1RB0LF_1RC---_1LD0RC_1LE1RE_0LA1LF_0RB1LC".
Definition tm' := TM_from_str "1RB0LF_1RC---_1LD0RC_1LE1LC_0LA1LF_0RB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3393.

Module TM3394.
Definition tm := TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RF1LE_0LA1LD_---0RA".
Definition tm' := TM_from_str "1LB1RA_1LC0LF_1LD1LE_1RE1LF_---0RA_0LA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3394.

Module TM3395.
Definition tm := TM_from_str "1LB1LF_1LC0RE_0LD1RC_1RA1RF_---1RB_1LA0LA".
Definition tm' := TM_from_str "1LB1LF_1LC0RE_1LD1RC_0RE1LF_---1RB_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3395.

Module TM3396.
Definition tm := TM_from_str "1RB0LA_1RC1LB_0RD1RE_1LA---_0LA1RF_1LA0RC".
Definition tm' := TM_from_str "1RB0LA_1RC1LB_1RD1RE_1LB---_0LA1RF_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3396.

Module TM3397.
Definition tm := TM_from_str "1RB0LA_1RC1LB_0RD1RE_1LA0RC_1RF1RD_0RC---".
Definition tm' := TM_from_str "1RB0LA_1RC1LB_0RD1RE_1LA0RC_1RF1RD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3397.

Module TM3398.
Definition tm := TM_from_str "1RB0LA_1RC1LB_0RD1RE_1LA0RC_0RF1RD_0LA---".
Definition tm' := TM_from_str "1RB0LA_1RC1LB_0RD1RE_1LA0RC_1RF1RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3398.

Module TM3399.
Definition tm := TM_from_str "1RB1RE_1RC1LB_0RD1RA_1LA---_1LF0RC_1RC0LF".
Definition tm' := TM_from_str "1RB1RE_1RC1LB_1RD1RA_1LB---_1LF0RC_1RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3399.

Module TM3400.
Definition tm := TM_from_str "1LB---_1LC0LA_0LD0RF_1RD1LE_0LB0RC_1RC1LD".
Definition tm' := TM_from_str "1LB---_1LC0LA_0LD0RF_1RD1LE_0LB0RF_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3400.

Module TM3401.
Definition tm := TM_from_str "1RB0RF_1RC0LB_0RD1RE_1LD1RE_0RA1LB_---1RB".
Definition tm' := TM_from_str "1RB0RF_1RC0LB_0RD1RE_1LD1RE_0RA1LB_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3401.

Module TM3402.
Definition tm := TM_from_str "1RB0LF_1RC0RB_0RD0RC_1LD0LE_1LA1RC_0LB---".
Definition tm' := TM_from_str "1RB0LF_1RC0RB_0RD0RC_1LD0LE_1LA0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3402.

Module TM3403.
Definition tm := TM_from_str "1RB0LF_1RC---_0RD0RC_1LD0LE_1RB0LA_---0LE".
Definition tm' := TM_from_str "1RB1LF_1RC0LD_0RD0RC_1LD0LE_1RB0LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3403.

Module TM3404.
Definition tm := TM_from_str "1RB0RF_1RC0LB_0RD1RE_1LD1LB_---0RF_0LB1RA".
Definition tm' := TM_from_str "1RB0RF_1RC0LB_0RD1RE_1LD1LB_---1LF_0LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3404.

Module TM3405.
Definition tm := TM_from_str "1RB1LC_1RC0LB_0RD1RE_1LD1LB_---0RF_0LB1RA".
Definition tm' := TM_from_str "1RB0RF_1RC0LB_0RD1RE_1LD1LB_---1LF_0LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3405.

Module TM3406.
Definition tm := TM_from_str "1RB0LE_1RC1RF_0RD0LB_1LD1RA_0RB0LA_0RB---".
Definition tm' := TM_from_str "1RB0LE_1RC1RF_0RD0RB_1LD1RA_0RB0LA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3406.

Module TM3407.
Definition tm := TM_from_str "1LB1RF_1LC0LE_0LD1LF_0RE0LA_1RF---_1LA0RF".
Definition tm' := TM_from_str "1LB1RF_1LC1LE_0LD1LF_0RE0LA_1RF---_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3407.

Module TM3408.
Definition tm := TM_from_str "1LB1RD_1LC0LA_0LD1LA_0RE0RA_1RF0RA_---0LA".
Definition tm' := TM_from_str "1LB1RD_1LC0LA_0LD1LA_0RE0RA_1RF0RA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3408.

Module TM3409.
Definition tm := TM_from_str "1LB1RF_1LC1LE_0LD1LF_0RE0LA_1RD---_1LA0RF".
Definition tm' := TM_from_str "1LB1RF_1LC1LE_0LD1LF_0RE0LA_1RF---_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3409.

Module TM3410.
Definition tm := TM_from_str "1RB1RD_1RC0RF_0RD0RD_0LE0RB_0LA1LE_---0RE".
Definition tm' := TM_from_str "1RB1LE_1RC0RF_0RD0RD_0LE0RB_0LA1LE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3410.

Module TM3411.
Definition tm := TM_from_str "1LB0RA_1LC---_0LD1RD_0LE0LA_0LF0RF_1RF0RA".
Definition tm' := TM_from_str "1LB0RA_1RC---_0LD1LC_0LE0LA_0LF0RF_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3411.

Module TM3412.
Definition tm := TM_from_str "1LB0RA_1LC---_0LD1LC_0LE0LA_0LF0RF_1RF0RA".
Definition tm' := TM_from_str "1LB0RA_1RC---_0LD1LC_0LE0LA_0LF0RF_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3412.

Module TM3413.
Definition tm := TM_from_str "1RB1RF_1RC---_0RD1RC_0RE1RA_1LE0LA_0LE1RD".
Definition tm' := TM_from_str "1RB1RF_1LC---_0RD1RC_0RE1RA_1LE0LA_0LE1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3413.

Module TM3414.
Definition tm := TM_from_str "1RB1LA_1RC0LE_0RD0RE_0RE0RF_1LE0LA_0RD---".
Definition tm' := TM_from_str "1RB1LA_1RC0LE_0RD0LF_0RE0RC_1LE0LA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3414.

Module TM3415.
Definition tm := TM_from_str "1RB0LA_1RC1RD_0RD0LF_0RE1RF_1LE0LA_---1RB".
Definition tm' := TM_from_str "1RB0LA_1LC1RD_0RD1RC_0RE1RF_1LE0LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3415.

Module TM3416.
Definition tm := TM_from_str "1RB0LA_1RC1RD_0RD1RC_0RE1RF_1LE0LA_---1RB".
Definition tm' := TM_from_str "1RB0LA_1LC1RD_0RD1RC_0RE1RF_1LE0LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3416.

Module TM3417.
Definition tm := TM_from_str "1RB0LA_1RC1LA_0RD---_1LE1RA_1RF1LC_0LB0RE".
Definition tm' := TM_from_str "1RB0LA_1RC1LA_1RD---_0RE1LF_1RF1RA_0LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3417.

Module TM3418.
Definition tm := TM_from_str "1RB0LA_1RC1LA_0RD---_1LE1RA_1RF1RA_0LB0RE".
Definition tm' := TM_from_str "1RB0LA_1RC1LA_1RD---_0RE1LF_1RF1RA_0LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3418.

Module TM3419.
Definition tm := TM_from_str "1RB1LD_1RC0RB_0RD1LF_1LE0LA_1LF---_1LA1RF".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_0RD1RF_1LE0LA_1LF---_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3419.

Module TM3420.
Definition tm := TM_from_str "1RB0LB_1RC1RD_0RD0RD_1LE0RA_1LF0LA_---0LE".
Definition tm' := TM_from_str "1RB0LB_1RC1RD_0RD1LD_1LE0RA_1LF0LA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3420.

Module TM3421.
Definition tm := TM_from_str "1RB0LA_1RC0LF_0RD0RC_1LE0LA_1LD0LB_---0LA".
Definition tm' := TM_from_str "1RB0LA_1RC1LF_0RD0RC_1LE0LA_1LD0LB_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3421.

Module TM3422.
Definition tm := TM_from_str "1RB0RF_1RC0RF_0RD0LC_1LE1RD_1LC0RF_---1RA".
Definition tm' := TM_from_str "1RB0RF_1RC1LF_0RD0LC_1LE1RD_1LC0RF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3422.

Module TM3423.
Definition tm := TM_from_str "1RB0RF_1RC1LD_0RD0RC_1LE0LF_1LB---_0LA1LB".
Definition tm' := TM_from_str "1RB1RC_0LA1LC_1RD1LE_0RE0RD_1LF0LB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3423.

Module TM3424.
Definition tm := TM_from_str "1RB1RB_1RC1LD_0RD0RC_1LE0LF_1LB---_0LA1LB".
Definition tm' := TM_from_str "1RB1RC_0LA1LC_1RD1LE_0RE0RD_1LF0LB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3424.

Module TM3425.
Definition tm := TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB0LA_0LC0LB".
Definition tm' := TM_from_str "1RB---_1RC1LE_0RD0LF_1LA0RF_0LC0LB_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3425.

Module TM3426.
Definition tm := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_0LA0RD".
Definition tm' := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3426.

Module TM3427.
Definition tm := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_0LA1LC".
Definition tm' := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3427.

Module TM3428.
Definition tm := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_0LA0LA".
Definition tm' := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_1RD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3428.

Module TM3429.
Definition tm := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LD_0RB1LF_---0LA".
Definition tm' := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3429.

Module TM3430.
Definition tm := TM_from_str "1RB1LF_1RC1LA_0RD0RE_1LE---_1RA0RA_1LB0LF".
Definition tm' := TM_from_str "1RB1LE_1RC1LA_1RD0RF_1LE---_1LB0LE_1RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3430.

Module TM3431.
Definition tm := TM_from_str "1LB0RE_1LC0LA_0LD0LB_1RE0LF_1RA0RC_0RB---".
Definition tm' := TM_from_str "1LB0RE_1LC0LA_0LD0LB_1RE1LF_1RA0RC_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3431.

Module TM3432.
Definition tm := TM_from_str "1RB0LD_1RC0RF_0RD---_1LE1RF_1LA0RA_0RA0RD".
Definition tm' := TM_from_str "1RB0LD_1RC0RE_1LD---_1LF1RE_0RA0RD_1LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3432.

Module TM3433.
Definition tm := TM_from_str "1LB1RA_1LC1LE_0LD---_1RE0LA_1RA0RF_1LA0RE".
Definition tm' := TM_from_str "1LB1RA_1LC1LF_0LD---_1RE0LA_1LA0RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3433.

Module TM3434.
Definition tm := TM_from_str "1LB0RA_1LC1LB_0LD1LF_1RE0LF_1RA---_1RE1LA".
Definition tm' := TM_from_str "1LB0RA_1LC0RF_0LD1LF_1RE0LF_1RA---_1RE1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3434.

Module TM3435.
Definition tm := TM_from_str "1RB0LF_1RC---_0RD1LF_1LE1RC_0LA0LD_1LA1RD".
Definition tm' := TM_from_str "1RB0LF_1LC---_1LE1RD_0RC1RD_0LA0LC_1LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3435.

Module TM3436.
Definition tm := TM_from_str "1RB0LF_1RC---_0RD1RC_1LE1RC_0LA0LD_1LA1RD".
Definition tm' := TM_from_str "1RB0LF_1LC---_1LE1RD_0RC1RD_0LA0LC_1LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3436.

Module TM3437.
Definition tm := TM_from_str "1RB1LE_1RC1RF_0RD1RC_1LE1RB_0LA0LE_0RB---".
Definition tm' := TM_from_str "1RB1LE_1RC1RF_0RD0LD_1LE1RB_0LA0LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3437.

Module TM3438.
Definition tm := TM_from_str "1LB0RE_1LC0LE_0LD0LA_1RE0RE_0RA0LF_1RE---".
Definition tm' := TM_from_str "1LB0RE_1LC0LE_1LD0LA_0RE1RC_0RA0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3438.

Module TM3439.
Definition tm := TM_from_str "1RB0LE_1RC0RE_0RD0RA_1LE1RE_0LA0RF_0LC---".
Definition tm' := TM_from_str "1RB0LE_1RC0RE_0RD0RA_1LE1RE_0LA0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3439.

Module TM3440.
Definition tm := TM_from_str "1LB0RE_1LC0LE_0LD0LA_1RE0RE_0RA0LF_0RC---".
Definition tm' := TM_from_str "1LB0RE_1LC0LE_1LD0LA_0RE1RC_0RA0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3440.

Module TM3441.
Definition tm := TM_from_str "1RB0LE_1RC0RF_0RD0RE_1LE0RA_0LA0LD_0LE---".
Definition tm' := TM_from_str "1RB0LE_1RC1RF_0RD0RE_1LE0RA_0LA0LD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3441.

Module TM3442.
Definition tm := TM_from_str "1RB0LE_1RC0RF_0RD1RB_1LE0RA_0LA0LD_0LE---".
Definition tm' := TM_from_str "1RB0LE_1RC1RF_0RD1RB_1LE0RA_0LA0LD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3442.

Module TM3443.
Definition tm := TM_from_str "1RB0LC_1RC0RF_0RD0RB_1LE1RD_0LA0RA_1LD---".
Definition tm' := TM_from_str "1RB0LC_1RC1RF_0RD0RB_1LE1RD_0LA0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3443.

Module TM3444.
Definition tm := TM_from_str "1RB0LC_1RC1RF_0RD0RB_1LE1RD_0LA0LA_1LA---".
Definition tm' := TM_from_str "1RB0LC_1RC1RF_0RD0RB_1LE1RD_0LA0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3444.

Module TM3445.
Definition tm := TM_from_str "1RB0LC_1RC0RF_0RD0RB_1LE1RD_0LA0LA_1LD---".
Definition tm' := TM_from_str "1RB0LC_1RC1RF_0RD0RB_1LE1RD_0LA0RA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3445.

Module TM3446.
Definition tm := TM_from_str "1RB1LB_1RC0LE_0RD1RC_1LE0RE_0LA1RF_0LB---".
Definition tm' := TM_from_str "1RB1LB_1RC0LE_0RD0LD_1LE0RE_0LA1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3446.

Module TM3447.
Definition tm := TM_from_str "1LB1RB_1LC0RB_0LD0LE_1RE0LC_0RA0LF_0RC---".
Definition tm' := TM_from_str "1LB1RB_1LC0RB_0LD0LE_1RE0LC_0RA0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3447.

Module TM3448.
Definition tm := TM_from_str "1RB1LA_1RC1RF_0RD1RC_1LE1RD_0LA0LE_---0RC".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_0RD1RC_1LE1RD_0LA0LE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3448.

Module TM3449.
Definition tm := TM_from_str "1LB0RE_1LC---_0LD0LF_1LE0LA_1RF1LC_1RD0RF".
Definition tm' := TM_from_str "1LB0RF_0RC---_0LE0LD_1RE0RD_1LF0LA_1RD1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3449.

Module TM3450.
Definition tm := TM_from_str "1LB1RB_1LC0RB_0LD---_1LE1RD_0LF1RB_1RF1LA".
Definition tm' := TM_from_str "1LB1RB_1LC0RB_0LD---_1LE1RD_0LF1RF_1RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3450.

Module TM3451.
Definition tm := TM_from_str "1LB1RB_1LC0RB_0LD1RB_1LE1RB_0LF---_1RF1LA".
Definition tm' := TM_from_str "1LB1RB_1LC0RB_0LD1RF_1LE1RB_0LF---_1RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3451.

Module TM3452.
Definition tm := TM_from_str "1RB1LD_1RC0LA_0RD0RA_1RE1LA_0RF0RB_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0LA_0RD0RA_1RE1LA_1RF0RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3452.

Module TM3453.
Definition tm := TM_from_str "1RB1LD_1RC0LA_0RD0RA_1RE1LA_0RF0RB_1LA---".
Definition tm' := TM_from_str "1RB1LD_1RC0LA_0RD0RA_1RE1LA_1RF0RB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3453.

Module TM3454.
Definition tm := TM_from_str "1RB0RA_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Definition tm' := TM_from_str "1RB1LC_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3454.

Module TM3455.
Definition tm := TM_from_str "1LB0LC_1LC0RE_0LD0RF_1LE0LA_1RB0RE_---0LA".
Definition tm' := TM_from_str "1LB0LF_1LC0RE_0LD0RD_1LE0LA_1RB0RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3455.

Module TM3456.
Definition tm := TM_from_str "1LB0LF_1LC0RE_0LD0RD_1LE0LA_1RB0RE_0LA---".
Definition tm' := TM_from_str "1LB0LF_1LC0RE_0LD0RD_1LE0LA_1RB0RE_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3456.

Module TM3457.
Definition tm := TM_from_str "1RB---_1RC0LE_0RD0RB_1RE1RF_1LB0LC_1RB1RA".
Definition tm' := TM_from_str "1RB---_1RC0LE_0RD0RB_1RE1RF_1LB0LC_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3457.

Module TM3458.
Definition tm := TM_from_str "1RB1RF_1RC0LE_0RD0RB_1RE1RA_1LB0LC_0LD---".
Definition tm' := TM_from_str "1RB---_1RC0LE_0RD0RB_1RE1RF_1LB0LC_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3458.

Module TM3459.
Definition tm := TM_from_str "1RB0RF_1RC0LE_0RD0RB_1RE1RA_1LB0LC_1LB---".
Definition tm' := TM_from_str "1RB1RF_1RC0LE_0RD0RB_1RE1RA_1LB0LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3459.

Module TM3460.
Definition tm := TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE0LA".
Definition tm' := TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3460.

Module TM3461.
Definition tm := TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB0RB_1LE0LA".
Definition tm' := TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3461.

Module TM3462.
Definition tm := TM_from_str "1LB1RE_1LC0LC_0LD0LF_1LE0LE_1RA0RE_---0RB".
Definition tm' := TM_from_str "1LB1RE_1LC0LC_0LD1LF_1LE0LE_1RA0RE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3462.

Module TM3463.
Definition tm := TM_from_str "1RB1LB_1RC0LB_0RD1LA_1RE1RF_1LA0LC_---0RA".
Definition tm' := TM_from_str "1RB1LB_1RC0LB_0RD1LA_1RE1RF_1LF0LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3463.

Module TM3464.
Definition tm := TM_from_str "1RB1LD_1RC0RE_0LD---_1RE1LA_1RF0LD_0RA0RD".
Definition tm' := TM_from_str "1RB1LE_0RC0RF_1LD---_0RA0RE_1RF1LA_1RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3464.

Module TM3465.
Definition tm := TM_from_str "1LB0RA_1LC1LE_0RD0LD_1RD1RA_1RF0LE_0LC---".
Definition tm' := TM_from_str "1LB0RA_1LC1LE_0RD0LD_1RD1RA_---0LF_0LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3465.

Module TM3466.
Definition tm := TM_from_str "1RB1RF_1RC0RE_0LD1LC_1RF1LB_---0LB_0RA0RF".
Definition tm' := TM_from_str "1RB1RF_1RC1RE_0LD1LC_1RF1LB_---0LD_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3466.

Module TM3467.
Definition tm := TM_from_str "1RB0RA_1RC0RA_0LD1LE_0RA0LC_1LF0RB_1LC---".
Definition tm' := TM_from_str "1RB0RA_1RC0RE_0LD1LE_0RA0LC_1LF0RA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM3467.

Module TM3468.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RD1RE_0RA1RC_1LB1RE_0RA---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0RD1RE_0RA1RC_1LB1LD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3468.

Module TM3469.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RD1RE_0RA1RC_1LB1LD_0RA---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0RD1RE_0RA1RC_1LB1LD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3469.

Module TM3470.
Definition tm := TM_from_str "1LB1LD_1LC0LB_0RD1RA_0RE1RC_0LF1RF_0RA---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0RD1RE_0RA1RC_1LB1LD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3470.

Module TM3471.
Definition tm := TM_from_str "1LB0LE_1LC0RC_0RD0LA_0RE0LD_1RB0LF_1RD---".
Definition tm' := TM_from_str "1LB0LE_1LC0RC_0RD0LA_0RE1RB_1RB0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3471.

Module TM3472.
Definition tm := TM_from_str "1LB0LF_1LC0LA_0RD1RA_1LE1RD_0RC0RC_---1RE".
Definition tm' := TM_from_str "1LB1LF_1LC0LA_0RD1RA_1LE1RD_0RC0RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3472.

Module TM3473.
Definition tm := TM_from_str "1LB0RD_1LC---_0RD1LF_0LE1RD_1LE0RC_0LA0LD".
Definition tm' := TM_from_str "1LB1LE_1LC---_0RD1LF_0LE1RD_1LE0RC_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3473.

Module TM3474.
Definition tm := TM_from_str "1RB0LF_1RC0RE_0LD---_0LE1LD_1RF0LB_1RA1RE".
Definition tm' := TM_from_str "1RB1RF_1RC0RE_0LD---_0LE1LD_1RF0LB_1RA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3474.

Module TM3475.
Definition tm := TM_from_str "1LB1RB_1LC0RB_0RD0LE_1RB1RD_---0LF_0LA0RB".
Definition tm' := TM_from_str "1LB1RB_1LC0RB_0RD0LF_1RE1RD_0LA0RB_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3475.

Module TM3476.
Definition tm := TM_from_str "1RB0LD_1RC0RE_0LD0RF_1LA1LD_1RA0RA_---0RA".
Definition tm' := TM_from_str "1RB0LD_1RC0RE_0LD1RF_1LA1LD_1RA0RA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3476.

Module TM3477.
Definition tm := TM_from_str "1RB0LF_1RC0RB_0LD0RA_1LE1RD_0LF0LC_0RB---".
Definition tm' := TM_from_str "1RB1RC_1RC0RB_0LD0RA_1LE1RD_1LF0LC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3477.

Module TM3478.
Definition tm := TM_from_str "1RB1RC_1RC0RB_0LD0RA_1LE1RD_0LF0LC_0RB---".
Definition tm' := TM_from_str "1RB1RC_1RC0RB_0LD0RA_1LE1RD_1LF0LC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3478.

Module TM3479.
Definition tm := TM_from_str "1RB1LA_1RC0RD_0LD0RF_1LE1RD_1LE0LA_---1RB".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD0RF_0LE0LA_1LD1RE_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3479.

Module TM3480.
Definition tm := TM_from_str "1RB1LA_1RC0RD_0LD0RF_1LE1RD_0LD0LA_---1RB".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD0RF_0LE0LA_1LD1RE_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3480.

Module TM3481.
Definition tm := TM_from_str "1RB0RF_1RC0RD_0LD0LE_0RA0LE_1LC1LE_0LD---".
Definition tm' := TM_from_str "1RB---_1RC0RD_0LD0LE_0RF0LE_1LC1LE_1RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3481.

Module TM3482.
Definition tm := TM_from_str "1LB0LD_1LC1LB_0RD1RC_1LA0RE_0RF1RD_---0LA".
Definition tm' := TM_from_str "1LB0LD_1LC1LB_0RD1RC_1LA0RE_1RF1RD_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3482.

Module TM3483.
Definition tm := TM_from_str "1LB1LA_1LC1RB_0RD0LA_1RA0RE_0RF1RD_---1RA".
Definition tm' := TM_from_str "1LB1LA_1LC1RB_0RD0LA_1RA0RE_0RF1RD_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3483.

Module TM3484.
Definition tm := TM_from_str "1LB1RA_1LC0LD_0RD1LF_---0LE_1RE0RA_0RA1RD".
Definition tm' := TM_from_str "1LB1RA_1RC0LE_0RE1LD_0RA1LC_---0LF_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3484.

Module TM3485.
Definition tm := TM_from_str "1LB1RA_1LC0LD_0RD1LF_---0LE_1RE0RA_0RA1LC".
Definition tm' := TM_from_str "1LB1RA_1RC0LE_0RE1LD_0RA1LC_---0LF_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3485.

Module TM3486.
Definition tm := TM_from_str "1LB1RD_1LC0LF_0RD1LB_0RA0LE_1RD0RA_---0LD".
Definition tm' := TM_from_str "1LB1RE_1LC0LF_1RD1LB_1RE0RA_0RA0LD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3486.

Module TM3487.
Definition tm := TM_from_str "1LB0RA_1LC1LC_0RD0LD_1RA1RE_0LC1RF_1RD---".
Definition tm' := TM_from_str "1LB0RA_0RC1LC_0RD0LD_1RA1RE_0LC1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3487.

Module TM3488.
Definition tm := TM_from_str "1RB1LD_1RC0RF_0LD1RF_1RD1LE_---1LF_1RB0LA".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LF1LE_---1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3488.

Module TM3489.
Definition tm := TM_from_str "1LB1RD_1LC0LA_0RD1LF_0LF1RE_---1RF_1LB0RA".
Definition tm' := TM_from_str "1LB1RD_1LC0LF_0RD1LF_0LF1RE_---1RF_1LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3489.

Module TM3490.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_0LE1RF_1LA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3490.

Module TM3491.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA1RF_1LA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3491.

Module TM3492.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_0LE1RF_1LA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3492.

Module TM3493.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA1RF_1LA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3493.

Module TM3494.
Definition tm := TM_from_str "1RB0LF_1RC0RA_0LD1RA_1LA1LE_---0RF_1RB1LD".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LF1LE_---1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3494.

Module TM3495.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_0LE0RF_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3495.

Module TM3496.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_0LE0RF_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3496.

Module TM3497.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA0RF_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3497.

Module TM3498.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA0RF_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3498.

Module TM3499.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_0LE0RF_1RA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3499.

Module TM3500.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_0LE0RF_1RA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3500.

Module TM3501.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA0RF_1RA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3501.

Module TM3502.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA0RF_1RA---".
Definition tm' := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RA1RE_1LA1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3502.

Module TM3503.
Definition tm := TM_from_str "1LB---_1LC0LA_0RD1RF_1RF1RE_1LF1RE_1LB0RC".
Definition tm' := TM_from_str "1LB---_1LC0LA_0RD1RF_1LE1RD_0RC0RC_1LB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3503.

Module TM3504.
Definition tm := TM_from_str "1LB0LF_1LC0RD_0RD1LA_1RB1RE_1LF1RD_---1LB".
Definition tm' := TM_from_str "1LB0LD_1LC0RE_1RD1LA_---1LB_1RB1RF_1LD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3504.

Module TM3505.
Definition tm := TM_from_str "1LB0RA_1LC0LB_0RD1LB_1RA1RE_0RF1RD_0RA---".
Definition tm' := TM_from_str "1LB0RA_1LC0LB_0RD1LB_1RA1RE_1RF1RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3505.

Module TM3506.
Definition tm := TM_from_str "1LB0LF_1LC0LA_0RD---_0LF1RE_1RD0RD_1LE1RA".
Definition tm' := TM_from_str "1LB0LD_0LC0LA_1RD---_1LE1RA_1RF0RF_0LD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3506.

Module TM3507.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RD0RA_0LA1RE_1LD1RC_1RD---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0RD0RA_0LA1RE_1RC0LD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3507.

Module TM3508.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RD0RA_0LA1RE_1RC1RC_1RD---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0RD0RA_0LA1RE_1RC0LD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3508.

Module TM3509.
Definition tm := TM_from_str "1RB1RC_1RC0RA_0LD1LD_1RF1LE_0LD0LC_0RB---".
Definition tm' := TM_from_str "1RB0LF_1RC0RA_0LD1LD_1RF1LE_0LD0LC_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3509.

Module TM3510.
Definition tm := TM_from_str "1LB1RC_1LC0LA_0RD1RD_1LF1RE_0LA0RC_0LB---".
Definition tm' := TM_from_str "1LB1RE_1LC0LA_0RD1RD_1LF1RE_0RD0RC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3510.

Module TM3511.
Definition tm := TM_from_str "1RB1LD_1RC0RB_0LD1RC_0LA1LE_0LF1LA_0LA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_0LD1RC_0LA1LE_0LF1LA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3511.

Module TM3512.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_---1LE_0LF0LA_0LA0RE".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_---1LE_0LF0LA_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3512.

Module TM3513.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_---1LE_0LF0LA_0LA0LA".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_---1LE_0LF0LA_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3513.

Module TM3514.
Definition tm := TM_from_str "1LB1RE_1LC1LB_0RD0RF_---1LE_1RF0RC_0RA0LA".
Definition tm' := TM_from_str "1LB1RE_1LC1LB_1RD0RF_---0LA_1RF0RC_0RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3514.

Module TM3515.
Definition tm := TM_from_str "1LB0LB_1LC0RE_0RD0LA_0LB1LE_1RB1LF_0LD---".
Definition tm' := TM_from_str "1LB0RF_1LC0RE_0RD0LA_0LB1LE_1RB1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3515.

Module TM3516.
Definition tm := TM_from_str "1LB0RE_1LC1LF_0RD0LA_0LF1LE_1RA0RC_1LC---".
Definition tm' := TM_from_str "1LB0RF_0RB1LC_1LD---_0RE0LA_0LC1LF_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3516.

Module TM3517.
Definition tm := TM_from_str "1LB0RE_1LC0LF_0RD0LA_0LB1LE_1RA0RC_0RA---".
Definition tm' := TM_from_str "1LB0RF_0RB1LC_1LD---_0RE0LA_0LC1LF_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3517.

Module TM3518.
Definition tm := TM_from_str "1LB1LD_1LC0LB_0RD0LA_1RF1LE_0RA---_1LC0RC".
Definition tm' := TM_from_str "1LB1LD_1LC0LB_0RD0LA_1RF1LE_1RF---_1LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3518.

Module TM3519.
Definition tm := TM_from_str "1LB1LD_1LC0LB_0RD0LA_1RF1LE_0RA---_0RA0RC".
Definition tm' := TM_from_str "1LB1LD_1LC0LB_0RD0LA_1RF1LE_1RF---_0RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3519.

Module TM3520.
Definition tm := TM_from_str "1RB---_1RC0RD_1LC0RB_1LD0LE_1LB0LF_1LB1LA".
Definition tm' := TM_from_str "1RB---_1RC0RD_1LC0RB_1LD0LE_1LB0LF_1RE1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3520.

Module TM3521.
Definition tm := TM_from_str "1RB---_1RC1RF_1LC0LD_1RD0LE_0LD0RA_0RB---".
Definition tm' := TM_from_str "1RB1LD_1RC1RF_1LD0LE_0LE0RA_1RE0LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3521.

Module TM3522.
Definition tm := TM_from_str "1RB0LF_1RC1RA_1LC1RD_1RE1LD_---0RB_1RC1LA".
Definition tm' := TM_from_str "1RB0LF_1RC1RA_1LD1RD_1RE1LD_---0RB_1RC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3522.

Module TM3523.
Definition tm := TM_from_str "1RB1RF_1RC1LB_0LC0LD_---1LE_1RA1LF_1RA0RB".
Definition tm' := TM_from_str "1RB1RF_1RC1LB_0LC0LD_---1LE_0RE1LF_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3523.

Module TM3524.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RC1RD_0RF1RE_1LB1RE_0RA---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0RC1RD_0RF1LE_1LB1RE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3524.

Module TM3525.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RC1RD_0RF1RE_1LB1LC_0RA---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0RC1RD_0RF1LE_1LB1RE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3525.

Module TM3526.
Definition tm := TM_from_str "1RB0RE_1RC1LB_0LC1RD_0LB1RA_0RF0LD_0RC---".
Definition tm' := TM_from_str "1RB0RE_1RC1LB_0LC1RD_0LB1RA_0RF0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3526.

Module TM3527.
Definition tm := TM_from_str "1RB0RE_1RC1LB_0LC1RD_0LB1RA_0RF0LC_0RC---".
Definition tm' := TM_from_str "1RB0RE_1RC1LB_0LC1RD_0LB1RA_0RF0LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3527.

Module TM3528.
Definition tm := TM_from_str "1RB0LB_1RC0LA_1LB0RD_0RE---_0LA0RF_1RE0RE".
Definition tm' := TM_from_str "1RB0LB_1RC0LA_1LB1RD_1LE---_0LA0RF_1RE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3528.

Module TM3529.
Definition tm := TM_from_str "1LB0RD_1LC1LA_1RB1LF_0LE1RA_1LE0LB_1RD---".
Definition tm' := TM_from_str "1LB0RD_1LC1LA_0RD1LF_0LE1RA_1LE0LB_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3529.

Module TM3530.
Definition tm := TM_from_str "1LB0RD_1LC1LA_1RB1LE_0LE1RA_1RD1LF_---0LB".
Definition tm' := TM_from_str "1LB0RD_1LC1LA_0RD1LE_0LE1RA_1RD1LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3530.

Module TM3531.
Definition tm := TM_from_str "1LB0RE_1LC0RD_1RB0LA_1RB1LE_0LF---_0LB1LD".
Definition tm' := TM_from_str "1LB0RF_1LC0RE_0RD0LA_0LB1LE_1RB1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3531.

Module TM3532.
Definition tm := TM_from_str "1LB0LB_1LC0RD_1RB0LA_1RB1LE_0LF---_0LB1LD".
Definition tm' := TM_from_str "1LB0RF_1LC0RE_0RD0LA_0LB1LE_1RB1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3532.

Module TM3533.
Definition tm := TM_from_str "1RB1RE_1RC0LD_1LB---_0LE1LD_1RF0RA_1RA0LA".
Definition tm' := TM_from_str "1RB1RE_1RC0LD_1LB---_0LE1LD_1RF0RA_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3533.

Module TM3534.
Definition tm := TM_from_str "1LB0LB_1LC0RD_1RB0LE_1RA1RB_0LF---_1LB1LF".
Definition tm' := TM_from_str "1LB1LA_1LC0RD_1RB0LF_0RE0LD_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3534.

Module TM3535.
Definition tm := TM_from_str "1LB1LA_1LC0RD_1RB0LE_0RF1RB_0LA---_1RB0RF".
Definition tm' := TM_from_str "1LB1LA_1LC0RD_1RB0LF_0RE0LD_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3535.

Module TM3536.
Definition tm := TM_from_str "1RB0RD_1RC0LD_1LB0RF_0RE0LB_0LC0RF_1RA---".
Definition tm' := TM_from_str "1RB0RE_1RC0LE_0LD0RF_1LB1RD_0RC0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3536.

Module TM3537.
Definition tm := TM_from_str "1RB0RA_1RC0RD_1LB---_1RA1LE_0LD1LF_1LD0LF".
Definition tm' := TM_from_str "1RB0RA_0RC0RE_1LD---_0LE1LF_1RA1LD_1LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3537.

Module TM3538.
Definition tm := TM_from_str "1RB---_1RC0RD_1LB0RA_1RF0LE_1RD0LD_1LD0RB".
Definition tm' := TM_from_str "1RB---_1RC0RE_1RD0RA_1LE0RB_1RD0LF_1RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3538.

Module TM3539.
Definition tm := TM_from_str "1LB0LB_1LC1RD_1RB0LA_0LF1LE_1RF0LD_---0RC".
Definition tm' := TM_from_str "1LB0LB_1LC1RD_0RD0LA_0LF1LE_1RB0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3539.

Module TM3540.
Definition tm := TM_from_str "1LB0LB_1LC1RD_1RB0LA_0LF1LE_1RB0LD_---0RE".
Definition tm' := TM_from_str "1LB0LB_1LC1RD_0RD0LA_0LF1LE_1RB0LD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3540.

Module TM3541.
Definition tm := TM_from_str "1LB1LA_1LC1RD_1RB0LF_1LE0LE_1RB0RE_0LA---".
Definition tm' := TM_from_str "1LB1LA_1LC0RD_1RB0LF_0RE0LD_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3541.

Module TM3542.
Definition tm := TM_from_str "1LB1RA_1LC1LD_1RA---_1LF1LE_1RF0LB_1LA0RF".
Definition tm' := TM_from_str "1LB1RA_0LC1LE_1RD---_1LA0RD_1LD1LF_1RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3542.

Module TM3543.
Definition tm := TM_from_str "1LB1RA_1LC0LD_1RA0LF_1RE1LD_0RD0RA_---1LB".
Definition tm' := TM_from_str "1LB1RA_1LC0LD_1RA0LF_1RE1LD_1RE0RA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3543.

Module TM3544.
Definition tm := TM_from_str "1RB0LB_1RC1LB_1LA1RD_1RE0RF_---0RB_1LA1RF".
Definition tm' := TM_from_str "1RB0LB_1RC1LB_0LD1RE_1LA1RD_1RF0RD_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3544.

Module TM3545.
Definition tm := TM_from_str "1LB0RC_1LC---_1RA1LD_1RE1LF_0RA0RD_0LD1RC".
Definition tm' := TM_from_str "1LB0RC_1LC---_1RA1LD_1RE1LF_0RA0RD_0LD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3545.

Module TM3546.
Definition tm := TM_from_str "1LB0RC_1LC0LF_1RA1LD_0LE---_0LA1LC_1LA0LA".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_1RA1LD_0LE---_0LA1LC_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3546.

Module TM3547.
Definition tm := TM_from_str "1RB0LC_1RC0RB_1LA0LD_0LE0RA_1RA0LF_1LA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RB_1LA0LD_0LE0RA_1RA1LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3547.

Module TM3548.
Definition tm := TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RA_0RA0RF_0RA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RA_0RA1RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3548.

Module TM3549.
Definition tm := TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RF_0RA0RE_0RE---".
Definition tm' := TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1RF_0RA0RE_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3549.

Module TM3550.
Definition tm := TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RF_0RA0RE_0LE---".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0LC_1RB0LC_1RF0RA_0RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3550.

Module TM3551.
Definition tm := TM_from_str "1RB0LD_1RC1RF_1LA1LE_0LC1RE_0LB0RE_0RB---".
Definition tm' := TM_from_str "1RB0LD_1RC1RE_1LA1LF_0LC1RE_0RB---_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3551.

Module TM3552.
Definition tm := TM_from_str "1RB0LD_1RC0RA_1LA1RF_0LA0RE_1LD---_0RA0RD".
Definition tm' := TM_from_str "1RB0LD_1RC0LC_1LA1RF_0LA0RE_1LD---_0RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3552.

Module TM3553.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LA1RF_0LE1RC_1RA0RE_---1RD".
Definition tm' := TM_from_str "1RB0LD_1LC1RF_---1RD_0LF1RE_1LA1RC_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3553.

Module TM3554.
Definition tm := TM_from_str "1RB0LD_1RC0RE_1LA0LF_1LA1LC_1RF1LB_---0RB".
Definition tm' := TM_from_str "1RB0LD_1RC0RE_1LA0LF_1LA1LC_1RF1RC_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3554.

Module TM3555.
Definition tm := TM_from_str "1RB0LD_1RC1RA_1LA0RE_0LC1LC_0RA0RF_0LD---".
Definition tm' := TM_from_str "1RB0LD_1RC1RA_1LA0RE_0LC1LC_0RA0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3555.

Module TM3556.
Definition tm := TM_from_str "1LB0RD_1LC1LA_1RA0LE_1RB1RC_0LF1LC_---1RA".
Definition tm' := TM_from_str "1LB0RD_1LC1LA_1RA0LE_1RB1RC_1LF1LC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3556.

Module TM3557.
Definition tm := TM_from_str "1LB0RD_1LC1LA_1RA0LE_0RF1RC_0LA0RC_0LC---".
Definition tm' := TM_from_str "1LB---_1LC1LD_1RD0LF_1LB0RE_1RA1RC_0LD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3557.

Module TM3558.
Definition tm := TM_from_str "1RB0LD_1RC0LA_1LA0RE_1LB0RC_1RF---_0RB0RA".
Definition tm' := TM_from_str "1RB0LD_1RC0LA_1LD0RE_1LB0LD_1RF---_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3558.

Module TM3559.
Definition tm := TM_from_str "1LB0RD_1LC1RA_1RA1LF_1LE0RB_0LA0RC_1LD---".
Definition tm' := TM_from_str "1LB0RD_1LC1RA_1RA1LF_1LE0RB_0LA1LD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3559.

Module TM3560.
Definition tm := TM_from_str "1LB0RD_1LC1RA_1RA0LF_1LE0RB_0LA1LD_1RD---".
Definition tm' := TM_from_str "1LB0RD_1LC1RA_1RA1LF_1LE0RB_0LA1LD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3560.

Module TM3561.
Definition tm := TM_from_str "1RB0LD_1RC0RE_1LA1RD_0LE1LA_0LA0RF_0RB---".
Definition tm' := TM_from_str "1RB0LD_1RC0RE_1LC1RD_0LE1LA_0LA0RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3561.

Module TM3562.
Definition tm := TM_from_str "1LB0RD_1LC1LB_1RA1LE_1RC1RA_0LB0LF_0RB---".
Definition tm' := TM_from_str "1LB0RD_1LC1LB_1RA1LE_1RC1RA_0LB1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3562.

Module TM3563.
Definition tm := TM_from_str "1RB0LD_1RC1RB_1LA1LE_---1LA_1LC0RF_0LE1RE".
Definition tm' := TM_from_str "1RB0LD_1RC1RB_1LA1LE_---1LA_1LC0RF_0LF1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3563.

Module TM3564.
Definition tm := TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LA_0RB0RF_0RA---".
Definition tm' := TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LA_0RB0RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3564.

Module TM3565.
Definition tm := TM_from_str "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1LC0LA_---0RB".
Definition tm' := TM_from_str "1RB1LD_1RC1RB_1LA0LF_0RD1LE_1LC0LA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3565.

Module TM3566.
Definition tm := TM_from_str "1RB1LD_1RC0LA_1LA0RB_1LF1LE_0RC1RB_---0LB".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1LD0RB_0RC1LE_1LF0LD_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3566.

Module TM3567.
Definition tm := TM_from_str "1RB1LD_1RC0LE_1LA0LF_---1LE_0LC1RA_0LC0RA".
Definition tm' := TM_from_str "1RB1LD_1RC1RB_1LA0LF_---1RE_0LC1LE_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3567.

Module TM3568.
Definition tm := TM_from_str "1RB1LD_1RC1RB_1LA0LF_---1LE_0LC1LE_0LC0RA".
Definition tm' := TM_from_str "1RB1LD_1RC1RB_1LA0LF_---1RE_0LC1LE_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3568.

Module TM3569.
Definition tm := TM_from_str "1RB1LD_1RC1RB_1LA0LF_---1LE_0LC1RA_0LC0RA".
Definition tm' := TM_from_str "1RB1LD_1RC1RB_1LA0LF_---1RE_0LC1LE_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3569.

Module TM3570.
Definition tm := TM_from_str "1RB1LD_1RC1RB_1LA0LF_1LC1LE_0RA0LA_---0RB".
Definition tm' := TM_from_str "1RB1LD_1RC1RB_1LA0LF_0RD1LE_1LC0LA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3570.

Module TM3571.
Definition tm := TM_from_str "1LB1RD_1LC1LF_1RA0LB_1RA0LE_---1RF_0RA1LD".
Definition tm' := TM_from_str "1LB1RE_1LC1LD_0RD0LB_0RA1LE_1RA0LF_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3571.

Module TM3572.
Definition tm := TM_from_str "1LB1RD_1LC1LB_1RA1LF_0RA0LE_---1LC_1LD0LB".
Definition tm' := TM_from_str "1LB1RD_1LC1LB_1RA1LF_0RA1LE_---0RF_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3572.

Module TM3573.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA0RF_1RF0RE_1LF---_0RA0LA".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD1LB_1RE---_1LF0RD_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3573.

Module TM3574.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA0RF_1RF0RE_1RD---_0RA0LA".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1RD1LB_1RE---_1LF0RD_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3574.

Module TM3575.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA1LF_0RC0RE_1RA---_0LD0LA".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA1LF_0RC0RE_0LD---_0LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3575.

Module TM3576.
Definition tm := TM_from_str "1LB1RD_1LC0RA_1RA0LB_0RE1RB_1LA1RF_---0RA".
Definition tm' := TM_from_str "1LB1RD_1LC0RA_1RA0LB_0RE1RB_1LA1RF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3576.

Module TM3577.
Definition tm := TM_from_str "1LB1RD_1LC1LC_1RA1LE_0RA0LB_0LB1LF_---1LD".
Definition tm' := TM_from_str "1LB1RD_1LC1LC_1RA1LE_0RA0LB_1RF1LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3577.

Module TM3578.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LB0LF_---1LB".
Definition tm' := TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LB1LF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3578.

Module TM3579.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF0RD_---1LC".
Definition tm' := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF0RD_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3579.

Module TM3580.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0LB_---1LB".
Definition tm' := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF0LB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3580.

Module TM3581.
Definition tm := TM_from_str "1LB1RD_1LC1RE_1RA0LE_0RA0RB_0RA1LF_---0LA".
Definition tm' := TM_from_str "1LB1RD_1LC1RE_1RA0LE_0LB0RB_0RA1LF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3581.

Module TM3582.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LD0LF_---1RA".
Definition tm' := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LD1LF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3582.

Module TM3583.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0LA0RF_---1LA".
Definition tm' := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0LA1RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3583.

Module TM3584.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_0LF1RE_---1LB".
Definition tm' := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LF1RE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3584.

Module TM3585.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LF1LB_---1RC".
Definition tm' := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LF1RE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3585.

Module TM3586.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LF1LB_---0RB".
Definition tm' := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LF1RE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3586.

Module TM3587.
Definition tm := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_0LF1LB_---1LB".
Definition tm' := TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LF1RE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3587.

Module TM3588.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA1RE_1RF0RA_1LE0LD_1RC---".
Definition tm' := TM_from_str "1LB1LB_1LC0LB_1RD0RA_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3588.

Module TM3589.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA1RE_1RF0RA_0LD0LD_1RC---".
Definition tm' := TM_from_str "1LB1LB_1LC0LB_1RD0RA_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3589.

Module TM3590.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA1RE_1RF0RA_1LC0LD_1RC---".
Definition tm' := TM_from_str "1LB1LB_1LC0LB_1RD0RA_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3590.

Module TM3591.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_0LA0RD_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1RA0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3591.

Module TM3592.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA1RE_1RC0RA_1RF0LD_0LE---".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA1RE_1RC0RA_0RF0LD_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3592.

Module TM3593.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA1RE_1RF0RA_0LD0LC_1RC---".
Definition tm' := TM_from_str "1LB1LB_1LC0LB_1RD0RA_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3593.

Module TM3594.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_1RC1RE_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LD0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3594.

Module TM3595.
Definition tm := TM_from_str "1RB1LD_1RC0RE_1LA0LE_1LC0LA_1LF0RE_0RD---".
Definition tm' := TM_from_str "1RB---_1RC0RF_1LD0LF_1RB1LE_1LC0LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3595.

Module TM3596.
Definition tm := TM_from_str "1RB1LD_1RC---_1LA0LE_1LF0LA_0LA0RE_1RE0LB".
Definition tm' := TM_from_str "1LB1RA_0RC1LE_1LD0RC_1RA---_1LF0LB_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3596.

Module TM3597.
Definition tm := TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RF0RA_---1LB_0LE1LA".
Definition tm' := TM_from_str "1LB1RD_0LC0LE_1RD0RA_1RE0RA_0LF1LA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3597.

Module TM3598.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_1RF1RB_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LE0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3598.

Module TM3599.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0RC1RB_1LC---".
Definition tm' := TM_from_str "1RB0RE_1RC0RB_1LD1LA_1RB1LE_1LF0LD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3599.

Module TM3600.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_0RC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3600.

Module TM3601.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_0RA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3601.

Module TM3602.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA0LD_1RE0RA_1RF---_1RC0RA".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA0LD_1RE0RA_1RF---_1RC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3602.

Module TM3603.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LE0LA_1LF---_1LA0LA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LE0LA_1LF---_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3603.

Module TM3604.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1RF---_1LA1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA1LE_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3604.

Module TM3605.
Definition tm := TM_from_str "1RB1LD_1RC---_1LA1RC_1LE0LA_1RF0LB_1LB0RF".
Definition tm' := TM_from_str "1LB1RA_0RC1LE_1LD0RC_1RA---_1LF0LB_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3605.

Module TM3606.
Definition tm := TM_from_str "1RB1LD_1RC---_1LA1RC_1LE0LA_1RF0LB_0LA0RF".
Definition tm' := TM_from_str "1LB1RA_0RC1LE_1LD0RC_1RA---_1LF0LB_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3606.

Module TM3607.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LA1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA1LE_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3607.

Module TM3608.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LA1RA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LE0LA_1LF---_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3608.

Module TM3609.
Definition tm := TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LC---_1RA0RF".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LC---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3609.

Module TM3610.
Definition tm := TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_1RF1RB_---0RA".
Definition tm' := TM_from_str "1RB1LD_1LC1RE_1LA1RC_0LC0LA_1RF1RB_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3610.

Module TM3611.
Definition tm := TM_from_str "1RB1RD_1RC0LA_1LA0RB_1LF1LE_1RE1LB_---0LD".
Definition tm' := TM_from_str "1RB1RE_1RC0LA_1LD0RB_1RD1LB_1LF1LD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3611.

Module TM3612.
Definition tm := TM_from_str "1RB1RD_1RC0LA_1LA0RB_1LF1LE_0LA1LB_---0LD".
Definition tm' := TM_from_str "1RB1RE_1RC0LA_1LD0RB_1RD1LB_1LF1LD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3612.

Module TM3613.
Definition tm := TM_from_str "1LB1LD_1LC0LA_1RA0LF_0LE0RD_1RC0LA_0LA---".
Definition tm' := TM_from_str "1LB1LD_1LC0LA_1RA0LF_0LE0RD_1RC0LA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3613.

Module TM3614.
Definition tm := TM_from_str "1LB1LD_1LC0RD_1RA0LE_1RA1RB_0LF---_0RA1LA".
Definition tm' := TM_from_str "1LB1LD_1LC0RD_1RB0LE_1RA1RB_0LF---_0RA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3614.

Module TM3615.
Definition tm := TM_from_str "1RB1LA_1RC0LD_0LA0RC_0LF0LE_0RF1LB_1LB---".
Definition tm' := TM_from_str "1RB1LA_1RC0LD_0LA0RC_0LF0LE_0RF0RD_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3615.

Module TM3616.
Definition tm := TM_from_str "1RB1LA_1RC0LD_0LA0RC_0LF0LE_1RA0RD_1LB---".
Definition tm' := TM_from_str "1RB1LA_1RC0LD_0LA0RC_0LF0LE_0RF0RD_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3616.

Module TM3617.
Definition tm := TM_from_str "1RB0LD_1RC---_0LA1RE_1RE1LD_1RB0RF_1LC1RF".
Definition tm' := TM_from_str "1RB0RF_1RC---_0LD1RA_0LE0RC_1RA1LE_1LC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3617.

Module TM3618.
Definition tm := TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD---_1LA0RE".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_0LD1LA_1LE---_0LF0LD_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3618.

Module TM3619.
Definition tm := TM_from_str "1RB1LD_1RC1RA_0LA0RA_0RC0LE_1RC0LF_---0LA".
Definition tm' := TM_from_str "1RB1LD_1RC1RA_0LA0RA_0RC0LE_1LD0LF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3619.

Module TM3620.
Definition tm := TM_from_str "1RB1LD_1RC0RD_0LA0RB_1LE1LC_0LF0LA_1LA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RD_0LA0RB_1LE1LC_0LF0RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3620.

Module TM3621.
Definition tm := TM_from_str "1LB1RD_1LC1RB_0RA0LE_---1RA_1RF1LE_0LB0RB".
Definition tm' := TM_from_str "1LB1RD_1LC1RB_0RA0LE_---1RA_1RF1LE_1LC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3621.

Module TM3622.
Definition tm := TM_from_str "1LB1LD_1LC0RD_0RA0LE_1RA1RB_0LF---_0RA1LA".
Definition tm' := TM_from_str "1LB1LD_1LC0RD_1RB0LE_1RA1RB_0LF---_0RA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3622.

Module TM3623.
Definition tm := TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RB1RE_0RF0LE_0LC---".
Definition tm' := TM_from_str "1RB1LA_0LA1RC_1RB0RD_0RB1RE_0RF0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3623.

Module TM3624.
Definition tm := TM_from_str "1RB1LC_1LA1RC_0LD0LA_1LE0RE_0RF1RA_---1RA".
Definition tm' := TM_from_str "1RB1LC_1LA1RC_0LD0LA_1LE0RE_1RF1RA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3624.

Module TM3625.
Definition tm := TM_from_str "1RB1LC_1LA1RC_0LD0LA_1LE0RE_0RF0LA_---1RA".
Definition tm' := TM_from_str "1RB1LC_1LA1RC_0LD0LA_1LE0RE_1RF1RA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3625.

Module TM3626.
Definition tm := TM_from_str "1RB1LC_1LA0RE_0LD---_0RA0LF_0RE1RD_1LD---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RA0LD_0RA0LF_0RE1RD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3626.

Module TM3627.
Definition tm := TM_from_str "1RB1LC_1LA0RE_0LD0LF_0RA0LF_0RE1RD_1LC---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RA0LD_0RA0LF_0RE1RD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3627.

Module TM3628.
Definition tm := TM_from_str "1RB1LC_1LA0LC_0LD1RE_0RA0LF_0RE1RD_1LD---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RA0LD_0RA0LF_0RE1RD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3628.

Module TM3629.
Definition tm := TM_from_str "1RB0LC_1LA0RD_1LA0LA_1RE0RD_1RA0RF_0RD---".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LA0LA_1RE0RD_1RA1RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3629.

Module TM3630.
Definition tm := TM_from_str "1RB0LC_1LA0RD_1LA1LB_0RE1RF_---1LF_1RC0LA".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LA1LB_0RE1LD_---1RF_1RC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3630.

Module TM3631.
Definition tm := TM_from_str "1RB0LC_1LA1RD_1LB0LB_0LF1LE_1RB0LD_---0RE".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LB0LB_0LF1LE_1RF0LD_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3631.

Module TM3632.
Definition tm := TM_from_str "1RB0LC_1LA0RD_1LB0LA_0LF1RE_0RD0RF_0LA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LB0RD_0LF1RE_0RD0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3632.

Module TM3633.
Definition tm := TM_from_str "1RB0LC_1LA0RD_1LB0LB_1RB1LE_0LF---_0LB1LD".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LB0RE_1RB1LE_0LF---_0LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3633.

Module TM3634.
Definition tm := TM_from_str "1RB0LC_1LA0RE_0LD0RC_1LA0LD_0RF---_1RA1RF".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RD0RD_1LA0LD_0RF---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3634.

Module TM3635.
Definition tm := TM_from_str "1RB0LC_1LA0RE_0LD1LA_1LA0LD_0RF---_1RA1RF".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RD0RD_1LA0LD_0RF---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3635.

Module TM3636.
Definition tm := TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RA0RA_0RF---_1RA1RF".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RD0RD_1LA0LD_0RF---_1RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3636.

Module TM3637.
Definition tm := TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RE_0LA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LF_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3637.

Module TM3638.
Definition tm := TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RA_0LA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RC0LF_1RB0RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3638.

Module TM3639.
Definition tm := TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LB1LD_1RA0RD".
Definition tm' := TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1RF_1RD1LE_1RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3639.

Module TM3640.
Definition tm := TM_from_str "1RB0LB_1LA1LC_1LA1RD_1LE1RE_0RF1RA_---1RC".
Definition tm' := TM_from_str "1RB0LC_1LA1LC_1LA1RD_0LB1RE_0RF1RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3640.

Module TM3641.
Definition tm := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0RA1LE_1LF0LA_---0LC".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_1LF0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3641.

Module TM3642.
Definition tm := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0LD1LE_1LF0LA_---1LA".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0LD1LE_1LF0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3642.

Module TM3643.
Definition tm := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0RA1LE_0LF0LA_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_0LF0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3643.

Module TM3644.
Definition tm := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0RA1LE_0LF0LA_---0LC".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_1RB1LE_0LF0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3644.

Module TM3645.
Definition tm := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0LD1LE_0LF0LA_---1RB".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0LD1LE_1LF0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3645.

Module TM3646.
Definition tm := TM_from_str "1RB1LA_1LA1RC_0RC0RD_1LE1RD_0LF0LA_---1RD".
Definition tm' := TM_from_str "1RB1LA_1LA1RC_0RC0RD_1LE1RE_1LF1RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3646.

Module TM3647.
Definition tm := TM_from_str "1RB0LD_0LB1RC_0LC1RD_1LE1RF_---1LA_0RB0RA".
Definition tm' := TM_from_str "1RB0LE_0LB1RC_1LD1RE_---1LA_1LD1RF_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3647.

Module TM3648.
Definition tm := TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0LB---".
Definition tm' := TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3648.

Module TM3649.
Definition tm := TM_from_str "1LB1RC_0RB1RA_1LD0RE_0LD0LA_1RF0RC_1LA---".
Definition tm' := TM_from_str "1LB1RC_0RB1RA_1LD0RE_0LD0LA_1RF0RC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3649.

Module TM3650.
Definition tm := TM_from_str "1RB0RA_1LB1LC_1LD1LD_0LE1LF_1LF0LD_1RA---".
Definition tm' := TM_from_str "1RB0RA_1LB1LC_1RB1LD_0LE1LF_1LF0LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3650.

Module TM3651.
Definition tm := TM_from_str "1RB0RA_1LB1LC_1LD0RB_0LE1LF_1LF0LD_1RA---".
Definition tm' := TM_from_str "1RB0RA_1LB1LC_1RB1LD_0LE1LF_1LF0LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3651.

Module TM3652.
Definition tm := TM_from_str "1RB1LA_1LB0RC_1LD1RC_1LF1LE_1LA0LA_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LB0RC_1LD1RC_1LF1LE_1RA0LA_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3652.

Module TM3653.
Definition tm := TM_from_str "1RB1LA_1LB0RC_1LD1RC_1LF1LE_1LA0LA_---0LC".
Definition tm' := TM_from_str "1RB1LA_1LB0RC_1LD1RC_1LF1LE_1RA0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3653.

Module TM3654.
Definition tm := TM_from_str "1LB0RA_1RB0LC_1LE0RD_1RA0LC_1LD0LF_0LD---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA0LF_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3654.

Module TM3655.
Definition tm := TM_from_str "1RB1RC_1LB0RC_0RB1LD_0LE---_1RC0LF_1LA0LA".
Definition tm' := TM_from_str "1RB0RD_1LB0RC_0RB1LD_0LE---_1RC0LF_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3655.

Module TM3656.
Definition tm := TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RD1RA_1RA0RF_---1RA".
Definition tm' := TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RD1RA_1RA1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3656.

Module TM3657.
Definition tm := TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RA_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RE_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3657.

Module TM3658.
Definition tm := TM_from_str "1RB1LC_1LB1RA_---0LD_0RA0LE_0LF0RE_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RE_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3658.

Module TM3659.
Definition tm := TM_from_str "1RB1LC_1LB1RA_---0LD_0RA0LE_0LF0RA_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RE_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3659.

Module TM3660.
Definition tm := TM_from_str "1RB0LC_1LB1LA_0LD0LA_1RD0RE_---0RF_0RB0RF".
Definition tm' := TM_from_str "1RB0LC_1LB1LA_0LD0LA_1RD1RE_---1LF_0RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3660.

Module TM3661.
Definition tm := TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA0LF_1LD0RB_0LA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA0LF_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3661.

Module TM3662.
Definition tm := TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA0LF_1LD0RA_0LA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA0LF_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3662.

Module TM3663.
Definition tm := TM_from_str "1RB0LD_0LC1LD_---1RD_1LA1RE_0LB1RF_0RC1RA".
Definition tm' := TM_from_str "1RB0LC_1LA1LC_1LA1RD_0LB1RE_0RF1RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3663.

Module TM3664.
Definition tm := TM_from_str "1RB0LB_0LC1RF_1LE1RD_0RB0RA_---1LA_0LC1RC".
Definition tm' := TM_from_str "1RB0LB_0LC1RE_1LF1RD_0LB0RA_0RB1RC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3664.

Module TM3665.
Definition tm := TM_from_str "1RB0LB_0LC1RF_1LE1RD_0RB0RA_---1LA_0RB1RC".
Definition tm' := TM_from_str "1RB0LB_0LC1RE_1LF1RD_0LB0RA_0RB1RC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3665.

Module TM3666.
Definition tm := TM_from_str "1RB0LC_0LC---_0LE1RD_0RC0RF_1RC1LE_1LE0RA".
Definition tm' := TM_from_str "1RB0LC_0LC---_0LE1RD_0RC0RE_1LF0RA_1RC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3666.

Module TM3667.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA1RD_1LC0RE_0RD0LE_0LB0RC".
Definition tm' := TM_from_str "1RB0LF_0LC---_0LA1RD_1LC0RE_0RD0LE_0LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3667.

Module TM3668.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA1RD_1LC0RE_0RD0LE_0LB1RB".
Definition tm' := TM_from_str "1RB0LF_0LC---_0LA1RD_1LC0RE_0RD0LE_0LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3668.

Module TM3669.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA1RD_1LC0RE_0RD1LC_0LB0RC".
Definition tm' := TM_from_str "1RB0LF_0LC---_0LA1RD_1LC0RE_0RD0LE_0LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3669.

Module TM3670.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1RA1RD_1LC1LA_0RF---_0LC1RC".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RA1RC_0RF---_0LD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3670.

Module TM3671.
Definition tm := TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0RB---".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3671.

Module TM3672.
Definition tm := TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0RB---".
Definition tm' := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0LC0LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3672.

Module TM3673.
Definition tm := TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0RB---".
Definition tm' := TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LA1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3673.

Module TM3674.
Definition tm := TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0RB---".
Definition tm' := TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LD0LF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3674.

Module TM3675.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0LD_1LB0RD_0LB0RC".
Definition tm' := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0LD_1LB0RD_0LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3675.

Module TM3676.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0LD_1LB0RD_0LB1RB".
Definition tm' := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0LD_1LB0RD_0LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3676.

Module TM3677.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LB_1LB0RD_0LB1RD".
Definition tm' := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0LD_1LB0RD_0LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3677.

Module TM3678.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LB_1LB0RD_0LB0RC".
Definition tm' := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0LD_1LB0RD_0LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3678.

Module TM3679.
Definition tm := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LB_1LB0RD_0LB1RB".
Definition tm' := TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0LD_1LB0RD_0LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3679.

Module TM3680.
Definition tm := TM_from_str "1RB0LF_0LC0RD_1LE1RD_1LE0LA_1LA0RE_0LB---".
Definition tm' := TM_from_str "1RB0LF_0LC0RD_1LE1RD_1LE0RE_1LA0RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3680.

Module TM3681.
Definition tm := TM_from_str "1RB0RB_0LC1RA_1LA1RD_1LE0LC_0LF0LD_1RC---".
Definition tm' := TM_from_str "1RB0RB_0LC1RA_1LA1RD_1LE0LC_1LF0LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3681.

Module TM3682.
Definition tm := TM_from_str "1RB0LD_0LC1RC_---1RD_1LE1RF_---1LA_0RB0RA".
Definition tm' := TM_from_str "1RB0LE_1LC1RD_---1LA_---1RE_1LC1RF_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3682.

Module TM3683.
Definition tm := TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1RB0LF".
Definition tm' := TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3683.

Module TM3684.
Definition tm := TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1RB0LD".
Definition tm' := TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1LD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3684.

Module TM3685.
Definition tm := TM_from_str "1RB1RF_0LC1RE_1LC1LD_1LA0LA_0RB0RE_0LD---".
Definition tm' := TM_from_str "1RB---_0LC1RE_1LC1LD_1LA0LF_0RB0RE_1LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3685.

Module TM3686.
Definition tm := TM_from_str "1RB1RC_0LC0RE_---1LD_1LA0LD_1LB1RF_0RE0RF".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_---1LD_1LA0LD_1LB1RF_0RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3686.

Module TM3687.
Definition tm := TM_from_str "1RB0LD_0LC0LE_---1LD_1LA0LD_1LB1RF_0RE0RF".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_---1LD_1LA0LD_1LB1RF_0RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3687.

Module TM3688.
Definition tm := TM_from_str "1RB1RC_0LC0LE_---1LD_1LA0LD_1LB1RF_0RE0RF".
Definition tm' := TM_from_str "1RB0LD_0LC0RE_---1LD_1LA0LD_1LB1RF_0RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3688.

Module TM3689.
Definition tm := TM_from_str "1LB0LE_0RC1LB_0RF1RD_1RA1LA_1LD1RB_---1RC".
Definition tm' := TM_from_str "1LB0LE_0RC0RD_0RF1RD_1RA1LA_1LD1RB_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3689.

Module TM3690.
Definition tm := TM_from_str "1RB1RD_0LC1RF_0RE1LD_1RA0LC_1RE0RA_1LC---".
Definition tm' := TM_from_str "1RB1RC_1LA1RF_1RA0LD_0RE1LC_1RE0RA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3690.

Module TM3691.
Definition tm := TM_from_str "1RB1RD_0LC1RE_0RE1LD_1RA0LC_1LC1RF_---0RA".
Definition tm' := TM_from_str "1RB1RC_1LA1RE_1RA0LD_0RE1LC_1LD1RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3691.

Module TM3692.
Definition tm := TM_from_str "1LB0LD_0RC1LD_---1RD_1LA0RE_0RF1RB_0RA0LF".
Definition tm' := TM_from_str "1LB0LF_0RC1LF_---1LD_0RE1RB_0RA1RF_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3692.

Module TM3693.
Definition tm := TM_from_str "1LB0LD_0RC1LD_---1RD_1LA0RE_0RF1RB_0RA1LB".
Definition tm' := TM_from_str "1LB0LF_0RC1LF_---1LD_0RE1RB_0RA1RF_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3693.

Module TM3694.
Definition tm := TM_from_str "1LB0RB_0RC0RF_1LE1RD_1RB0LB_0LD0RA_0LC---".
Definition tm' := TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC0RB_0LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3694.

Module TM3695.
Definition tm := TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LB1LF_0RA0RE_0LD---".
Definition tm' := TM_from_str "1RB1RE_0LC0RC_1RE1LD_1LB1LF_0RA0RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3695.

Module TM3696.
Definition tm := TM_from_str "1RB---_0LC0RE_0LF1LD_1RB1LB_1RD0RD_1RB0LA".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LF1LD_1RB1LB_1RD0RD_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3696.

Module TM3697.
Definition tm := TM_from_str "1RB0LF_0LC0RE_0LA1LD_1RB1LB_1RD0RD_0RC---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LF1LD_1RB1LB_1RD0RD_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3697.

Module TM3698.
Definition tm := TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LA0LF_---1LE".
Definition tm' := TM_from_str "1RB0RF_0LC0RB_1RA1LD_0LC0LE_1LA0LF_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3698.

Module TM3699.
Definition tm := TM_from_str "1RB0RA_0LC0RA_0LE1LD_1LC0LF_1LA0RB_0LB---".
Definition tm' := TM_from_str "1RB0RA_0LC0RA_0LE1LD_1LC0LF_1LA0LE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3699.

Module TM3700.
Definition tm := TM_from_str "1RB0RB_0LC0RE_1RA1LD_1LC0LF_1LB1RB_---0RA".
Definition tm' := TM_from_str "1RB0RB_0LC0RE_1RA1LD_1LC0LF_1LB1RB_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3700.

Module TM3701.
Definition tm := TM_from_str "1RB1RA_0LC1RE_0RA1LD_1LC0LB_0RA0RF_---1RC".
Definition tm' := TM_from_str "1RB1RA_0LC1RE_0RA1LD_1LC0LB_0LF0RF_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3701.

Module TM3702.
Definition tm := TM_from_str "1LB0RB_0RC1LD_1RA1RD_0RE0LD_1LC1LF_0LE---".
Definition tm' := TM_from_str "1LB0RB_0RC1LF_1RA1RD_0RE0LD_1LC1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3702.

Module TM3703.
Definition tm := TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0RB_1LB---_0RD0RE".
Definition tm' := TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC---_0RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3703.

Module TM3704.
Definition tm := TM_from_str "1RB1RF_0LC1RF_0RA1LD_0LE0RA_1LB---_0RD0RE".
Definition tm' := TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC---_0RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3704.

Module TM3705.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RF1RD_0LE---_1RA1RC_0RE1RF".
Definition tm' := TM_from_str "1LB---_0RC1RB_1RE1RD_1RB1RA_1LF0LF_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3705.

Module TM3706.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RF1RD_0LE---_1RA1RC_0RE0LE".
Definition tm' := TM_from_str "1LB---_0RC1RB_1RE1RD_1RB1RA_1LF0LF_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3706.

Module TM3707.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RF1RD_0LE---_1RA1RC_0RE0LC".
Definition tm' := TM_from_str "1LB---_0RC1RB_1RE1RD_1RB1RA_1LF0LF_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3707.

Module TM3708.
Definition tm := TM_from_str "1LB0LA_0RC1LA_1RF1RD_1RE1RC_1LF---_1LA0RF".
Definition tm' := TM_from_str "1LB0LA_0RC1LA_1RF1RD_0RE1RC_0RF---_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3708.

Module TM3709.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RE1RD_1RE---_0RF0LF_1RA1RC".
Definition tm' := TM_from_str "1LB---_0RC1RB_1RE1RD_1RB1RA_1LF0LF_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3709.

Module TM3710.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RE1RD_1RE---_0RF1RE_1RA1RC".
Definition tm' := TM_from_str "1LB---_0RC1RB_1RE1RD_1RB1RA_1LF0LF_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3710.

Module TM3711.
Definition tm := TM_from_str "1RB1LA_0LC0RA_0RF1LD_1LE0LD_0RE1RC_---0RA".
Definition tm' := TM_from_str "1RB1LA_0LC0RA_---1LD_1LE0LD_0RE1RF_0RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3711.

Module TM3712.
Definition tm := TM_from_str "1RB0LB_0LC0RD_---1LD_1LE1RF_1RD1LF_0RA0RD".
Definition tm' := TM_from_str "1RB0LB_0LC1LD_---1LD_1LE1RF_1RD1LF_0RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3712.

Module TM3713.
Definition tm := TM_from_str "1LB0LD_0RC0LC_---1RD_1LE1RF_1LA0RF_0RA0LE".
Definition tm' := TM_from_str "1LB0LD_0RC0LC_---1RD_0LE0RF_1RF1LA_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3713.

Module TM3714.
Definition tm := TM_from_str "1RB1LA_0LC0LC_0LA1LD_1RE0RF_1RC0RD_---1LB".
Definition tm' := TM_from_str "1RB1LA_0LC0LC_0LA1LD_1RE1RF_1RC0RD_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3714.

Module TM3715.
Definition tm := TM_from_str "1LB0LD_0RC0LC_---1RD_1LE0RF_1RF1LA_0RA0LE".
Definition tm' := TM_from_str "1LB0LD_0RC0LC_---1RD_0LE1RF_1LA0RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3715.

Module TM3716.
Definition tm := TM_from_str "1RB0RE_0LC1RF_1LC0LD_1RA1LD_1LC1RE_---1RA".
Definition tm' := TM_from_str "1RB0RE_0LC1RF_0LE0LD_1RA1LD_1LC1RE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3716.

Module TM3717.
Definition tm := TM_from_str "1LB0LB_0RC0LA_1RE0RD_1LC---_0RF0LF_1RA1RC".
Definition tm' := TM_from_str "1LB---_0RC1RB_1RE1RD_1RB1RA_1LF0LF_0RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3717.

Module TM3718.
Definition tm := TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RB0LA_1RF---_1RA0RD".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_0RD0LA_0LB0RE_1RF---_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3718.

Module TM3719.
Definition tm := TM_from_str "1RB0RA_0LC0RF_0LD1RC_1LE1LD_1RF0LC_---1RA".
Definition tm' := TM_from_str "1RB0RA_0LC0RF_0LD1LD_1LE1LD_1RF0LC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3719.

Module TM3720.
Definition tm := TM_from_str "1RB0RA_0LC0RF_1LD1RC_0LE0LB_1RA---_1RA1RB".
Definition tm' := TM_from_str "1RB0RA_0LC0RF_1LD1RC_1LE0LB_1RF---_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3720.

Module TM3721.
Definition tm := TM_from_str "1LB1RB_0RC1LD_0LA1RC_0LB1LE_0LD0LF_0LB---".
Definition tm' := TM_from_str "1LB1RB_0RC1LD_0LA1RC_0LB1LE_0LD0LF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3721.

Module TM3722.
Definition tm := TM_from_str "1LB1LD_0RC0LA_1LA1RC_1LA0LE_0LF0RB_1LB---".
Definition tm' := TM_from_str "1LB1LD_0RC0LA_1LA1RC_1LA0LE_1LF0RB_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3722.

Module TM3723.
Definition tm := TM_from_str "1RB0LD_0LC0RB_1RA1LC_---1LE_1LF0LD_1LB0LD".
Definition tm' := TM_from_str "1RB0LD_0LC0RB_1RA1LC_---1LE_1LF0LD_1LB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3723.

Module TM3724.
Definition tm := TM_from_str "1RB0LD_0LC0RB_1RA1LC_0LF0LE_0RF1LA_1LA---".
Definition tm' := TM_from_str "1RB0LD_0LC0RB_1RA1LC_0LF0LE_0RF0RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3724.

Module TM3725.
Definition tm := TM_from_str "1RB0LD_0LC0RB_1RA1LC_0LF0LE_1RC0RD_1LA---".
Definition tm' := TM_from_str "1RB0LD_0LC0RB_1RA1LC_0LF0LE_0RF0RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3725.

Module TM3726.
Definition tm := TM_from_str "1LB0LD_0RC---_0RD1RC_1LE0RA_1LF1LD_1LA0RE".
Definition tm' := TM_from_str "1LB0LD_0RC---_0RD1RC_1LE0RA_1LF1LD_1LA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3726.

Module TM3727.
Definition tm := TM_from_str "1RB1RF_0LC0RD_0LD1LC_0RE0LD_1LF---_1RA0RA".
Definition tm' := TM_from_str "1RB1RF_0LC0RD_0LD1LC_1RE0LD_1RF---_1RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3727.

Module TM3728.
Definition tm := TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RA0LE_1RD1LA_---0LC".
Definition tm' := TM_from_str "1RB1RC_1LA0RF_---0LD_0LE1LD_1RA0LF_1RE1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3728.

Module TM3729.
Definition tm := TM_from_str "1RB0RF_0LC0RE_0LD1LC_1RA0LE_1RD1LA_---0LA".
Definition tm' := TM_from_str "1RB1RC_1LA0RF_---0LD_0LE1LD_1RA0LF_1RE1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3729.

Module TM3730.
Definition tm := TM_from_str "1RB0RE_0LC0RA_0LD1LC_1LA0LA_1RF1RF_0LB---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LD1LC_1LE0LE_1RB0RF_0RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3730.

Module TM3731.
Definition tm := TM_from_str "1RB0RE_0LC0RA_0LD1LC_1LA0LA_0RA1RF_0LB---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LD1LC_1LE0LE_1RB0RF_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3731.

Module TM3732.
Definition tm := TM_from_str "1RB0RE_0LC0RA_0LD1LC_1LA0LA_0RA0RF_0LE---".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LD1LC_1LE0LE_1RB0RF_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3732.

Module TM3733.
Definition tm := TM_from_str "1RB0RA_0LC0RE_1LD1LC_1RE0LF_---1RA_0LC1RF".
Definition tm' := TM_from_str "1RB0RA_0LC0RF_0LD1LD_1LE1LD_1RF0LC_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3733.

Module TM3734.
Definition tm := TM_from_str "1RB1RF_0LC1RE_1LD1LC_0RE1LB_---0RA_0RB0LA".
Definition tm' := TM_from_str "1RB1RF_0LC1RE_1LD1LC_0RE1LB_---0RA_0RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3734.

Module TM3735.
Definition tm := TM_from_str "1RB1RF_0LC1RE_1LD1LC_0RE1LB_---0RA_1LA0RB".
Definition tm' := TM_from_str "1RB1RF_0LC1RE_1LD1LC_0RE1LB_---0RA_0RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3735.

Module TM3736.
Definition tm := TM_from_str "1LB0LE_0RC0LF_1RD1RC_1LA0RC_1LD0LD_---0LD".
Definition tm' := TM_from_str "1LB0LE_0RC1LF_1RD1RC_1LA0RC_1LD0LD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3736.

Module TM3737.
Definition tm := TM_from_str "1LB0RC_0RC0LD_1RA1RB_0LE1LF_---1RC_1RC1LB".
Definition tm' := TM_from_str "1LB0LC_0RC0LD_1RA1RB_0LE1LF_---1RC_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3737.

Module TM3738.
Definition tm := TM_from_str "1LB0LA_0RC0RD_1LA1RB_---1RE_1RE1RF_1RC1RF".
Definition tm' := TM_from_str "1LB0LA_0RC0RD_1LA1RB_---1RE_1RE1LF_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3738.

Module TM3739.
Definition tm := TM_from_str "1LB0LA_0RC0RD_1LA1RB_---1RE_1RE1RF_1RC1LD".
Definition tm' := TM_from_str "1LB0LA_0RC0RD_1LA1RB_---1RE_1RE1LF_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3739.

Module TM3740.
Definition tm := TM_from_str "1LB0LA_0RC0RD_1LA1RB_---1RE_1RE1RF_1RC0RC".
Definition tm' := TM_from_str "1LB0LA_0RC0RD_1LA1RB_---1RE_1RE1RF_1RC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3740.

Module TM3741.
Definition tm := TM_from_str "1LB0LA_0RC0RE_0LD1RB_1LA---_0RF0LB_1RC1RE".
Definition tm' := TM_from_str "1LB0LA_0RC0RE_0LD1RB_1LA---_0RF0LD_1RC1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3741.

Module TM3742.
Definition tm := TM_from_str "1LB0LA_0RC0RE_1RD1RB_1LA0RC_---1RF_1RF1RC".
Definition tm' := TM_from_str "1LB0LA_0RC0RE_1RD1RB_1LA0LC_---1RF_1RF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3742.

Module TM3743.
Definition tm := TM_from_str "1RB0RA_0LC0LE_1RD1LB_1RA---_0RB1LF_1LF1LC".
Definition tm' := TM_from_str "1RB0RA_0LC0LE_1RD1LB_1RA---_1RD1LF_1LF1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3743.

Module TM3744.
Definition tm := TM_from_str "1LB1RD_0RC0LE_1RD0LB_0RE---_1RF0LC_1RA1RE".
Definition tm' := TM_from_str "1LB1RC_0RA0LD_0RD---_1RE0LF_1RA1RD_1RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3744.

Module TM3745.
Definition tm := TM_from_str "1LB1RC_0RC1LD_1RA0RB_0LE---_1LF1LE_0RA0RE".
Definition tm' := TM_from_str "1LB1RC_0RC1LD_1RA0RB_0LE---_1LF1LE_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3745.

Module TM3746.
Definition tm := TM_from_str "1LB1LE_0RC0LB_1RD1RA_0RA1RA_0LF0LE_---1RC".
Definition tm' := TM_from_str "1LB1LF_0RC0LB_1RD1RA_0RA1LE_---1RC_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3746.

Module TM3747.
Definition tm := TM_from_str "1LB0LF_0RC0LD_1RB1RA_1LE0LC_1RB1LA_---0RD".
Definition tm' := TM_from_str "1LB1LF_0RC0LD_1RB1RA_1LE0LC_1RB1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3747.

Module TM3748.
Definition tm := TM_from_str "1LB0LF_0RC0LD_1RB1RA_1LE0LC_1RB1LA_---0LC".
Definition tm' := TM_from_str "1LB1LF_0RC0LD_1RB1RA_1LE0LC_1RB1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3748.

Module TM3749.
Definition tm := TM_from_str "1LB1LF_0RC0LD_1RB1RA_1LE0LC_1RA1LA_---1RB".
Definition tm' := TM_from_str "1LB1LF_0RC0LD_1RB1RA_1LE0LC_1RB1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3749.

Module TM3750.
Definition tm := TM_from_str "1LB0LF_0RC0LD_1RB1RA_1LE0RD_1RA1LA_---0LC".
Definition tm' := TM_from_str "1LB1LF_0RC0LD_1RB1RA_1LE0LC_1RB1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3750.

Module TM3751.
Definition tm := TM_from_str "1RB1LE_0LC0RD_0RA1LA_1RA1RD_0LF1LC_---0LA".
Definition tm' := TM_from_str "1RB1LE_0LC0RD_0LF1LA_1RA1RD_0LF1LC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3751.

Module TM3752.
Definition tm := TM_from_str "1RB1LE_0LC0RD_0LF1LA_1RA1RD_0RE1LC_---0LA".
Definition tm' := TM_from_str "1RB1LE_0LC0RD_0LF1LA_1RA1RD_0LF1LC_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3752.

Module TM3753.
Definition tm := TM_from_str "1LB0RE_0RC1LD_---1RA_1RB1LE_1RC1LF_0LB0LA".
Definition tm' := TM_from_str "1LB0RE_0RC1LD_---1RA_1LE1LE_1RC1LF_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3753.

Module TM3754.
Definition tm := TM_from_str "1LB0RE_0RC1LD_1RC1RA_0LB0LD_1RA0RF_---0RA".
Definition tm' := TM_from_str "1LB0RF_0RC1LE_1RC1RD_1LB0RA_0LB0LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3754.

Module TM3755.
Definition tm := TM_from_str "1RB1LE_0RC0RF_1RD0RE_1LA---_0LA0LD_1RB0LB".
Definition tm' := TM_from_str "1RB1LE_0RC0RF_1RD0RE_1LA---_0LA0LD_1RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3755.

Module TM3756.
Definition tm := TM_from_str "1RB0LE_0RC1RA_1RD0LB_1LA0RF_0LD0RA_1LE---".
Definition tm' := TM_from_str "1RB0LE_0RC1RA_1RD1RD_1LA0RF_0LD0RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3756.

Module TM3757.
Definition tm := TM_from_str "1RB1LD_0RC1RE_1RD0LB_1LA1RF_---0RF_0RB0LA".
Definition tm' := TM_from_str "1RB1LD_0RC1RE_1RD1RD_1LA1RF_---0RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3757.

Module TM3758.
Definition tm := TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA1RF_1RA0RE_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3758.

Module TM3759.
Definition tm := TM_from_str "1RB0LD_0RC1LC_1RD0RE_1LA1RF_1RA1RA_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC1LC_1RD0RE_1LA1RF_1LA1RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3759.

Module TM3760.
Definition tm := TM_from_str "1RB0LD_0RC1LC_1RD0RE_1LA1RF_1RA1RA_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3760.

Module TM3761.
Definition tm := TM_from_str "1RB0LD_0RC1LC_1RD0RE_1LA1RF_1RA1RA_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3761.

Module TM3762.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1RD_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0LB_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3762.

Module TM3763.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LE0RF_---1LB".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LE1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3763.

Module TM3764.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LE0RF_---0LA".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LE1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3764.

Module TM3765.
Definition tm := TM_from_str "1RB0RA_0RC0LE_1RD1RA_0LB---_1LB1LF_1LF1LE".
Definition tm' := TM_from_str "1RB0RA_0RC0LE_1RD1RA_0LB---_1LB1LF_1RF1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3765.

Module TM3766.
Definition tm := TM_from_str "1RB1LB_0RC1LC_1RD1RE_1LB0LD_0RF0RB_0RA---".
Definition tm' := TM_from_str "1RB1RE_0RC1LC_1RD1RE_1LB0LD_0RF0RB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3766.

Module TM3767.
Definition tm := TM_from_str "1RB0RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---1RB".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3767.

Module TM3768.
Definition tm := TM_from_str "1RB---_0RC1RF_1RD0LE_1LC0RA_1LC0LE_0RF1RB".
Definition tm' := TM_from_str "1LB---_0RB1RC_0RD1RB_1RE0LF_1LF0RA_1LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3768.

Module TM3769.
Definition tm := TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LE1RA_1LC1RE_---0LB".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3769.

Module TM3770.
Definition tm := TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LE1RA_1LC1RE_---1RB".
Definition tm' := TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3770.

Module TM3771.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD1RC_0RE1LF_1RF1LB_1LD1RA".
Definition tm' := TM_from_str "1RB0LA_0RC---_1RD1RC_0RE1LF_1RF1RC_1LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3771.

Module TM3772.
Definition tm := TM_from_str "1RB---_0RC0RB_1RD0LF_0RE0RA_1RF0RB_1LC1LB".
Definition tm' := TM_from_str "1RB---_0RC0RB_1RD0LF_0RE0RA_1RF1LE_1LC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3772.

Module TM3773.
Definition tm := TM_from_str "1RB---_0RC1LF_1RD0RA_0RE1RD_1LF1RC_0LB0LF".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0RA_0RE0LE_1LF1RC_0LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3773.

Module TM3774.
Definition tm := TM_from_str "1RB1RB_0RC1RD_1RD0RB_1LE---_1LF0LE_1RF1RA".
Definition tm' := TM_from_str "1RB0LF_0RC1RD_1RD0RB_1LE---_1LF0LE_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3774.

Module TM3775.
Definition tm := TM_from_str "1RB1RA_0RC0LE_1RD1RE_1LE1RF_1RA0LD_0RE---".
Definition tm' := TM_from_str "1RB0LC_0RC0LE_1RD1RE_1LE1RF_1RA0LD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3775.

Module TM3776.
Definition tm := TM_from_str "1RB1LB_0RC---_1RD0RF_1LE0LE_0LA0LD_1RC1LB".
Definition tm' := TM_from_str "1RB1LB_0RC---_1RD0RF_1LE0LE_0LA0LD_1RC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3776.

Module TM3777.
Definition tm := TM_from_str "1RB0LA_0RC0RF_1RD0LA_1LE1RB_---0LC_0LA0RD".
Definition tm' := TM_from_str "1RB0LA_0RC0RF_1RD0LA_1LE1RB_---0LC_1LB0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3777.

Module TM3778.
Definition tm := TM_from_str "1RB0LA_0RC1LE_1RD1RF_1LE0LB_1RA1LA_---0RE".
Definition tm' := TM_from_str "1RB0LA_0RC1LF_1RD1RE_1LE0LB_---0RF_1RA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3778.

Module TM3779.
Definition tm := TM_from_str "1RB---_0RC1RE_1RD0LE_1RE0LE_1LF1RA_1RA0LF".
Definition tm' := TM_from_str "1RB---_0RC1RE_1RD0LE_1LD1RB_1LF1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3779.

Module TM3780.
Definition tm := TM_from_str "1RB---_0RC1RE_1RD0LE_1RE1RB_1LF1RA_1RA0LF".
Definition tm' := TM_from_str "1RB---_0RC1RE_1RD0LE_1LD1RB_1LF1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3780.

Module TM3781.
Definition tm := TM_from_str "1RB0RC_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---".
Definition tm' := TM_from_str "1RB0RC_0RC1RF_1RD0LE_1RE0RA_1LC0LE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3781.

Module TM3782.
Definition tm := TM_from_str "1RB0RB_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RC---".
Definition tm' := TM_from_str "1RB0RB_0RC1RF_1RD0LE_1RE0RA_1LC0LE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3782.

Module TM3783.
Definition tm := TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_1LC---".
Definition tm' := TM_from_str "1RB1RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3783.

Module TM3784.
Definition tm := TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_1LB---".
Definition tm' := TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3784.

Module TM3785.
Definition tm := TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_0LB---".
Definition tm' := TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3785.

Module TM3786.
Definition tm := TM_from_str "1RB1RF_0RC0RB_1RD0LE_1RE0LA_1LC0LE_0RA---".
Definition tm' := TM_from_str "1RB1RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3786.

Module TM3787.
Definition tm := TM_from_str "1RB1LD_0RC0RB_1RD1RB_1RE0RF_0LA1LE_---0LD".
Definition tm' := TM_from_str "1RB1LD_0RC0RB_1RD1RB_1RE1RF_0LA1LE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3787.

Module TM3788.
Definition tm := TM_from_str "1RB1RE_0RC0LF_1LD0RA_0LA1LB_1RB---_1LA1LD".
Definition tm' := TM_from_str "1RB1RE_0RC0LF_1LD0RA_0LA1LB_1RB---_1LE1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3788.

Module TM3789.
Definition tm := TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RB_0LB---_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3789.

Module TM3790.
Definition tm := TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RB_0LB---_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3790.

Module TM3791.
Definition tm := TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RB_0LB---_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD0RF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3791.

Module TM3792.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RD_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0RF_0LA1LB_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3792.

Module TM3793.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RD_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC---_0LD0RF_0RE0LF_1LF---_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3793.

Module TM3794.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RD_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC---_0LD0RF_0RE0LF_1LD1LF_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3794.

Module TM3795.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RD_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC---_0LD0RF_1RE0LF_1LE0LA_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3795.

Module TM3796.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0RF_0LA1LB_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3796.

Module TM3797.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RC_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3797.

Module TM3798.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB0RD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3798.

Module TM3799.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_0LA0RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3799.

Module TM3800.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_0LA1LB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3800.

Module TM3801.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RF_0LD0RC_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3801.

Module TM3802.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD0RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3802.

Module TM3803.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RB_0LF0RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3803.

Module TM3804.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3804.

Module TM3805.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC0LE_0LD1RB_0RE0LF_1LF0RA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3805.

Module TM3806.
Definition tm := TM_from_str "1RB1LE_0RC1LE_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LE_1LC1LD_0LA1RD_---0RE_0LF1RB_0RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3806.

Module TM3807.
Definition tm := TM_from_str "1RB1LE_0RC0LC_1LD0RA_0LA1LF_0LC0LF_0LC---".
Definition tm' := TM_from_str "1RB1LE_0RC0LC_1LD0RA_0LA1LF_0RD0LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3807.

Module TM3808.
Definition tm := TM_from_str "1RB1LE_0RC0LC_1LD0RA_0LA1LF_0LC0LE_0RA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LC_1LD0RA_0LA1LF_0LC0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3808.

Module TM3809.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA1LF_0LB0RD_0RE---".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0RF_0LA1LB_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3809.

Module TM3810.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RF".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RC_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3810.

Module TM3811.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RD".
Definition tm' := TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_0LA1RB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3811.

Module TM3812.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA1RB".
Definition tm' := TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_0LA1RB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3812.

Module TM3813.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RC_0LA1RB".
Definition tm' := TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_0LA1RB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3813.

Module TM3814.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA1LF_0LB0RC_1RA---".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0RF_0LA1LB_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3814.

Module TM3815.
Definition tm := TM_from_str "1RB1LE_0RC1LA_1LD0RD_0LA1LB_0LB1LF_0LE---".
Definition tm' := TM_from_str "1RB1LE_0RC1LA_1LD0RD_0LA0RD_0LB1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3815.

Module TM3816.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RD---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0RA_0LB1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3816.

Module TM3817.
Definition tm := TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE1RE".
Definition tm' := TM_from_str "1RB1LE_0RC0LC_1LD1RF_0RA---_0LA0RB_0RE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3817.

Module TM3818.
Definition tm := TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE1RE".
Definition tm' := TM_from_str "1RB1LF_0RC0LC_1LD1RE_0LE---_0RF1RF_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3818.

Module TM3819.
Definition tm := TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE1RB".
Definition tm' := TM_from_str "1RB1LE_0RC0LC_1LD1RF_0RA---_0LA0RB_0RE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3819.

Module TM3820.
Definition tm := TM_from_str "1RB0RE_0RC---_1LD1LC_0LA0LD_1RE1LF_0RB1RF".
Definition tm' := TM_from_str "1RB0RE_0RC---_1LD1LC_0LA0LD_1RE1RF_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3820.

Module TM3821.
Definition tm := TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA0RB_1LA---_0RD0RE".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3821.

Module TM3822.
Definition tm := TM_from_str "1RB0LE_0RC0LD_1LD1RF_0LA0RD_1LD1LA_1RC---".
Definition tm' := TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3822.

Module TM3823.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LE_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF0RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3823.

Module TM3824.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LE_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3824.

Module TM3825.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC1LD_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RB_0RD0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3825.

Module TM3826.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC1LD_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3826.

Module TM3827.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC1LD_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3827.

Module TM3828.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC1LD_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3828.

Module TM3829.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RB_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3829.

Module TM3830.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0RB_0RD1RB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3830.

Module TM3831.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0RB_0RD0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3831.

Module TM3832.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3832.

Module TM3833.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RD".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RF_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3833.

Module TM3834.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RD".
Definition tm' := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0RB_0RD1RD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3834.

Module TM3835.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RD".
Definition tm' := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0RB_0RD1RD_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3835.

Module TM3836.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RD".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LE---_0RF1RF_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3836.

Module TM3837.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LE_0RD1RD".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD1RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3837.

Module TM3838.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC0LE_0RD1RB".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RF_0RD1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3838.

Module TM3839.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3839.

Module TM3840.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RB_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3840.

Module TM3841.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_0RD1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3841.

Module TM3842.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD1RD".
Definition tm' := TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3842.

Module TM3843.
Definition tm := TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RD_0RC0LD_0RC---".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RF_0RC0LD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3843.

Module TM3844.
Definition tm := TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1RB1RF_0RE---".
Definition tm' := TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0LD_1RB1RF_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3844.

Module TM3845.
Definition tm := TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RE_0RC0LF_---0LD".
Definition tm' := TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA1RF_0RC0LD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3845.

Module TM3846.
Definition tm := TM_from_str "1RB1RC_0RC0LF_1LD1RA_0LA0RE_0RB0LC_---0RE".
Definition tm' := TM_from_str "1RB0LC_0RC---_1LD1RE_0LE0RA_0RF1RC_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3846.

Module TM3847.
Definition tm := TM_from_str "1RB1RC_0RC0LD_1LD1RA_0LA0RE_0RF0LC_0RC---".
Definition tm' := TM_from_str "1RB0LC_0RC---_1LD1RE_0LE0RA_0RF1RC_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3847.

Module TM3848.
Definition tm := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1LE_0RB---_0RA0LD".
Definition tm' := TM_from_str "1LB0LD_0RC0LA_1LD0RD_0LE0LF_1RB1LC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3848.

Module TM3849.
Definition tm := TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA0LE_0RA---_0LA0LF".
Definition tm' := TM_from_str "1LB0LD_0RC0LA_1LD0RD_0LE0LF_1RB1LC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3849.

Module TM3850.
Definition tm := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA---_0RF1RD_0LA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3850.

Module TM3851.
Definition tm := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_0RF1RD_0LA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD1RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3851.

Module TM3852.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RF_0LA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD1RD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3852.

Module TM3853.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RF_0LA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LE---_0RF1RF_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3853.

Module TM3854.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD0RF_0LD---".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA0RB_0RD1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3854.

Module TM3855.
Definition tm := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RB_0RD0RF_0LD---".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3855.

Module TM3856.
Definition tm := TM_from_str "1RB0LB_0RC0RE_1LD0RA_0LA1LC_1RC0RF_---1RC".
Definition tm' := TM_from_str "1RB0LB_0RC0RE_1LD0RA_0LA1LC_1RC1RF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3856.

Module TM3857.
Definition tm := TM_from_str "1RB1RA_0RC0LE_1LD0RA_0LA1LB_1LF1LD_1RB---".
Definition tm' := TM_from_str "1RB1RA_0RC0LE_1LD0RA_0LA1LB_0LF0RE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3857.

Module TM3858.
Definition tm := TM_from_str "1RB1RA_0RC0LE_1LD0RA_0LA1LB_0LF1LD_1LD---".
Definition tm' := TM_from_str "1RB1RA_0RC0LE_1LD0RA_0LA1LB_0LF0RE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3858.

Module TM3859.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE---_1RF0RA_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3859.

Module TM3860.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE---_1RF1LE_1RE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3860.

Module TM3861.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE---_1RF1LE_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3861.

Module TM3862.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_0LD1LA_1RE---_1LF0LC_1RE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3862.

Module TM3863.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_0LD1LA_1RE---_1LF0LC_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3863.

Module TM3864.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_0LD1LA_1RE0RF_1LD0LC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3864.

Module TM3865.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1LF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3865.

Module TM3866.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1LF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1LF0LC_1RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3866.

Module TM3867.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1LF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_0LF0LC_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3867.

Module TM3868.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1LF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE---_1LA0RC_0LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3868.

Module TM3869.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1LF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE---_1RF1LE_1RE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3869.

Module TM3870.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1LF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE---_1RF1LE_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3870.

Module TM3871.
Definition tm := TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_1RB1RD".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_0LD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3871.

Module TM3872.
Definition tm := TM_from_str "1RB1LE_0RC0RF_1LD0RC_1LA0LC_0RD---_1LB1RB".
Definition tm' := TM_from_str "1RB1LE_0RC0RF_1LD0RC_1LA0LC_0RD---_0RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3872.

Module TM3873.
Definition tm := TM_from_str "1RB0LE_0RC0RF_1LD0RC_1LA0LC_1LD---_0RC1RB".
Definition tm' := TM_from_str "1RB1LE_0RC0RF_1LD0RC_1LA0LC_0RD---_0RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3873.

Module TM3874.
Definition tm := TM_from_str "1RB0LE_0RC0RF_1LD0RC_1LA0LC_1LD---_1LB1RB".
Definition tm' := TM_from_str "1RB1LE_0RC0RF_1LD0RC_1LA0LC_0RD---_0RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3874.

Module TM3875.
Definition tm := TM_from_str "1RB1RC_0RC0RE_1LD0LC_1LA1RF_0RA1RC_---0RD".
Definition tm' := TM_from_str "1RB1RC_0RC0RE_1LD0LC_1LA1RF_0RA1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3875.

Module TM3876.
Definition tm := TM_from_str "1RB0LA_0RC0RA_1LD1RE_1LA---_---1RF_1RB0RB".
Definition tm' := TM_from_str "1RB0LA_0RC0RA_1LD1RE_1LA1RA_---1RF_0LD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3876.

Module TM3877.
Definition tm := TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA0LB_---0RD_1RC0RA".
Definition tm' := TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1LD_---0RD_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3877.

Module TM3878.
Definition tm := TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB0LA_---0RF_1RD0RA".
Definition tm' := TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0RF_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3878.

Module TM3879.
Definition tm := TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB0LF_1RD0RF_---1RE".
Definition tm' := TM_from_str "1LB0LF_0RC0LB_1LA1RD_0RC0RE_1RA0RF_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3879.

Module TM3880.
Definition tm := TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RD0RF_---1RE".
Definition tm' := TM_from_str "1LB0LF_0RC0LB_1LA1RD_0RC0RE_1RA0RF_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3880.

Module TM3881.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC0RF_---1LD".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3881.

Module TM3882.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC0RF_---1LD".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3882.

Module TM3883.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LB_1RC0RF_---0LB".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3883.

Module TM3884.
Definition tm := TM_from_str "1RB1LA_0RC1RE_1LD0LA_1LC---_0RA0RF_0RB0LF".
Definition tm' := TM_from_str "1RB1LA_0RC1RE_1LD0LA_1LC---_0RA0RF_0RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3884.

Module TM3885.
Definition tm := TM_from_str "1RB1LA_0RC1RE_1LD0LA_1LC---_1RB0RF_0RB0RC".
Definition tm' := TM_from_str "1RB0RF_0RC1RA_1LD0LE_1LC---_1RB1LE_0RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3885.

Module TM3886.
Definition tm := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1RC1LE_0LF0LA_---1RC".
Definition tm' := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1RC1LE_1LF0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3886.

Module TM3887.
Definition tm := TM_from_str "1RB---_0RC0RA_1LD0LF_0RD1RE_1LC1RB_0LD1LA".
Definition tm' := TM_from_str "1RB---_0RC0RA_1RD0LE_1LC1RB_0LF1LA_0RF1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3887.

Module TM3888.
Definition tm := TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RF_1LD---".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0LD0RB_1LA0RE_1LF---_0LD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3888.

Module TM3889.
Definition tm := TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD1RD".
Definition tm' := TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3889.

Module TM3890.
Definition tm := TM_from_str "1RB1RF_0RC1RB_1LD1RA_0LE0LD_0LF1LD_0RA---".
Definition tm' := TM_from_str "1RB1RF_0RC0LC_1LD1RA_0LE0LD_0LF1LD_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3890.

Module TM3891.
Definition tm := TM_from_str "1RB1RC_0RC---_1LD0RA_0LE1LF_1RC0LD_0LA1LC".
Definition tm' := TM_from_str "1RB1RC_0RC---_1LD0RA_0LE1LF_1RF0LD_0LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3891.

Module TM3892.
Definition tm := TM_from_str "1RB0RD_0RC0RE_1LD0LD_0LE0RF_1RA0LD_0LB---".
Definition tm' := TM_from_str "1RB0RD_0RC0RE_1LD0LD_0LE0RF_1RA0LD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3892.

Module TM3893.
Definition tm := TM_from_str "1RB0RA_0RC1RE_1LD0LF_0LE1LC_1LA0LD_1LC---".
Definition tm' := TM_from_str "1RB0RA_0RC1RE_1LD1LF_0LE1LC_1LA0LD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3893.

Module TM3894.
Definition tm := TM_from_str "1RB0LD_0RC1RB_1LD0RD_0LE1RF_1RA1LA_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1LD0RD_0LE1RF_1RA1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3894.

Module TM3895.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD1LF_1LE---_1LA0LA_0RE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3895.

Module TM3896.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_0RF0LA_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3896.

Module TM3897.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_0LD0LA_1RE---_1LE1LF_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3897.

Module TM3898.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_0LD0LA_1RE---_1LE1LF_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3898.

Module TM3899.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RF_0RE0LB_---1LA_1RC0RE".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RE_1RB0LF_1RC1RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3899.

Module TM3900.
Definition tm := TM_from_str "1RB1LD_0RC1RF_1LD0RD_1LE1RE_1RA0LE_---0LD".
Definition tm' := TM_from_str "1RB0LE_0RC1RF_1LD0RD_1LE1RE_1RA0LE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3900.

Module TM3901.
Definition tm := TM_from_str "1RB0LE_0RC1RF_1LD0RD_1LE1RE_1RA0LE_---1RA".
Definition tm' := TM_from_str "1RB0LE_0RC1RF_1LD0RD_1LE1RE_1RA0LE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3901.

Module TM3902.
Definition tm := TM_from_str "1RB1LD_0RC1RF_1LD0RD_1LE1RE_1RA0LE_---1RA".
Definition tm' := TM_from_str "1RB0LE_0RC1RF_1LD0RD_1LE1RE_1RA0LE_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3902.

Module TM3903.
Definition tm := TM_from_str "1RB0RD_0RC1RB_1LD0RC_1LE0LB_1LF0LD_1LA---".
Definition tm' := TM_from_str "1RB1LE_0RC1RB_1LD0RC_1LE0LB_1LF0LD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3903.

Module TM3904.
Definition tm := TM_from_str "1RB1LA_0RC0RC_1LD0RE_1LE0LF_0LA0LD_1RA---".
Definition tm' := TM_from_str "1RB1LA_0RC0RC_1LD0RE_1LE1LF_0LA0LD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3904.

Module TM3905.
Definition tm := TM_from_str "1RB1LA_0RC0LC_1LD0RE_1LE1LF_0LA0LD_1RC---".
Definition tm' := TM_from_str "1RB1LA_0RC0RC_1LD0RE_1LE1LF_0LA0LD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3905.

Module TM3906.
Definition tm := TM_from_str "1RB1LA_0RC0LC_1LD0RE_1LE0LF_0LA0LD_1RA---".
Definition tm' := TM_from_str "1RB1LA_0RC0RC_1LD0RE_1LE1LF_0LA0LD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3906.

Module TM3907.
Definition tm := TM_from_str "1RB0LD_0RC1RB_1LD0LF_1LE---_1RE1LC_0RA1LF".
Definition tm' := TM_from_str "1RB0LD_0RC1RB_1LD0LF_1LE---_0LF1LC_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3907.

Module TM3908.
Definition tm := TM_from_str "1RB0LD_0RC1RB_1LD0LF_1LE---_1LB1LC_0RA1LF".
Definition tm' := TM_from_str "1RB0LD_0RC1RB_1LD0LF_1LE---_0LF1LC_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3908.

Module TM3909.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LF".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1RF1RA_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3909.

Module TM3910.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE1LF_1RD1RA_---1LA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE1LF_1RD0LA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3910.

Module TM3911.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE1LF_0RD1RA_1LA---".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE1LF_0RD0LA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3911.

Module TM3912.
Definition tm := TM_from_str "1RB0LA_0RC0RB_1LD1LF_1LE1RE_0LC1LA_0RA---".
Definition tm' := TM_from_str "1RB0LA_0RC0RB_1LD1LF_1LE0LA_0LC1LA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3912.

Module TM3913.
Definition tm := TM_from_str "1RB1RA_0RC1LF_1LD1RC_1LE0LE_0LF0LA_---1LE".
Definition tm' := TM_from_str "1RB1RD_0RC1LE_1LD1RC_1RB0LF_---1LF_0LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3913.

Module TM3914.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1RF0LA_1LA1LF".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1RF1RA_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3914.

Module TM3915.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA1LF".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1RF1RA_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3915.

Module TM3916.
Definition tm := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA0LA_1RA0RF".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA1RA_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3916.

Module TM3917.
Definition tm := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA0LA_---0RB".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA1RA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3917.

Module TM3918.
Definition tm := TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LA---".
Definition tm' := TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3918.

Module TM3919.
Definition tm := TM_from_str "1RB1LB_0RC0LA_1LD1RF_1RE0LB_---0LA_1RC0RD".
Definition tm' := TM_from_str "1RB1LB_0RC0LA_1LD1RF_0RE0LB_---1LA_1RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3919.

Module TM3920.
Definition tm := TM_from_str "1RB---_0RC1RE_0RD0LE_1LA0LF_1LF1RA_1RA0LF".
Definition tm' := TM_from_str "1RB---_0RC1RE_1RD0LE_1LD1RB_1LF1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3920.

Module TM3921.
Definition tm := TM_from_str "1RB---_0RC1RE_0RD0LE_1LA0LF_1LD1RA_1RA0LF".
Definition tm' := TM_from_str "1RB---_0RC1RE_1RD0LE_1LD1RB_1LF1RA_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3921.

Module TM3922.
Definition tm := TM_from_str "1RB1LD_0RC1RE_0RD0LB_1LA1LE_0LA0LF_---0RA".
Definition tm' := TM_from_str "1RB1LD_0RC1RE_0RD0RD_1LA1LE_0LA0LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3922.

Module TM3923.
Definition tm := TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC---".
Definition tm' := TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3923.

Module TM3924.
Definition tm := TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE---_1LF1LD_0LA0RA".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE---_1LF1LD_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3924.

Module TM3925.
Definition tm := TM_from_str "1RB1RD_0RC1RB_0RD0RE_0RE0LE_1LF1LA_1LE---".
Definition tm' := TM_from_str "1RB1RD_0RC1RB_0RD0RE_1LB0LE_1LF1LA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3925.

Module TM3926.
Definition tm := TM_from_str "1RB1RD_0RC1RB_0RD0LC_0RE0LE_1LF1LA_1LE---".
Definition tm' := TM_from_str "1RB1RD_0RC1RB_0RD0RE_1LB0LE_1LF1LA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3926.

Module TM3927.
Definition tm := TM_from_str "1RB---_0RC1RB_0RD0RF_0RE0LE_1LE0LF_1RA0LF".
Definition tm' := TM_from_str "1RB---_0RC1LC_0RD0RF_0RE0LE_1LE0LF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3927.

Module TM3928.
Definition tm := TM_from_str "1RB0LA_0RC1RC_0RD1LA_0RE1RF_1LE1LA_---0RB".
Definition tm' := TM_from_str "1RB0LA_0RC1RC_0RD1LA_0RE1RF_1LE1LB_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3928.

Module TM3929.
Definition tm := TM_from_str "1RB1RD_0RC1RB_0RD1RF_0RE0LE_1LE1LA_---1RB".
Definition tm' := TM_from_str "1RB1RD_0RC1LC_0RD1RF_0RE0LE_1LE1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3929.

Module TM3930.
Definition tm := TM_from_str "1RB1RD_0RC1RB_0RD1RF_0RE0LE_1LE1LA_---1LB".
Definition tm' := TM_from_str "1RB1RD_0RC1LC_0RD1RF_0RE0LE_1LE1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3930.

Module TM3931.
Definition tm := TM_from_str "1RB1RD_0RC1RB_0RD1RF_0RE0LE_1LE1LA_---0LA".
Definition tm' := TM_from_str "1RB1RD_0RC1RB_0RD1RF_0RE0LE_1LE1LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3931.

Module TM3932.
Definition tm := TM_from_str "1RB1RD_0RC1RB_0RD0RF_0RE0LE_1LE1LA_---1LD".
Definition tm' := TM_from_str "1RB1RD_0RC1LC_0RD1RF_0RE0LE_1LE1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3932.

Module TM3933.
Definition tm := TM_from_str "1RB1RD_0RC1RB_0RD0RF_0RE0LE_1LE1LA_---1LA".
Definition tm' := TM_from_str "1RB1RD_0RC1LC_0RD1RF_0RE0LE_1LE1LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3933.

Module TM3934.
Definition tm := TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RF_0LA0LA".
Definition tm' := TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RF_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3934.

Module TM3935.
Definition tm := TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RE_0LA0RE".
Definition tm' := TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RE_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3935.

Module TM3936.
Definition tm := TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RE_0LA0LA".
Definition tm' := TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RA_0LF1RE_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3936.

Module TM3937.
Definition tm := TM_from_str "1RB0LE_0RC---_0RD0RA_1RE1LD_1LF0LA_1RC1LD".
Definition tm' := TM_from_str "1RB0LE_0RC---_0RD0RA_1RE1LD_1LF0LA_1RC1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3937.

Module TM3938.
Definition tm := TM_from_str "1RB---_0RC0RC_0RD1LA_1RE0LE_0LF0RA_1LD1RF".
Definition tm' := TM_from_str "1RB---_1LB0RC_0RD1LA_1RE0LE_0LF0RA_1LD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3938.

Module TM3939.
Definition tm := TM_from_str "1RB---_0RC0RC_0RD0LA_1RE0LE_0LF0RA_1LD1RF".
Definition tm' := TM_from_str "1RB---_1LB0RC_0RD1LA_1RE0LE_0LF0RA_1LD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3939.

Module TM3940.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0LD1RA_1LA0LB_1LD0LF_0LB---".
Definition tm' := TM_from_str "1RB0LE_0RC0RA_0LD1RA_1LA0LB_1LD0LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3940.

Module TM3941.
Definition tm := TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LA0RB_1RD1RF_0LC---".
Definition tm' := TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LA0RB_0LE1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3941.

Module TM3942.
Definition tm := TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LA0RB_1RD1RF_0LC---".
Definition tm' := TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LA0RB_1RD1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3942.

Module TM3943.
Definition tm := TM_from_str "1RB0LC_0RC---_0LD1RE_1RC1LD_0RC0RF_1LD0RA".
Definition tm' := TM_from_str "1RB0LC_0LC---_0LE1RD_0RC0RE_1LF0RA_1RC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3943.

Module TM3944.
Definition tm := TM_from_str "1RB1LA_0RC0RD_0LD0RB_1LD1LE_0LA1LF_0RA---".
Definition tm' := TM_from_str "1RB---_0RC0RD_0LD0RB_1LD1LE_0LF1LA_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3944.

Module TM3945.
Definition tm := TM_from_str "1RB1LA_0RC0RD_0LD0RB_1LD1LE_0LA0LF_1LA---".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_0LD0RB_1LD1LE_0LA0LF_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3945.

Module TM3946.
Definition tm := TM_from_str "1RB1LA_0RC0LF_0LD1RC_0RE1RA_1LE1LB_---0LA".
Definition tm' := TM_from_str "1RB1LA_0RC0LF_1LD1RE_1LD1LB_1RB1RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3946.

Module TM3947.
Definition tm := TM_from_str "1RB0LB_0RC0RD_0LD1RC_1LE0RA_0RE1LF_1LA---".
Definition tm' := TM_from_str "1RB0LB_0RC0RD_0LD1RC_1LE0RA_1LA1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3947.

Module TM3948.
Definition tm := TM_from_str "1RB0LB_0RC0RD_0LD1RC_1LE0RA_1LA1LF_1LA---".
Definition tm' := TM_from_str "1RB0LB_0RC0RD_0LD1RC_1LE0RA_1LA1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3948.

Module TM3949.
Definition tm := TM_from_str "1RB0LB_0RC0RD_0LD1RC_1LE0RA_1LA0LF_0RD---".
Definition tm' := TM_from_str "1RB0LB_0RC0RD_0LD1RC_1LE0RA_1LA1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3949.

Module TM3950.
Definition tm := TM_from_str "1RB0LC_0RC---_0LD1RF_1LE0RA_1RC1LE_0RC0RD".
Definition tm' := TM_from_str "1RB0LC_0LC---_0LE1RD_0RC0RE_1LF0RA_1RC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3950.

Module TM3951.
Definition tm := TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE0LC_1LA0LB_---1LB".
Definition tm' := TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE0LC_1LA0LB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3951.

Module TM3952.
Definition tm := TM_from_str "1RB0RF_0RC1RD_0LD0RA_1LE0LC_1LA0LB_---1RB".
Definition tm' := TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE0LC_1LA0LB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3952.

Module TM3953.
Definition tm := TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE1LA_1LA0LB_---0LC".
Definition tm' := TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE0LC_1LA0LB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3953.

Module TM3954.
Definition tm := TM_from_str "1RB0RF_0RC1RD_0LD0RA_1LE1LA_1LA0LB_---1RB".
Definition tm' := TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE0LC_1LA0LB_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3954.

Module TM3955.
Definition tm := TM_from_str "1RB1LD_0RC0RB_0LD0RA_1RE---_1LF0LC_1RC0LE".
Definition tm' := TM_from_str "1RB1RB_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3955.

Module TM3956.
Definition tm := TM_from_str "1RB1RB_0RC0RB_0LD0RA_1RE---_1LF0LC_1RC0LE".
Definition tm' := TM_from_str "1RB1RB_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3956.

Module TM3957.
Definition tm := TM_from_str "1RB0LF_0RC0RB_0LD0RF_1RE---_1LA0RA_1LE0LD".
Definition tm' := TM_from_str "1RB0LE_0RC0RB_1LD0RE_0LE---_1LF1LD_1LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3957.

Module TM3958.
Definition tm := TM_from_str "1RB1LA_0RC0RF_0LD0RB_1RE---_0LA0LD_1LF1LE".
Definition tm' := TM_from_str "1RB1LA_0RC0RE_0LD0RB_1LA---_1LE1LF_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3958.

Module TM3959.
Definition tm := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA0LA".
Definition tm' := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3959.

Module TM3960.
Definition tm := TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RA0RE_0RB1RF_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RA0RE_0RB0RF_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3960.

Module TM3961.
Definition tm := TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RA0RE_0RB1RF_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RA0RE_0RB0RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3961.

Module TM3962.
Definition tm := TM_from_str "1RB0LA_0RC1RD_1LC1LA_---0RE_0LA1RF_1RA0RE".
Definition tm' := TM_from_str "1RB0LA_0RC1RD_1LC1LA_---1LE_0LA1RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3962.

Module TM3963.
Definition tm := TM_from_str "1RB0LA_0RC1RD_1LC1LA_---0RE_0LA1RF_1RA1LB".
Definition tm' := TM_from_str "1RB0LA_0RC1RD_1LC1LA_---1LE_0LA1RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3963.

Module TM3964.
Definition tm := TM_from_str "1RB0LE_0RC1LD_1LC0RB_0LA---_1LF0LF_1RC1RB".
Definition tm' := TM_from_str "1RB0LE_0RC1LD_1LC0RB_0LA---_1LF0LF_1RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3964.

Module TM3965.
Definition tm := TM_from_str "1RB0RA_0RC0LD_1LC0RB_1LE1RC_0LA1LF_0LE---".
Definition tm' := TM_from_str "1RB0RA_0RC0LD_1LC0RB_1LE1LE_0LA1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3965.

Module TM3966.
Definition tm := TM_from_str "1RB1LF_0RC0RB_1LC0LD_0LE1LA_1RF---_1LD1LC".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LE1LA_1LA---_1LD1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3966.

Module TM3967.
Definition tm := TM_from_str "1RB---_0RC1RA_1LC0LD_0LE0LD_0RA0RF_1RF0LB".
Definition tm' := TM_from_str "1RB---_0RC1RA_1LC0LD_0LE0LD_0RA0RF_1RF1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3967.

Module TM3968.
Definition tm := TM_from_str "1RB---_0RC1RA_1LC0LD_0LE0LC_0RA0RF_1RF0LB".
Definition tm' := TM_from_str "1RB---_0RC1RA_1LC0LD_0LE0LC_0RA0RF_1RF1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3968.

Module TM3969.
Definition tm := TM_from_str "1RB0RF_0RC0RB_1LC0LD_1RD1RE_0RB1RA_---0LA".
Definition tm' := TM_from_str "1RB1RF_0RC0RB_1LC0LD_1RD1RE_0RB1RA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3969.

Module TM3970.
Definition tm := TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_0RB1RF_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB0RE_0RB0RF_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3970.

Module TM3971.
Definition tm := TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_0RB1RF_---0RC".
Definition tm' := TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_0RB0RF_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3971.

Module TM3972.
Definition tm := TM_from_str "1RB---_0RC0RB_1LC0LD_1RA0LE_1RA0LF_---0LD".
Definition tm' := TM_from_str "1RB0LC_0RC0RB_1LC0LD_1RA0LE_1RA1LF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3972.

Module TM3973.
Definition tm := TM_from_str "1RB1LA_0RC0LF_1LC1LD_0RE0LF_1RB1RE_---0LA".
Definition tm' := TM_from_str "1RB1LA_0RC0LF_1LD1RE_1LD1LB_1RB1RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3973.

Module TM3974.
Definition tm := TM_from_str "1RB0RC_0RC1RA_1LC1LD_0RE0LF_---0RD_1LA1LC".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LC1LD_0RE0LF_---0RD_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3974.

Module TM3975.
Definition tm := TM_from_str "1RB0RF_0RC1RD_1LC1RD_0RA1LE_0LD0LE_1RD---".
Definition tm' := TM_from_str "1RB0RD_0RC1RE_1LD1RE_1LB---_0RA1LF_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3975.

Module TM3976.
Definition tm := TM_from_str "1RB0RF_0RC1RD_1LC1RD_0RA1LE_0LD0LE_1LB---".
Definition tm' := TM_from_str "1RB0RF_0RC1RD_1LC1RD_0RA1LE_0LD0LE_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3976.

Module TM3977.
Definition tm := TM_from_str "1RB0RB_0RC0LF_1LC1RD_1RA0LE_1RB0LD_0LA---".
Definition tm' := TM_from_str "1RB0RB_0RC0LF_1LC1RD_1RA0LE_0RF0LD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3977.

Module TM3978.
Definition tm := TM_from_str "1RB0RF_0RC0LE_1LC1RD_0RA0LB_1LB1RC_1RA---".
Definition tm' := TM_from_str "1RB0RF_0RC0LE_1LC1RD_0RA0LE_1LB0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3978.

Module TM3979.
Definition tm := TM_from_str "1RB1LD_0RC1LC_1LB0RD_1LE1RB_0LF---_0LA0LE".
Definition tm' := TM_from_str "1RB1LD_0RC1LC_0RD0RD_1LE1RB_0LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3979.

Module TM3980.
Definition tm := TM_from_str "1RB1LD_0RC1RE_1LB0RD_1LA1LE_0LA0LF_---0RA".
Definition tm' := TM_from_str "1RB1LD_0RC1RE_0RD0RD_1LA1LE_0LA0LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3980.

Module TM3981.
Definition tm := TM_from_str "1RB0LE_0RC1RA_1LB1RD_1LA0RF_0LD0RA_1LE---".
Definition tm' := TM_from_str "1RB0LE_0RC1RA_1RD1RD_1LA0RF_0LD0RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3981.

Module TM3982.
Definition tm := TM_from_str "1RB1LD_0RC1RE_1LB1RD_1LA1RF_---0RF_0RB0LA".
Definition tm' := TM_from_str "1RB1LD_0RC1RE_1RD1RD_1LA1RF_---0RF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3982.

Module TM3983.
Definition tm := TM_from_str "1RB1LE_1LC---_1RF1RD_1RC0LA_1LD1LC_0RA0RC".
Definition tm' := TM_from_str "1RB1LC_0LA---_1LD1LE_1RE0LA_1RF1RD_0RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3983.

Module TM3984.
Definition tm := TM_from_str "1RB0LD_1LC0RE_1RA1RD_1LC1LA_0RF---_0LC1RC".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RA1RC_0RF---_0LD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3984.

Module TM3985.
Definition tm := TM_from_str "1RB0RC_1LC0LA_0LE1RD_0RF0RB_1RA1LE_---1RD".
Definition tm' := TM_from_str "1RB0RC_1LC0LA_0LE1RD_1RF0RB_1RA1LE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3985.

Module TM3986.
Definition tm := TM_from_str "1RB1LA_1LC1RF_1LA1RD_1LE1RD_---0LA_1RE0RC".
Definition tm' := TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA---_1RC0RF_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3986.

Module TM3987.
Definition tm := TM_from_str "1RB0LE_1LC0RC_1LC1RD_---0RE_1RF0LA_1LA0RF".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LE1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3987.

Module TM3988.
Definition tm := TM_from_str "1RB0LE_1LC0RC_1LB1RD_---0RE_1RF0LA_1LA0RF".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LE1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3988.

Module TM3989.
Definition tm := TM_from_str "1RB0LA_1LC1RA_0LF1RD_1LC1RE_0RD0RE_---1LA".
Definition tm' := TM_from_str "1RB0LA_0LC1RA_0LF1RD_1LC1RE_0RD0RE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3989.

Module TM3990.
Definition tm := TM_from_str "1RB1LC_1LC0RE_0LD1LD_0RA0LF_0RE1RD_1LD---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RA0LD_0RA0LF_0RE1RD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3990.

Module TM3991.
Definition tm := TM_from_str "1RB0RE_1LC0LE_1RA1LD_1RA1LB_0LD0LF_0RD---".
Definition tm' := TM_from_str "1RB0RE_1LC0LE_0RC1LD_1RA1LB_0LD0LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3991.

Module TM3992.
Definition tm := TM_from_str "1RB0RE_1LC0RF_0LC1LD_1RA1LD_---0LD_1LA0RB".
Definition tm' := TM_from_str "1RB1RE_1LC0RF_0LC1LD_1RA1LD_---1RB_1LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3992.

Module TM3993.
Definition tm := TM_from_str "1RB0RE_1LC---_1RA1LD_1RA1LF_0LD1RA_1LC0LE".
Definition tm' := TM_from_str "1RB0RE_1LC---_0RC1LD_1RA1LF_0LD1RA_1LC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3993.

Module TM3994.
Definition tm := TM_from_str "1RB0RE_1LC0LF_1RA1LD_1RA1LB_0LD1RA_0LD---".
Definition tm' := TM_from_str "1RB0RE_1LC0LF_0RC1LD_1RA1LB_0LD1RA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3994.

Module TM3995.
Definition tm := TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RA---".
Definition tm' := TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3995.

Module TM3996.
Definition tm := TM_from_str "1RB1RF_1LC0RA_1RE1LD_0LB0LD_---0RC_1RA0LA".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_1RE1LD_0LB0LD_---0RC_1RA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3996.

Module TM3997.
Definition tm := TM_from_str "1RB1RF_1LC0RA_1RE1LD_0LB0LD_---0RC_1LA1RA".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_1RE1LD_0LB0LD_---0RC_1RA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3997.

Module TM3998.
Definition tm := TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF1LE_---0RA".
Definition tm' := TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_1RF1LE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3998.

Module TM3999.
Definition tm := TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1LF---_1RA1LF".
Definition tm' := TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RF---_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM3999.

Module TM4000.
Definition tm := TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LB0RE".
Definition tm' := TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4000.

Module TM4001.
Definition tm := TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RE---".
Definition tm' := TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4001.

Module TM4002.
Definition tm := TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RA---".
Definition tm' := TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4002.

Module TM4003.
Definition tm := TM_from_str "1RB0RA_1LC0LE_1RA1LD_0LB0LA_1LF0RC_1LD---".
Definition tm' := TM_from_str "1RB---_1LC0LF_1RE1LD_0LB0LE_1RB0RE_0LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4003.

Module TM4004.
Definition tm := TM_from_str "1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LB0LC_---0RA".
Definition tm' := TM_from_str "1RB1RA_1LC0LF_1RA1LD_1LB1LE_0RC0LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4004.

Module TM4005.
Definition tm := TM_from_str "1RB0RD_1LC---_1RE1LD_0LC0LB_0RA0RF_1RE1RB".
Definition tm' := TM_from_str "1RB0RD_1LC---_1RE1LD_0LC0LB_0RA0RF_1RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4005.

Module TM4006.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LE1LD_0LC0LF_0RB0LA_1RE---".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_1LE1LD_0LC1LF_0RB0LA_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4006.

Module TM4007.
Definition tm := TM_from_str "1RB0RC_1LC0RE_1RA1LD_0LC0LA_0RF1LC_---1RE".
Definition tm' := TM_from_str "1RB0RE_1LC0RD_---1RD_0RC1LE_1RA1LF_0LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4007.

Module TM4008.
Definition tm := TM_from_str "1RB0RC_1LC0RE_1RA1LD_0LC0LA_0RF1RA_---1LD".
Definition tm' := TM_from_str "1RB0RC_1LC0RE_1RA1LD_0LC0LA_1RF1RA_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4008.

Module TM4009.
Definition tm := TM_from_str "1RB1RA_1LC0RE_1LA1LD_0LC1LB_1RF1LD_---1LA".
Definition tm' := TM_from_str "1RB1RA_1LC0RE_1LA1LD_0LC1LB_1RF1LD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4009.

Module TM4010.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA1LD_0LC1LF_0RD0LB_1LD---".
Definition tm' := TM_from_str "1RB---_1LC0RE_1LE1LD_0LC0LA_1RB1RF_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4010.

Module TM4011.
Definition tm := TM_from_str "1RB1RE_1LC1RD_0LE1LD_1LC1RF_0RA0LF_---0RA".
Definition tm' := TM_from_str "1RB1RE_0LB1RC_1LD1RF_0LE1LC_0RA0LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4011.

Module TM4012.
Definition tm := TM_from_str "1RB1RA_1LC0LF_1RA1LD_0RD1LE_1LB0LC_---0RA".
Definition tm' := TM_from_str "1RB1RA_1LC0LF_1RA1LD_1LB1LE_0RC0LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4012.

Module TM4013.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1RF1LD_0LE---_0LF1LF_0LB1RF".
Definition tm' := TM_from_str "1RB1LC_1LA0RF_0LD---_0LE1LE_0LB1RE_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4013.

Module TM4014.
Definition tm := TM_from_str "1RB1RC_1LC1LF_1RA1LD_0LE0LD_1RE0RB_0RE---".
Definition tm' := TM_from_str "1RB1RC_1LC---_1RA1LD_0LE0LD_1RE0RF_1LC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4014.

Module TM4015.
Definition tm := TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE---_0RB1LE_1RA1LF".
Definition tm' := TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LE---_0RB1LE_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4015.

Module TM4016.
Definition tm := TM_from_str "1RB1RA_1LC0RC_1RF1LD_0LE1LB_1LA1LD_---1LA".
Definition tm' := TM_from_str "1RB1RA_1LC0RC_1RF1LD_0LE1LB_1LA1LD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4016.

Module TM4017.
Definition tm := TM_from_str "1RB1RB_1LC0RC_---1LD_0LE0LD_0RA0RF_1RF1RA".
Definition tm' := TM_from_str "1RB0LF_1LC0RC_---1LD_0LE0LD_0RA0RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4017.

Module TM4018.
Definition tm := TM_from_str "1RB0RD_1LC0RC_1RA1LD_0RE0LF_---0LC_0LB1LC".
Definition tm' := TM_from_str "1RB0RD_1LC0RC_1RA1LD_0RE0LF_---0LC_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4018.

Module TM4019.
Definition tm := TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LB_1LD0RA".
Definition tm' := TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LE_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4019.

Module TM4020.
Definition tm := TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LB_0LB0RA".
Definition tm' := TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LE_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4020.

Module TM4021.
Definition tm := TM_from_str "1RB0RB_1LC0RA_1LE1LD_0RE0LF_1RA0LB_0RB---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE1LD_0RE1LF_1RA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4021.

Module TM4022.
Definition tm := TM_from_str "1RB0RB_1LC0RA_0RD1LD_0RE1LF_1RA0LB_1LE---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE1LD_0RE1LF_1RA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4022.

Module TM4023.
Definition tm := TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE---_1RF1LB_1LA0RF".
Definition tm' := TM_from_str "1RB0LF_1LC0RA_1RE1LD_1LE---_1RF1LB_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4023.

Module TM4024.
Definition tm := TM_from_str "1RB1LB_1LC1RB_1RF1LD_1LE0LC_1LB---_1RA0RF".
Definition tm' := TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LE0LC_1LB---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4024.

Module TM4025.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_1LA0RA".
Definition tm' := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4025.

Module TM4026.
Definition tm := TM_from_str "1RB0RB_1LC1RB_0LF1LD_1LE0LC_1RA1RE_---0RD".
Definition tm' := TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LE0LC_1RA1RE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4026.

Module TM4027.
Definition tm := TM_from_str "1RB0LF_1LC0RE_---1LD_1RE1LB_1RA1LE_0LA1LA".
Definition tm' := TM_from_str "1RB0LF_1LC0RE_---1LD_1LE1LB_1RA1LE_0LA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4027.

Module TM4028.
Definition tm := TM_from_str "1RB0RF_1LC0RA_0LE1LD_1RE---_1LA1LE_0RB0LB".
Definition tm' := TM_from_str "1RB0RF_1LC0RA_0LE1LD_1LE---_1LA1LE_0RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4028.

Module TM4029.
Definition tm := TM_from_str "1RB---_1LC0LE_0LD1LD_1RE0LC_0RF1RD_1RB1RA".
Definition tm' := TM_from_str "1RB---_1LC1RE_0LD1LD_1RE0LC_0RF1RD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4029.

Module TM4030.
Definition tm := TM_from_str "1RB---_1LC0RC_0LD1LD_1RE0LC_0RF1RD_1RB1RA".
Definition tm' := TM_from_str "1RB---_1LC1RE_0LD1LD_1RE0LC_0RF1RD_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4030.

Module TM4031.
Definition tm := TM_from_str "1RB0RD_1LC0RC_1RA1LD_1RE0LF_---1RB_0LB0RF".
Definition tm' := TM_from_str "1RB0RD_1LC0RC_1RA1LD_0RE0LF_---0LC_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4031.

Module TM4032.
Definition tm := TM_from_str "1RB0RD_1LC0RC_1RA1LD_1RE0LF_---1RB_0LB1LC".
Definition tm' := TM_from_str "1RB0RD_1LC0RC_1RA1LD_0RE0LF_---0LC_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4032.

Module TM4033.
Definition tm := TM_from_str "1RB0RF_1LC1RB_0LD1LD_1RE0LC_0RE1RA_1LE---".
Definition tm' := TM_from_str "1RB0RF_1LC0LE_0LD1LD_1RE0LC_0RE1RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4033.

Module TM4034.
Definition tm := TM_from_str "1RB0RF_1LC0LE_0LD1LD_1RE0LC_0RE1RA_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC0LE_0LD1LD_1RE0LC_0RE1RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4034.

Module TM4035.
Definition tm := TM_from_str "1RB0RF_1LC1RB_0LD1LD_1RE0LC_0RE1RA_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC0LE_0LD1LD_1RE0LC_0RE1RA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4035.

Module TM4036.
Definition tm := TM_from_str "1RB1RB_1LC1RF_---1LD_1RE0LB_1LC1RA_0RE0RD".
Definition tm' := TM_from_str "1RB0LE_1LC1RF_---1LD_1RE0LB_1LC1RA_0RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4036.

Module TM4037.
Definition tm := TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_---0RA_0LA0LC".
Definition tm' := TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_---0RA_0LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4037.

Module TM4038.
Definition tm := TM_from_str "1RB0RE_1LC0RF_---0RD_1RB1LE_1LD0LB_1RA1RF".
Definition tm' := TM_from_str "1RB0RF_1LC0RE_---1LD_1RB1LF_1RA1RE_1LD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4038.

Module TM4039.
Definition tm := TM_from_str "1RB1RF_1LC0RA_1LA0RD_1LB1LE_0LD---_0RB0LF".
Definition tm' := TM_from_str "1RB---_1LC0RE_1LE0LD_1LB0LA_1RB1RF_0RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4039.

Module TM4040.
Definition tm := TM_from_str "1RB1RF_1LC0RA_1LA0RD_1LB1LE_0LD---_0RB0LF".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4040.

Module TM4041.
Definition tm := TM_from_str "1RB1LC_1LC1RA_---0LD_0RA0LE_0LF0RE_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RE_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4041.

Module TM4042.
Definition tm := TM_from_str "1RB1LC_1LC1RA_---0LD_0RA0LE_0LF0RA_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RE_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4042.

Module TM4043.
Definition tm := TM_from_str "1RB0LE_1LC1RE_1RF0LD_1LA1LD_1RB0RC_---0LB".
Definition tm' := TM_from_str "1RB0LE_1LC1RE_1RF0LD_1LA1LD_1RB0RC_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4043.

Module TM4044.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0RC0LD_1LA---_0RE1RF_0RA0LE".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RC0LD_1LA---_0RE1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4044.

Module TM4045.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0RC0LD_1LA---_0RE1RF_0RA0RA".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RC0LD_1LA---_0RE1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4045.

Module TM4046.
Definition tm := TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LE_1RB1RE_1LB0RD".
Definition tm' := TM_from_str "1RB1RA_1LC0RA_---1RD_1RB1LE_1LB0LF_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4046.

Module TM4047.
Definition tm := TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LE_1RB1RE_1LB0LD".
Definition tm' := TM_from_str "1RB1RA_1LC0RA_---1RD_1RB1LE_1LB0LF_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4047.

Module TM4048.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0RC0LD_1LA---_1RA1RF_0RA0LE".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RC0LD_1LA---_1RA1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4048.

Module TM4049.
Definition tm := TM_from_str "1RB1LB_1LC0RE_0RC0LD_1LA---_1RA1RF_0RA0RA".
Definition tm' := TM_from_str "1RB1LB_1LC0RE_0RC0LD_1LA---_1RA1RF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4049.

Module TM4050.
Definition tm := TM_from_str "1RB1LF_1LC0RD_---0LD_1LA0RE_0LF0RB_1RB0LF".
Definition tm' := TM_from_str "1RB0LA_0LC0LF_1LE0RD_1LB0RF_1RF1LA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4050.

Module TM4051.
Definition tm := TM_from_str "1RB1RC_1LC0RA_0RF0LD_1LA1LE_1LA0RB_---1LA".
Definition tm' := TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LA1LE_1LA0RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4051.

Module TM4052.
Definition tm := TM_from_str "1RB1RC_1LC0RA_1RE0LD_1LA0RE_0LF0RA_1LD---".
Definition tm' := TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LA1LE_1LA0RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4052.

Module TM4053.
Definition tm := TM_from_str "1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA0RF_0LE---".
Definition tm' := TM_from_str "1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4053.

Module TM4054.
Definition tm := TM_from_str "1RB0LE_1LC1RB_0LA0LD_1RA1RE_1RF1LE_---0RB".
Definition tm' := TM_from_str "1RB0LE_1LC0RC_0LA0LD_1RA1RE_1RF1LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4054.

Module TM4055.
Definition tm := TM_from_str "1RB0RB_1LC1RA_0LF0LD_1RA1LE_1LD0LC_---1RD".
Definition tm' := TM_from_str "1RB0RB_1LC1RA_1LF0LD_1RA1LE_1LD0LC_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4055.

Module TM4056.
Definition tm := TM_from_str "1RB0LB_1LC0RF_1RE0LD_0LB0RC_0RA1RC_1LD---".
Definition tm' := TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LB0RC_0RA1RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4056.

Module TM4057.
Definition tm := TM_from_str "1RB0RB_1LC1RE_0LE0LD_0LB0LC_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LB_1LC1RE_0LE0LD_0LB0LC_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4057.

Module TM4058.
Definition tm := TM_from_str "1RB1RF_1LC1LE_1RD0LD_0LB1RE_0LA0RE_0RA---".
Definition tm' := TM_from_str "1RB1RE_1LC1LF_1RD0LD_0LB1RE_0RA---_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4058.

Module TM4059.
Definition tm := TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LB_0RC0RF_0LD---".
Definition tm' := TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LB_0RC0RF_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4059.

Module TM4060.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB1LF_0RA1LB_1LC---".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB1LF_0RA1LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4060.

Module TM4061.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1LA0LD_0LB1LF_1LA0RE_1LC---".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LB1LF_0RA1LB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4061.

Module TM4062.
Definition tm := TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_---0RC".
Definition tm' := TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4062.

Module TM4063.
Definition tm := TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA0LF_---0RB".
Definition tm' := TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4063.

Module TM4064.
Definition tm := TM_from_str "1RB0RB_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LB_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4064.

Module TM4065.
Definition tm := TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_0LD---".
Definition tm' := TM_from_str "1RB---_1LC0RC_1RE0LD_1LB0LA_0RE0RF_1RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4065.

Module TM4066.
Definition tm := TM_from_str "1RB0LE_1LC1RE_0RE0LD_1LB0LB_0LF1LA_---0RA".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1LB0LB_0LF1LE_1RF0LD_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4066.

Module TM4067.
Definition tm := TM_from_str "1RB1LF_1LC0RA_0RE0LD_1LB0RF_0LB1LA_0LE---".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LB0RE_1RB1LE_0LF---_0LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4067.

Module TM4068.
Definition tm := TM_from_str "1RB1LF_1LC0RA_0RE0LD_1LB0LB_0LB1LA_0LE---".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LB0RE_1RB1LE_0LF---_0LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4068.

Module TM4069.
Definition tm := TM_from_str "1RB1RA_1LC0RE_1LA0LD_1LB0RD_0RF1RB_---1LB".
Definition tm' := TM_from_str "1RB1RA_1LC0RE_1LA0LD_1LB0RD_1RF1RB_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4069.

Module TM4070.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_1RE---".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4070.

Module TM4071.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_1RE---".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4071.

Module TM4072.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LF_0RB0LE_1LC---".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4072.

Module TM4073.
Definition tm := TM_from_str "1RB1LE_1LC0RA_1LA0LD_1LB0LB_0LF---_0LB1LA".
Definition tm' := TM_from_str "1RB1LE_1LC0RA_1LA0LD_1LB0RE_0LF---_0LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4073.

Module TM4074.
Definition tm := TM_from_str "1RB1RB_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD".
Definition tm' := TM_from_str "1RB0LF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4074.

Module TM4075.
Definition tm := TM_from_str "1RB0RE_1LC1LE_1LA0LD_0LC---_1LF1RA_0LB0RB".
Definition tm' := TM_from_str "1RB0RE_1LC1LE_1LA0LD_0LC---_1LF1RA_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4075.

Module TM4076.
Definition tm := TM_from_str "1RB0LA_1LC1RA_1RE0LD_0RC1LA_0LB0RF_0RD---".
Definition tm' := TM_from_str "1RB0LA_1LC1RA_1RE0LD_0RC1LA_1RB0RF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4076.

Module TM4077.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LC1RB_1RD---_0RD0RA".
Definition tm' := TM_from_str "1LB0RB_0RC0RA_1LE1RD_1LE0RA_1LF0LC_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4077.

Module TM4078.
Definition tm := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC0LF_1RA0LB_0RD---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4078.

Module TM4079.
Definition tm := TM_from_str "1RB0RF_1LC1RF_0RE0LD_1LC0LD_0RA1RE_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC1RF_0RC1RD_0RA1LE_1LC0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4079.

Module TM4080.
Definition tm := TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LC1RB_1RA---_0RD0RA".
Definition tm' := TM_from_str "1LB0RB_0RC0RA_1LE1RD_1LE0RA_1LF0LC_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4080.

Module TM4081.
Definition tm := TM_from_str "1RB0RB_1LC0RA_0RD0LD_1LC1LE_1LF---_1RA0LB".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LB_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4081.

Module TM4082.
Definition tm := TM_from_str "1RB1LB_1LC1RE_0LE0LD_1RC0LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LB_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4082.

Module TM4083.
Definition tm := TM_from_str "1RB0RB_1LC1RE_0LE0LD_1RC0LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LB_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4083.

Module TM4084.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0LE0LD_1RC0LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4084.

Module TM4085.
Definition tm := TM_from_str "1RB0LE_1LC1RA_1RF0LD_0LE0LA_0RB0LF_---0RA".
Definition tm' := TM_from_str "1RB0LE_1LC1RA_0RA0LD_0LE0LA_1RC0LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4085.

Module TM4086.
Definition tm := TM_from_str "1RB1LC_1LC1RA_---0LD_0RE0LE_0LF0RE_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RE_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4086.

Module TM4087.
Definition tm := TM_from_str "1RB1LC_1LC1RA_---0LD_0RE0LE_0LF0RA_0RA0LC".
Definition tm' := TM_from_str "1RB1LC_1LB1RA_---0LD_0RE0LE_0LF0RE_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4087.

Module TM4088.
Definition tm := TM_from_str "1RB0LA_1LC0RD_---0LD_1LE0RF_0RE1LA_0LA0RB".
Definition tm' := TM_from_str "1RB0LA_0LC0LF_1LE0RD_1LB0RF_1RF1LA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4088.

Module TM4089.
Definition tm := TM_from_str "1RB0RC_1LC1RA_1RF0LD_1LE1LD_1LC0LA_---0LB".
Definition tm' := TM_from_str "1RB0RC_1LC1RA_1RF0LD_1LE1LD_1LC0LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4089.

Module TM4090.
Definition tm := TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE---_1LB0LF_0LC0RB".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD---_1LB0LE_0LF0RB_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4090.

Module TM4091.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LB_0LB0LF_0LB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LB_0LB1LF_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4091.

Module TM4092.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_1LE---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1LF_0LB0LE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4092.

Module TM4093.
Definition tm := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_1LC---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_0LB0LE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4093.

Module TM4094.
Definition tm := TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE1LC_1RA0RC_0LC---".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE1LC_1RA0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4094.

Module TM4095.
Definition tm := TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LA_1RA0LF_0LC1RB".
Definition tm' := TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LA_1RD0LF_0LC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4095.

Module TM4096.
Definition tm := TM_from_str "1RB1RA_1LC0LF_1LE0LD_1LE---_0RA1LF_0LB0RA".
Definition tm' := TM_from_str "1RB1RA_1LC0LF_1LE0LD_1LE---_1RE1LF_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4096.

Module TM4097.
Definition tm := TM_from_str "1RB0RD_1LC1RF_1LA0LD_1RE0LD_0LF---_1RA0RB".
Definition tm' := TM_from_str "1RB0RD_1LC1RF_1LA0LD_0RE0LD_1LC---_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4097.

Module TM4098.
Definition tm := TM_from_str "1RB---_1LC0RD_1LD0LD_1RE0LC_0LF0RF_1RE1RA".
Definition tm' := TM_from_str "1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4098.

Module TM4099.
Definition tm := TM_from_str "1RB1LF_1LC1RB_1LA0LD_1RE1LD_0RD0RB_---1LC".
Definition tm' := TM_from_str "1RB1LF_1LC1RB_1LA0LD_1RE1LD_1RE0RB_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4099.

Module TM4100.
Definition tm := TM_from_str "1RB0RF_1LC1RD_0LA0LD_1RE0LC_0RB---_1RA1LC".
Definition tm' := TM_from_str "1RB0RF_1LC1RD_0LA0LD_1RE0LC_0RB---_1RA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4100.

Module TM4101.
Definition tm := TM_from_str "1RB0RF_1LC---_1LD0LD_1RE1LF_1RA0RE_1LB0LD".
Definition tm' := TM_from_str "1RB0RE_1LC---_1LD1RD_1RF1LE_1LB0LD_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4101.

Module TM4102.
Definition tm := TM_from_str "1RB1LD_1LC0RC_1LA1RC_0LF0LE_1RB1LE_---0RB".
Definition tm' := TM_from_str "1RB1LD_1LC0RC_1LA1RC_1LF0LE_1RB1LE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4102.

Module TM4103.
Definition tm := TM_from_str "1RB0LD_1LC1RB_1LA1RC_---0LE_1RF1LE_1RA0RB".
Definition tm' := TM_from_str "1RB0LD_1LC1RB_1LA1RC_---0LE_1RF1LE_0RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4103.

Module TM4104.
Definition tm := TM_from_str "1RB1LA_1LC0RC_1LD1RC_0RA1LE_1LF0LA_---1LD".
Definition tm' := TM_from_str "1RB1LD_1LC0RC_1LA1RC_1LF0LE_1RB1LE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4104.

Module TM4105.
Definition tm := TM_from_str "1RB1LA_1LC0RC_1LD1RC_0RA1LE_0LF0LA_---0RB".
Definition tm' := TM_from_str "1RB1LD_1LC0RC_1LA1RC_1LF0LE_1RB1LE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4105.

Module TM4106.
Definition tm := TM_from_str "1RB0RC_1LC1RF_1LD1RC_0LC0LE_1RA1LE_---1RA".
Definition tm' := TM_from_str "1RB0RC_1LC1RF_1LD1RC_1LD0LE_1RA1LE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4106.

Module TM4107.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LA0LA_1RF0RC_---0RB".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RA0LA_1RF0RC_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4107.

Module TM4108.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD1RC_0RA0LA_1RF0RC_---0LA".
Definition tm' := TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA---_1RC0RF_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4108.

Module TM4109.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD1RC_0RF0LA_1RD0RC_---1LA".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RF0LA_1RD0RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4109.

Module TM4110.
Definition tm := TM_from_str "1RB1LA_1LC0LE_1LD1RC_1RF0LA_1RD0RC_---1RE".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RF0LA_1RD0RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4110.

Module TM4111.
Definition tm := TM_from_str "1RB0RF_1LC1RD_1LA1LC_---1RE_0RA1RE_0RA0LB".
Definition tm' := TM_from_str "1RB0RF_1LC1RE_1LA0RD_0RA1LB_---1RD_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4111.

Module TM4112.
Definition tm := TM_from_str "1RB0RF_1LC1RD_1LA1LC_---1RE_0RA1LB_0RA0LB".
Definition tm' := TM_from_str "1RB0RF_1LC1RE_1LA0RD_0RA1LB_---1RD_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4112.

Module TM4113.
Definition tm := TM_from_str "1RB0RF_1LC1RD_1LA1LC_---1LE_0RA1RE_0RA0LB".
Definition tm' := TM_from_str "1RB0RF_1LC1RE_1LA0RD_0RA1LB_---1RD_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4113.

Module TM4114.
Definition tm := TM_from_str "1RB1LE_1LC0RD_1LA1LC_1RA1RB_0LC0LF_0RC---".
Definition tm' := TM_from_str "1RB1LE_1LC0RD_1LA1LC_1RA1RB_0LC1LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4114.

Module TM4115.
Definition tm := TM_from_str "1RB1LD_1LC0RD_1RA1LC_0LF1RE_---0RF_1RA1LD".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_---1LD_1RA1LD_1RA1LF_0LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4115.

Module TM4116.
Definition tm := TM_from_str "1RB0RD_1LC0RE_1RA1LC_1RA1LE_0LD1RF_---0RD".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_---1LD_1RA1LD_1RA1LF_0LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4116.

Module TM4117.
Definition tm := TM_from_str "1RB1LA_1LC0RD_1RA1LC_1LE1RD_0LF0LA_---1LE".
Definition tm' := TM_from_str "1RB1LA_1LC0RD_1LA1LC_1LE1RD_0LF0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4117.

Module TM4118.
Definition tm := TM_from_str "1RB1LA_1LC0RD_1RA1LC_1LE1RD_0LF0LA_---0LD".
Definition tm' := TM_from_str "1RB1LA_1LC0RD_1LA1LC_1LE1RD_0LF0LA_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4118.

Module TM4119.
Definition tm := TM_from_str "1RB0RC_1LC1RA_0LD1LC_1LE1LA_1RF1RC_---0RE".
Definition tm' := TM_from_str "1RB0RD_1LC1RA_1RF1RD_0LE1LD_1LC1LA_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4119.

Module TM4120.
Definition tm := TM_from_str "1RB0LB_1LC0RB_0LD1LC_1RA1LE_---1LF_0RF0LA".
Definition tm' := TM_from_str "1RB0LB_1LC0RB_0LF0RD_---1LE_1LC0LA_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4120.

Module TM4121.
Definition tm := TM_from_str "1RB0LB_1LC0RB_0LD1LC_1RA1LE_---1LF_1RC0LA".
Definition tm' := TM_from_str "1RB0LB_1LC0RB_0LF0RD_---1LE_1LC0LA_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4121.

Module TM4122.
Definition tm := TM_from_str "1RB0LB_1LC0RB_0LD1LC_1RA1LE_---1LF_1LC0LA".
Definition tm' := TM_from_str "1RB0LB_1LC0RB_0LF0RD_---1LE_1LC0LA_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4122.

Module TM4123.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1LC0LF_---0LB".
Definition tm' := TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1RC0LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4123.

Module TM4124.
Definition tm := TM_from_str "1RB1LC_1LC0RE_0LD1LC_0RA0LF_0RE1RD_1LD---".
Definition tm' := TM_from_str "1RB1LC_1LA0RE_1RA0LD_0RA0LF_0RE1RD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4124.

Module TM4125.
Definition tm := TM_from_str "1RB0RE_1LC0RF_0RD1LC_---1LE_1RA1LF_0LE0RD".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_---1LD_1RA1LD_1RA1LF_0LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4125.

Module TM4126.
Definition tm := TM_from_str "1RB1RE_1LC1RA_0RD1LC_---0LE_1RF1LD_1RA0RC".
Definition tm' := TM_from_str "1RB1RE_1LC1LF_0RD1LC_---0LE_1RF1LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4126.

Module TM4127.
Definition tm := TM_from_str "1RB---_1LC0RF_0RD1LC_1RD0LE_0LC0RA_0RE0LA".
Definition tm' := TM_from_str "1RB---_1LC0RF_0RD1LC_1RD0LE_0LC0RA_0RE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4127.

Module TM4128.
Definition tm := TM_from_str "1RB1RA_1LC0RA_1LD1LC_1RE0LB_0LA0RF_---0RD".
Definition tm' := TM_from_str "1RB1RA_1LC0RA_1LD1LC_1RE0LB_1RB0RF_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4128.

Module TM4129.
Definition tm := TM_from_str "1RB0RD_1LC0RE_1RD1LC_1RA1LE_0LD1RF_---0RD".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_---1LD_1RA1LD_1RA1LF_0LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4129.

Module TM4130.
Definition tm := TM_from_str "1RB0RD_1LC0RE_1RD1LC_1RA1LE_0LD0RF_---1LD".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_---1LD_1RA1LD_1RA1LF_0LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4130.

Module TM4131.
Definition tm := TM_from_str "1RB1LF_1LC0RF_1RD1LC_---0RE_1RA1LF_0LE1RD".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_---1LD_1RA1LD_1RA1LF_0LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4131.

Module TM4132.
Definition tm := TM_from_str "1RB1LF_1LC0RF_1RD1LC_---0RE_1RA1LF_0LE0RC".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_0RD1LC_---1LE_1RA1LF_0LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4132.

Module TM4133.
Definition tm := TM_from_str "1RB0RE_1LC0RF_1RD1LC_---0RE_1RA1LF_0LE0RC".
Definition tm' := TM_from_str "1RB0RE_1LC0RF_0RD1LC_---1LE_1RA1LF_0LE0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4133.

Module TM4134.
Definition tm := TM_from_str "1RB1RC_1LC0LC_1RD1LC_---0RE_1LF1RE_0LB0LA".
Definition tm' := TM_from_str "1RB1RC_1LA0LC_1RD1LC_---0RE_1LF1RE_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4134.

Module TM4135.
Definition tm := TM_from_str "1RB1RF_1LC1RA_1RD1LC_1LA0RE_1RD0LD_---1LE".
Definition tm' := TM_from_str "1RB1RD_1LC1RA_0RD1LC_---1LE_1RF0LF_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4135.

Module TM4136.
Definition tm := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RD---".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB1RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4136.

Module TM4137.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1RA---".
Definition tm' := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4137.

Module TM4138.
Definition tm := TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RF_1LA1RB_---1RE".
Definition tm' := TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE1RF_1LA1RB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4138.

Module TM4139.
Definition tm := TM_from_str "1RB1RD_1LC0RD_1LA0LC_1RE0LF_0RA0LB_---1RA".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_1LA0LC_1RE---_0RA0LB_1RE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4139.

Module TM4140.
Definition tm := TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE0RB_1RF---_1RA0RB".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB1RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4140.

Module TM4141.
Definition tm := TM_from_str "1RB0RD_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Definition tm' := TM_from_str "1RB0RD_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4141.

Module TM4142.
Definition tm := TM_from_str "1RB0LD_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4142.

Module TM4143.
Definition tm := TM_from_str "1RB1LA_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4143.

Module TM4144.
Definition tm := TM_from_str "1RB1LA_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4144.

Module TM4145.
Definition tm := TM_from_str "1RB0LF_1LC0RA_0LD0LC_1LE0RB_1LA0LB_0RE---".
Definition tm' := TM_from_str "1RB---_1LC0RF_0LD0LC_1LE0RB_1LF0LB_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4145.

Module TM4146.
Definition tm := TM_from_str "1RB---_1LC1RE_0LD0LC_1RD0RB_1RA0RF_1LD1RE".
Definition tm' := TM_from_str "1RB---_1LC1RE_0LD0LC_1RD0RB_1RA1RF_0RB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4146.

Module TM4147.
Definition tm := TM_from_str "1RB1RE_1LC---_0LD0LC_1RD0RA_1RE1RF_1LC0RA".
Definition tm' := TM_from_str "1RB1RC_0LC---_1RC1RD_1LE0RA_0LF0LE_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4147.

Module TM4148.
Definition tm := TM_from_str "1RB1RE_1LC---_0LD0LC_1RD0RA_1RE0RF_0LA1LD".
Definition tm' := TM_from_str "1RB1RC_0LC---_1RC1RD_1LE0RA_0LF0LE_1RF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4148.

Module TM4149.
Definition tm := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RE1RA_1RF0RE_1RA---".
Definition tm' := TM_from_str "1RB1RA_1LC1LB_0RD0LC_1RE1RA_1RF0RE_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4149.

Module TM4150.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE0RF_1RA0RB_0LE---".
Definition tm' := TM_from_str "1RB---_1LC1RE_0RD0LC_1LE1RA_1RF0RB_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4150.

Module TM4151.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE0RF_1RA0RB_0LD---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE1RF_1RA0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4151.

Module TM4152.
Definition tm := TM_from_str "1RB1LA_1LC0RE_0RD0LC_1LB1RD_---1RF_1RA1LD".
Definition tm' := TM_from_str "1RB1LA_1LC0RE_0RD0LC_1LB1RD_---1RF_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4152.

Module TM4153.
Definition tm := TM_from_str "1RB0RF_1LC1RF_0RD0LC_0LB1RE_1LD0RA_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC1RF_0RC1RD_0RA1LE_1LC0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4153.

Module TM4154.
Definition tm := TM_from_str "1RB0RF_1LC1RF_0RD0LC_0LB1RE_0RA---_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC1RF_0RC1RD_0RA1LE_1LC0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4154.

Module TM4155.
Definition tm := TM_from_str "1RB0RF_1LC1LD_0RD0LC_0LB1RE_0RA1RF_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC1RF_0RC1RD_0RA1LE_1LC0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4155.

Module TM4156.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_1RA0RC_1RA---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_0LB0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4156.

Module TM4157.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_1RA0RC_0LA---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_0LB0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4157.

Module TM4158.
Definition tm := TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RE0RB_1RA0RC_0LD---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_0LB0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4158.

Module TM4159.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RA_0LB0RC_1RA---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_0LB0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4159.

Module TM4160.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RA_1RA0RC_1RA---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_0LB0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4160.

Module TM4161.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RA_1RA0RC_0LA---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_0LB0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4161.

Module TM4162.
Definition tm := TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RE0RA_1RA0RC_0LD---".
Definition tm' := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_0LB0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4162.

Module TM4163.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RE1LA_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RE1RA_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4163.

Module TM4164.
Definition tm := TM_from_str "1RB0RF_1LC1RF_1LD0LC_0RD1RE_0RA1LC_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC1RF_0RC1RD_0RA1LE_1LC0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4164.

Module TM4165.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA0RF_1RD0RB_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA1RF_1RD0RB_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4165.

Module TM4166.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA1RA_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RD1LA_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4166.

Module TM4167.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1LA1RA_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RD1LA_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4167.

Module TM4168.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1LA1LA_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RD1LA_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4168.

Module TM4169.
Definition tm := TM_from_str "1RB1RD_1LC1RD_1LD0LC_0RA0RE_---1RF_1RF1RA".
Definition tm' := TM_from_str "1RB1RD_1LC1LF_1LD0LC_0RA0RE_---1RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4169.

Module TM4170.
Definition tm := TM_from_str "1RB1RD_1LC0LA_1LD0LC_0RA0RE_---1RF_1RF1RA".
Definition tm' := TM_from_str "1RB1RD_1LC0RA_1LD0LC_0RA0RE_---1RF_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4170.

Module TM4171.
Definition tm := TM_from_str "1RB1RA_1LC0LE_1LD0LC_0RA1LE_0LB0RF_0LD---".
Definition tm' := TM_from_str "1RB---_1LC0LF_1LD0LC_0RE1LF_1RB1RE_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4171.

Module TM4172.
Definition tm := TM_from_str "1RB1RA_1LC0LE_1LD0LC_0RA1LF_0LB0RA_0LB---".
Definition tm' := TM_from_str "1RB---_1LC0LF_1LD0LC_0RE1LF_1RB1RE_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4172.

Module TM4173.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RA0LB_0RF---_1RD1LD".
Definition tm' := TM_from_str "1RB1LE_1LC1RE_1LD0LC_0RA0LB_0RF---_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4173.

Module TM4174.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RA0LB_0RF---_1RD1LA".
Definition tm' := TM_from_str "1RB1LE_1LC1RE_1LD0LC_0RA0LB_0RF---_1RD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4174.

Module TM4175.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1RD0LC_1RE---_0RF1RB_1RA0LB".
Definition tm' := TM_from_str "1RB1RF_1LC0RD_0RD0LC_1LE---_1RA0LB_0RE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4175.

Module TM4176.
Definition tm := TM_from_str "1RB1LD_1LC0LC_0RA1LB_1RE0RA_0RF0RD_1LA---".
Definition tm' := TM_from_str "1RB1LD_1LC0LC_0RA1LB_1RE0RA_1RF0RD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4176.

Module TM4177.
Definition tm := TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_0LB0RA_0LA---".
Definition tm' := TM_from_str "1RB1RE_1LC---_1LE1LD_1LC0RA_1RD0LF_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4177.

Module TM4178.
Definition tm := TM_from_str "1RB1RA_1LC0RD_1RA1LB_1RE1RB_0LF1RC_---1LE".
Definition tm' := TM_from_str "1RB0LD_1LC0RE_1RA1LB_0LF1RC_1RD1RB_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4178.

Module TM4179.
Definition tm := TM_from_str "1RB1RA_1LC0RD_1LD1LB_0RE1LF_---1RA_0LC0RC".
Definition tm' := TM_from_str "1RB1RA_1LC0RD_1LD1LB_0RE1LF_---1RA_0LC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4179.

Module TM4180.
Definition tm := TM_from_str "1RB---_1LC0LF_1RD1LB_1RE0RD_1RA0RB_1LB1LF".
Definition tm' := TM_from_str "1RB---_1LC0LD_1RE0RD_1LB1LD_1RF0RE_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4180.

Module TM4181.
Definition tm := TM_from_str "1RB1LF_1LC0RD_1LA0RB_0RB0LE_1RD---_0LB0LD".
Definition tm' := TM_from_str "1RB1LF_1LC0RD_1LA0RB_0RB1LE_1RC---_0LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4181.

Module TM4182.
Definition tm := TM_from_str "1RB1RD_1LC0LF_0RA0LB_1RE0RF_---1LA_1LB0RA".
Definition tm' := TM_from_str "1RB1RD_1LC0LF_0RA0LB_1RE0RF_---0RF_1LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4182.

Module TM4183.
Definition tm := TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC1RF_0LB1RC_1RA---".
Definition tm' := TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC1RF_0LB1RC_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4183.

Module TM4184.
Definition tm := TM_from_str "1RB0RD_1LC0LE_1RA0LB_0RC1RF_1RB0LE_1RA---".
Definition tm' := TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC1RF_0LB1RC_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4184.

Module TM4185.
Definition tm := TM_from_str "1RB---_1LC0RD_0LD0LB_1RE1RB_1LB0RF_0RB0RA".
Definition tm' := TM_from_str "1RB---_1LC0RD_0LD0LB_1RE1RB_0LF0RF_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4185.

Module TM4186.
Definition tm := TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RE0LF_1RA0LD_0RA---".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RE1LF_1RA0LD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4186.

Module TM4187.
Definition tm := TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA0LF_1LC---".
Definition tm' := TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA1LF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4187.

Module TM4188.
Definition tm := TM_from_str "1RB0RF_1LC0RA_0LD0LB_0LE0LB_1RA0RF_1RA---".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_0LD0LB_0LE0LB_1RA0RE_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4188.

Module TM4189.
Definition tm := TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE0LF_1RA0RE_1LC---".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE1LF_1RA0RE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4189.

Module TM4190.
Definition tm := TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE1RD_1RA0LF_1LA---".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_0LD0LB_0LE0LF_1RA0LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4190.

Module TM4191.
Definition tm := TM_from_str "1RB1RD_1LC0RA_0LD0LB_0LE0LF_1RA0RE_1LC---".
Definition tm' := TM_from_str "1RB1RD_1LC0RA_0LD0LB_0LE1LF_1RA0RE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4191.

Module TM4192.
Definition tm := TM_from_str "1RB---_1LC1RE_0LD0LB_1RA0LF_0RB1RE_1LD1RB".
Definition tm' := TM_from_str "1RB---_1LC1RE_0LD0LB_1RA0LF_0RB1LF_1LD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4192.

Module TM4193.
Definition tm := TM_from_str "1RB1LB_1LC0RB_0LD0LB_1RA1LE_---1LF_0RA0LC".
Definition tm' := TM_from_str "1RB---_1LC0RB_0LD0LB_1RA1LE_---1LF_1LC0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4193.

Module TM4194.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA0LD".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4194.

Module TM4195.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1LF---_0RA1RF".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4195.

Module TM4196.
Definition tm := TM_from_str "1RB1RA_1LC0RF_0RD0LB_---1RE_0RA1RD_1LB1RA".
Definition tm' := TM_from_str "1RB1RA_1LC0RF_0RD0LB_---1RE_0RA1RD_1LB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4196.

Module TM4197.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_0LA---_0RA1RF".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4197.

Module TM4198.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_0LA---_0RA0LD".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4198.

Module TM4199.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_0LA---_0RA0LA".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4199.

Module TM4200.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_1LD---_0RA1RF".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4200.
