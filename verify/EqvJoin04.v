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

Module TM4201.
Definition tm := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF0RE_1LD---_0RA0LA".
Definition tm' := TM_from_str "1RB1RD_1LC0LC_0RD0LB_1RF1RE_1RF---_0RA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4201.

Module TM4202.
Definition tm := TM_from_str "1RB0RF_1LC0RE_0RD0LB_---1RA_1LF0RC_1LB1RA".
Definition tm' := TM_from_str "1RB0RF_1LC0RE_0RD0LB_---1RA_1LF0RC_1LB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4202.

Module TM4203.
Definition tm := TM_from_str "1RB0RF_1LC0LB_1LD0LB_1RE0RD_0RA1RD_0RD---".
Definition tm' := TM_from_str "1RB1RF_1LC0LB_1LD0LB_1RE0RD_0RA1RD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4203.

Module TM4204.
Definition tm := TM_from_str "1RB1RC_1LC1RE_1LD0LB_1RA1LC_1LE0RF_---1RA".
Definition tm' := TM_from_str "1RB1RC_1LC1RE_1LD0LB_1RE1LC_1LE0RF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4204.

Module TM4205.
Definition tm := TM_from_str "1RB1RA_1LC0RB_1LD0LB_1RA1LE_---1LF_1RA1LC".
Definition tm' := TM_from_str "1RB1RA_1LC0RB_1LD0LB_0RE1LE_---1LF_1RA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4205.

Module TM4206.
Definition tm := TM_from_str "1RB1RE_1LC0RF_1LD0LB_0RA1LB_---1RB_1LC1RA".
Definition tm' := TM_from_str "1RB1RE_1LC0RF_1LD0LB_0RA1LB_---0LF_1LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4206.

Module TM4207.
Definition tm := TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA1LE_1LF0RC_0RC---".
Definition tm' := TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA1LE_1LF0RC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4207.

Module TM4208.
Definition tm := TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA1LE_0LF0RC_1LC---".
Definition tm' := TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA1LE_1LF0RC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4208.

Module TM4209.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RD0LB_---1RE_1RE0RA_1RC1RE".
Definition tm' := TM_from_str "1RB0RF_1LC1RB_0RD0LB_---0LE_1RE0RA_1RC1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4209.

Module TM4210.
Definition tm := TM_from_str "1RB0RD_1LC1RB_1RD0LB_1RF1RE_1RE0RA_---0LB".
Definition tm' := TM_from_str "1RB0RD_1LC1RB_1RD0LB_1RF1RE_1RE0RA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4210.

Module TM4211.
Definition tm := TM_from_str "1RB0RD_1LC1RB_1RD0LB_0RF1RE_1RE0RA_---0LA".
Definition tm' := TM_from_str "1RB0RD_1LC1RB_1RD0LB_1RF1RE_1RE0RA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4211.

Module TM4212.
Definition tm := TM_from_str "1RB0RE_1LC1RB_1RD0LB_---0LE_1RC1RF_1RF0RA".
Definition tm' := TM_from_str "1RB0RF_1LC1RB_0RD0LB_---0LE_1RE0RA_1RC1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4212.

Module TM4213.
Definition tm := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LE_1RC0RE_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4213.

Module TM4214.
Definition tm := TM_from_str "1RB0RD_1LC1LF_1RD0LB_0RE1RD_---1RA_1LC1RF".
Definition tm' := TM_from_str "1RB0RE_1LC1RB_1RE0LD_1LC1LB_0RF1RE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4214.

Module TM4215.
Definition tm := TM_from_str "1RB1LD_1LC0RB_1RD0LB_1LE0RC_1RC1LF_1LA---".
Definition tm' := TM_from_str "1RB1LD_1LC0RB_1RD0LB_1LE0RC_1RD1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4215.

Module TM4216.
Definition tm := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA1LA_1RC1RC_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA1LA_1LC1RC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4216.

Module TM4217.
Definition tm := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA1LA_1RC1RC_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4217.

Module TM4218.
Definition tm := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA1LA_1RC1RC_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1LC_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4218.

Module TM4219.
Definition tm := TM_from_str "1RB0RE_1LC0RF_1RD0LB_---1LA_1LB1RA_1LE0RC".
Definition tm' := TM_from_str "1RB0RF_1LC0RE_0RD0LB_---1RA_1LF0RC_1LB1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4219.

Module TM4220.
Definition tm := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0LD_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4220.

Module TM4221.
Definition tm := TM_from_str "1RB1LA_1LC0RD_---1RA_1LE1RD_0LE1LF_1LC0LA".
Definition tm' := TM_from_str "1RB1LA_1LA0RC_1LD1RC_0LD1LE_1LF0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4221.

Module TM4222.
Definition tm := TM_from_str "1RB0LB_1LC1LD_---1RA_1LE1RF_1RD1LF_0RA0RD".
Definition tm' := TM_from_str "1RB0LB_0LC1LD_---1LD_1LE1RF_1RD1LF_0RA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4222.

Module TM4223.
Definition tm := TM_from_str "1RB0RC_1LC1RF_1LD1RA_0LE0LF_---1LF_0LA0LC".
Definition tm' := TM_from_str "1RB0RC_0RC1RF_1LD1RA_0LE0LF_---1LF_0LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4223.

Module TM4224.
Definition tm := TM_from_str "1RB0LD_1LC1RF_---1RA_1LA1LE_1RC1LD_1RA0RC".
Definition tm' := TM_from_str "1RB0LC_0LC1RF_1LA1LD_1RE1LC_---1RA_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4224.

Module TM4225.
Definition tm := TM_from_str "1RB1LE_1LC0RB_1RD1LA_0RE1RD_1LF0LC_1LA---".
Definition tm' := TM_from_str "1RB---_1LC0RB_1RE1LD_1RB1LF_0RF1RE_0LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4225.

Module TM4226.
Definition tm := TM_from_str "1RB0LB_1LC0RB_0LD1LA_0RA1LE_0LF---_0LA0RC".
Definition tm' := TM_from_str "1RB0LB_1LC0RB_0LD1LA_1RE1LE_0LF---_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4226.

Module TM4227.
Definition tm := TM_from_str "1RB0LB_1LC0RB_0LD1LA_0RA1LE_0LF---_0LA0RA".
Definition tm' := TM_from_str "1RB0LB_1LC0RB_0LD1LA_1RE1LE_0LF---_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4227.

Module TM4228.
Definition tm := TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RD_0LD---".
Definition tm' := TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_1RD0LA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4228.

Module TM4229.
Definition tm := TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA1RC_0LD---".
Definition tm' := TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4229.

Module TM4230.
Definition tm := TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0LC_0LD---".
Definition tm' := TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA0LC_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4230.

Module TM4231.
Definition tm := TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0LA_0LD---".
Definition tm' := TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_1RD0LA_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4231.

Module TM4232.
Definition tm := TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_1LA---".
Definition tm' := TM_from_str "1RB---_1LC0RB_0LE1LD_1RB0LC_0RD1LF_0LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4232.

Module TM4233.
Definition tm := TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA0LF_0RE---".
Definition tm' := TM_from_str "1RB---_1LC0RB_0LE1LD_1RB0LC_0RD1LF_0LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4233.

Module TM4234.
Definition tm := TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA0LF_0LD---".
Definition tm' := TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0LA1LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4234.

Module TM4235.
Definition tm := TM_from_str "1RB0LA_1LC0RD_---1LA_0RA1RE_1RF1RB_1LD1RC".
Definition tm' := TM_from_str "1RB1RC_1LC0RE_---1LD_1RB0LD_0RD1RF_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4235.

Module TM4236.
Definition tm := TM_from_str "1RB0LB_1LC0RD_---1LA_0LA1RE_0RF0LB_1LF1RD".
Definition tm' := TM_from_str "1RB0LB_1LC0RD_---1LA_0LA1RE_0RF1LC_1LF1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4236.

Module TM4237.
Definition tm := TM_from_str "1RB0LB_1LC0RD_---1LA_0LA1RE_0RF1LC_0LA1RD".
Definition tm' := TM_from_str "1RB0LB_1LC0RD_---1LA_0LE1RE_0RF0LB_0LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4237.

Module TM4238.
Definition tm := TM_from_str "1RB0LB_1LC0RD_---1LA_0LA1RE_0RF0LB_0LA1RD".
Definition tm' := TM_from_str "1RB0LB_1LC0RD_---1LA_0LE1RE_0RF0LB_0LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4238.

Module TM4239.
Definition tm := TM_from_str "1RB1LB_1LC0RD_1RA1LA_---1RE_0LF1RB_0LA1LF".
Definition tm' := TM_from_str "1RB1LB_1LC0RD_0RD1LA_---1RE_0LF1RB_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4239.

Module TM4240.
Definition tm := TM_from_str "1RB0LF_1LC0RD_1LF1LA_---0RE_0RB0RF_0LA1LF".
Definition tm' := TM_from_str "1RB0LF_1LC0RD_1RF1LA_---0RE_0RB0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4240.

Module TM4241.
Definition tm := TM_from_str "1RB0RE_1LC0RD_---1LA_1LE1RD_0LF0LA_1RA0LC".
Definition tm' := TM_from_str "1RB1RC_1LA0LC_1RD1LC_---0RE_1LF1RE_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4241.

Module TM4242.
Definition tm := TM_from_str "1RB1LF_1LC0RD_0LF1LA_1RE0RD_0LE1LC_0LA---".
Definition tm' := TM_from_str "1RB1LF_1LC0RB_0RC1RD_0LD1LE_0LF1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4242.

Module TM4243.
Definition tm := TM_from_str "1RB1LF_1LC0RD_0LF1LA_0RE0RD_0LB0LA_0LA---".
Definition tm' := TM_from_str "1RB1LF_1LC0RB_0RC1RD_0LD1LE_0LF1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4243.

Module TM4244.
Definition tm := TM_from_str "1RB0LA_1LC0RD_---1LA_1RE1LA_1RF0RB_1RA1LF".
Definition tm' := TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RF_1RA1LE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4244.

Module TM4245.
Definition tm := TM_from_str "1RB0LE_1LC1RD_---1LA_0RB1RE_1LC1RF_0LB0RA".
Definition tm' := TM_from_str "1RB0LB_1LC1RD_---1LA_0LE1RE_1LC1RF_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4245.

Module TM4246.
Definition tm := TM_from_str "1RB0LE_1LC1RD_---1LA_0RB1RE_1LC1RF_0LB0RA".
Definition tm' := TM_from_str "1RB0LB_1LC1RD_---1LA_0RB1RE_1LC1RF_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4246.

Module TM4247.
Definition tm := TM_from_str "1RB0LE_1LC1RD_---1LA_0RB1RE_1LC1RF_0LB0RA".
Definition tm' := TM_from_str "1RB0LB_1LC1RD_---1LA_0RB1RE_1LC1RF_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4247.

Module TM4248.
Definition tm := TM_from_str "1RB0LA_1LC1RD_0RC1LA_1RE1LD_1RA0RF_---0RB".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1RB0LC_1RE1LD_1RC0RF_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4248.

Module TM4249.
Definition tm := TM_from_str "1RB1RC_1LC1LA_1LD0RA_1RC0LE_0LF---_0RB1LB".
Definition tm' := TM_from_str "1RB0LE_1LC1LD_1LA0RD_1RB1RC_0LF---_0RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4249.

Module TM4250.
Definition tm := TM_from_str "1RB1RC_1LC1LA_1LD0RA_0RB0LE_0LF---_0RB1LB".
Definition tm' := TM_from_str "1RB0LE_1LC1LD_1LA0RD_1RB1RC_0LF---_0RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4250.

Module TM4251.
Definition tm := TM_from_str "1RB1RC_1LC1LE_1LD0RA_1RE0LB_1LF1RE_---1RC".
Definition tm' := TM_from_str "1RB0LB_1LC1LE_1LA0RD_1RB1RC_1LF1RE_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4251.

Module TM4252.
Definition tm := TM_from_str "1RB1LD_1LC0RD_---0RA_1LE0RF_1LA0LB_0RA1RE".
Definition tm' := TM_from_str "1RB1LE_1LC0RE_---1LD_1LA0LB_1LD0RF_0RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4252.

Module TM4253.
Definition tm := TM_from_str "1RB1LD_1LC0RB_0LE0RA_1LC0LF_1RA1LA_---0LB".
Definition tm' := TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1RC0LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4253.

Module TM4254.
Definition tm := TM_from_str "1RB1LD_1LC0RE_1LA0RA_0LB0LE_0RB0LF_1RE---".
Definition tm' := TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RB0LE_1RD---_0LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4254.

Module TM4255.
Definition tm := TM_from_str "1RB1LC_1RC1RC_1RD1LE_0LA0RA_1LF0LA_---0LA".
Definition tm' := TM_from_str "1RB1LC_1RC1RC_1RD1LE_0LA0RA_1LF0LA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4255.

Module TM4256.
Definition tm := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA1LE_---0LF_1LB1RA".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA1LF_---0LF_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4256.

Module TM4257.
Definition tm := TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RC_0LA1LD_---1RA".
Definition tm' := TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LA1LD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4257.

Module TM4258.
Definition tm := TM_from_str "1RB0LE_1RC1RA_1RD0RF_1LA0RB_0RC1LA_1LD---".
Definition tm' := TM_from_str "1RB0LE_1RC1RA_1RD1RF_1LA0RB_0RC1LA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4258.

Module TM4259.
Definition tm := TM_from_str "1RB1LF_1RC1LD_1RD0RA_0LB1RE_---0LF_1RA1LB".
Definition tm' := TM_from_str "1RB1LF_1RC1LD_1RD0RA_0LB1RE_---0LF_1LB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4259.

Module TM4260.
Definition tm := TM_from_str "1RB1LF_1RC1LD_1RD0RA_0LB0RE_---0LF_1LB---".
Definition tm' := TM_from_str "1RB1LF_1RC1LD_1RD0RA_0LB1RE_---0LF_1LB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4260.

Module TM4261.
Definition tm := TM_from_str "1RB0LF_1RC1LE_1RD0LB_1LB0RC_0LA1LC_---1RD".
Definition tm' := TM_from_str "1RB1LF_1RC1LE_1RD0LB_1LB0RC_0LA1LC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4261.

Module TM4262.
Definition tm := TM_from_str "1RB1RF_1RC1LD_1RD0LA_1LB0RE_---0LD_1RA0RF".
Definition tm' := TM_from_str "1RB1RF_1RC1LD_1RD1RA_1LB0RE_---0LD_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4262.

Module TM4263.
Definition tm := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LE---".
Definition tm' := TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4263.

Module TM4264.
Definition tm := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LE---".
Definition tm' := TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4264.

Module TM4265.
Definition tm := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RC---".
Definition tm' := TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4265.

Module TM4266.
Definition tm := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RA---".
Definition tm' := TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4266.

Module TM4267.
Definition tm := TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RA---".
Definition tm' := TM_from_str "1RB1RF_1RC0LD_1RD0LA_1LB1LE_0LB0RE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4267.

Module TM4268.
Definition tm := TM_from_str "1RB---_1RC0LF_1RD1RE_1LC0RA_0RB1LB_0LE1LC".
Definition tm' := TM_from_str "1RB---_1RC0LE_1RD1RF_1LB0RA_0LF1LC_0RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4268.

Module TM4269.
Definition tm := TM_from_str "1RB1LF_1RC0LA_1RD0RB_1LD1LE_1LB1RA_---0LE".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA1LF_---0LF_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4269.

Module TM4270.
Definition tm := TM_from_str "1RB0LA_1RC0RB_1RD1LE_0LE0RE_0RF1LA_1LB---".
Definition tm' := TM_from_str "1RB0LA_1RC0RB_1RD1LE_0LE0RE_1RF1LA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4270.

Module TM4271.
Definition tm := TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LE0LB_---0LA_0RF1LA".
Definition tm' := TM_from_str "1RB1LF_1RC1LA_1RD0RC_0LE0LB_---0LF_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4271.

Module TM4272.
Definition tm := TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LE0LB_---0LA_1LA0RB".
Definition tm' := TM_from_str "1RB1LF_1RC1LA_1RD0RC_0LE0LB_---0LF_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4272.

Module TM4273.
Definition tm := TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LE0LB_---0LA_1LA1LA".
Definition tm' := TM_from_str "1RB1LF_1RC1LA_1RD0RC_0LE0LB_---0LF_1RB1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4273.

Module TM4274.
Definition tm := TM_from_str "1RB---_1RC1LF_1RD0LC_0RE1RA_0LF0RD_1LC1LC".
Definition tm' := TM_from_str "1RB---_1RC1LF_1RD0LC_0RE1RA_0LF0RD_1RE1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4274.

Module TM4275.
Definition tm := TM_from_str "1RB---_1RC1LF_1RD0LC_0RE1RA_0LF0RD_1LC0RB".
Definition tm' := TM_from_str "1RB---_1RC1LF_1RD0LC_0RE1RA_0LF0RD_1RE1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4275.

Module TM4276.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD0RD_1LE1RA_0LA0LF_1RE0LF".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4276.

Module TM4277.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_0RD0LF".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4277.

Module TM4278.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD0RD_1LE1RA_0LA0LF_0RD0LF".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4278.

Module TM4279.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_0LA0LF_0RD0LE".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_0LA0LF_1RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4279.

Module TM4280.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD0RD_1LE1RA_0LA0LF_0LD0LE".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_0LD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4280.

Module TM4281.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD0RD_1LE1RA_0LA0LF_1LB0LE".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1LB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4281.

Module TM4282.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD0RD_1LE1RA_1LF0LE_1LB0LA".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_1LF0LE_1LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4282.

Module TM4283.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1RC_1LE1RA_0LF0LE_1RF0RD".
Definition tm' := TM_from_str "1RB0RD_1LC---_1RD1RC_1LE1RA_0LF0LE_1RF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4283.

Module TM4284.
Definition tm := TM_from_str "1RB0RA_1RC0RD_1RD---_1LE0LF_1RA1LD_1LD1LF".
Definition tm' := TM_from_str "1RB0RA_1RC0RD_1RD---_1LE0LF_1RA0RF_1LD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4284.

Module TM4285.
Definition tm := TM_from_str "1RB0RF_1RC1LB_1RD0LC_1LE0RE_1RA1LC_---0RE".
Definition tm' := TM_from_str "1RB0RD_1RC1LB_1RD0LC_1LE0RF_---1LC_1RA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4285.

Module TM4286.
Definition tm := TM_from_str "1RB0LD_1RC1RA_1RD0LB_1RE0RA_0LF---_0LA1LF".
Definition tm' := TM_from_str "1RB0LD_1RC1RA_1RD1RB_1RE0RA_0LF---_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4286.

Module TM4287.
Definition tm := TM_from_str "1RB0RC_1RC1RB_1RD1RA_1RE0LF_1LD---_0LA1LF".
Definition tm' := TM_from_str "1RB0RC_1RC0LC_1RD1RA_1RE0LF_1LD---_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4287.

Module TM4288.
Definition tm := TM_from_str "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_1LD---".
Definition tm' := TM_from_str "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4288.

Module TM4289.
Definition tm := TM_from_str "1RB0LE_1RC0LB_1RD0RF_1RE0RB_1LA0RD_0LB---".
Definition tm' := TM_from_str "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4289.

Module TM4290.
Definition tm := TM_from_str "1RB0LC_1RC0RA_1LD1LF_1LE0LA_1RB1LE_---0RB".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_1LD1LF_1RE0LA_1RB1LE_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4290.

Module TM4291.
Definition tm := TM_from_str "1RB1LA_1RC1RE_1LD1RC_1RB0LA_1RF0RC_---0LA".
Definition tm' := TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA---_1RC0RF_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4291.

Module TM4292.
Definition tm := TM_from_str "1RB1LA_1RC1RE_1LD1RC_0RA0LA_1RF0RC_---0LA".
Definition tm' := TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA---_1RC0RF_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4292.

Module TM4293.
Definition tm := TM_from_str "1RB1LA_1RC1RE_1LD1RC_1RF0LA_1RD0RC_---1RE".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RF0LA_1RD0RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4293.

Module TM4294.
Definition tm := TM_from_str "1RB1LA_1RC1RE_1LD1RC_0RF0LA_1RD0RC_---1LA".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RF0LA_1RD0RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4294.

Module TM4295.
Definition tm := TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_---0RA".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4295.

Module TM4296.
Definition tm := TM_from_str "1RB1LA_1RC0LE_1LD1RC_1RF0LA_1RD0RC_---1RE".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD1RC_1RF0LA_1RD0RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4296.

Module TM4297.
Definition tm := TM_from_str "1RB1RE_1RC1LB_1LD1RF_0RD1LA_---0LD_1RA0RC".
Definition tm' := TM_from_str "1RB1LD_1RC1LB_1LA1RF_1RB1RE_---0LA_1RD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4297.

Module TM4298.
Definition tm := TM_from_str "1RB1RE_1RC1LB_1LD1RF_1LB1LA_---0LD_1RA0RC".
Definition tm' := TM_from_str "1RB1RE_1RC1LB_1LD1RF_0RD1LA_---0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4298.

Module TM4299.
Definition tm := TM_from_str "1RB1LC_1RC1RE_1LD0LD_1LE1LA_0RB0LF_---1LA".
Definition tm' := TM_from_str "1RB1LC_1RC1RE_1LD0LD_1LE1LA_0RB1LF_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4299.

Module TM4300.
Definition tm := TM_from_str "1RB0LE_1RC1RD_1LD1RC_1LA0RB_0LF---_0LC1LD".
Definition tm' := TM_from_str "1RB0LE_1RC1RD_1LD1RC_1LA0RB_0LF---_0LC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4300.

Module TM4301.
Definition tm := TM_from_str "1RB1LA_1RC0LD_1LD0RE_1LA1LB_0RF---_0RA1RB".
Definition tm' := TM_from_str "1RB1LA_1RC0LD_1LD0RE_1LA1LB_0RF---_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4301.

Module TM4302.
Definition tm := TM_from_str "1RB0RF_1RC0LB_1LD1RE_0RB1LB_---1RF_1LC0RA".
Definition tm' := TM_from_str "1RB0RF_1RC0LB_1LD1RE_1LB1LB_---1RF_1LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4302.

Module TM4303.
Definition tm := TM_from_str "1RB0LB_1RC1LC_1LD0RC_1LE1RB_0LA1LF_---0RB".
Definition tm' := TM_from_str "1RB0LB_1RC1LC_1LD0RC_1LE1RB_0LA1LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4303.

Module TM4304.
Definition tm := TM_from_str "1RB---_1RC0RF_1LD0LE_1RB0LC_1RC0LE_0RD1RA".
Definition tm' := TM_from_str "1RB---_1RC0RF_1LD1LE_1RB0LC_0LC1RD_0RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4304.

Module TM4305.
Definition tm := TM_from_str "1RB0LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_1RE---".
Definition tm' := TM_from_str "1RB1LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4305.

Module TM4306.
Definition tm := TM_from_str "1RB0LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_1LD---".
Definition tm' := TM_from_str "1RB1LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4306.

Module TM4307.
Definition tm := TM_from_str "1RB0LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_1LC---".
Definition tm' := TM_from_str "1RB1LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4307.

Module TM4308.
Definition tm := TM_from_str "1RB1LE_1RC---_1LD0RC_0LA0LC_---1LF_1LD0LD".
Definition tm' := TM_from_str "1RB1LF_1RC---_1LD0RC_0LE0LC_1RB1LA_1LD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4308.

Module TM4309.
Definition tm := TM_from_str "1RB1LE_1RC1LC_1LD0RC_0LA0LC_---1LF_0RB0LD".
Definition tm' := TM_from_str "1RB1LF_1RC---_1LD0RC_0LE0LC_1RB1LA_1LD0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4309.

Module TM4310.
Definition tm := TM_from_str "1RB1LB_1RC0RD_1LD0LB_1RE0LC_0LD0RF_0RA---".
Definition tm' := TM_from_str "1RB1RE_1RC0RD_1LD0LB_1RE0LC_0LD0RF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4310.

Module TM4311.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD0RA_0LE0LC_0RB0LF_1LD0RB".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD0RA_0LE0LC_0RB0LF_1LD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4311.

Module TM4312.
Definition tm := TM_from_str "1RB0RF_1RC0RD_1LD0RA_0LE0LC_0RB1LC_0RD---".
Definition tm' := TM_from_str "1RB0RF_1RC0RD_1LD0RA_0LE0LC_0RB1LC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4312.

Module TM4313.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LD1LF_0LD---".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0RE1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4313.

Module TM4314.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0LD1LF_0RA---".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_1LD0RA_0LA0LC_0RE1LF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4314.

Module TM4315.
Definition tm := TM_from_str "1RB0LB_1RC1LC_1LD0RC_1LE0RC_0LA1LF_---1LD".
Definition tm' := TM_from_str "1RB0LB_1RC1LC_1LD0RC_1LE1RB_0LA1LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4315.

Module TM4316.
Definition tm := TM_from_str "1RB0LB_1RC1LC_1LD0RC_1LE0RC_0LA1LF_---0RB".
Definition tm' := TM_from_str "1RB0LB_1RC1LC_1LD0RC_1LE1RB_0LA1LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4316.

Module TM4317.
Definition tm := TM_from_str "1RB1LF_1RC1RB_1LD0RE_1LA1LC_0RB0LC_---1RD".
Definition tm' := TM_from_str "1RB1LF_1RC1RB_1LD0RE_1LA1LC_0RB0LC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4317.

Module TM4318.
Definition tm := TM_from_str "1RB0LF_1RC1RB_1LD0RE_1LA1LC_0RB0LC_---1LD".
Definition tm' := TM_from_str "1RB1LF_1RC1RB_1LD0RE_1LA1LC_0RB0LC_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4318.

Module TM4319.
Definition tm := TM_from_str "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC1LF_1RD---".
Definition tm' := TM_from_str "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4319.

Module TM4320.
Definition tm := TM_from_str "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_1RE---".
Definition tm' := TM_from_str "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4320.

Module TM4321.
Definition tm := TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LE1LC_1LA1LF_0LC---".
Definition tm' := TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LE1LC_1LA1LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4321.

Module TM4322.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LF1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_1LE1LB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4322.

Module TM4323.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LF1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LD1LA_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4323.

Module TM4324.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LF1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA1RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4324.

Module TM4325.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LF1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4325.

Module TM4326.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LF1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA1LA_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4326.

Module TM4327.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LF1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LB0LE_1RD0LE_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4327.

Module TM4328.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LF1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LB0LE_0RC0LE_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4328.

Module TM4329.
Definition tm := TM_from_str "1RB---_1RC1LD_1LD1RF_1RE0LD_0LB0RB_1LE0RA".
Definition tm' := TM_from_str "1RB---_1RC1LD_1LD1RF_1RE0LD_0LB0LC_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4329.

Module TM4330.
Definition tm := TM_from_str "1RB---_1RC1LD_1LD1RF_1RE0LD_0LB0RB_0RB0RA".
Definition tm' := TM_from_str "1RB---_1RC1LD_1LD1RF_1RE0LD_0LB0LC_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4330.

Module TM4331.
Definition tm := TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_1RC1LE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_1RC0LF_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4331.

Module TM4332.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_1LE0LD_1RC0LF_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_1RC0LF_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4332.

Module TM4333.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_1LE0LD_1RC1LE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_1RC0LF_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4333.

Module TM4334.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0RC1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0RC1RB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4334.

Module TM4335.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1RB1RB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1RE1LB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4335.

Module TM4336.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1LB1RB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1RE1LB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4336.

Module TM4337.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1LB1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1RE1LB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4337.

Module TM4338.
Definition tm := TM_from_str "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RA---".
Definition tm' := TM_from_str "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4338.

Module TM4339.
Definition tm := TM_from_str "1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_1LA---".
Definition tm' := TM_from_str "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4339.

Module TM4340.
Definition tm := TM_from_str "1RB0RA_1RC0LF_1LD1RA_1LE0LD_1LB0RC_---1RC".
Definition tm' := TM_from_str "1RB0RA_1RC1LF_1LD1RA_1LE0LD_1LB0RC_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4340.

Module TM4341.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_1LE0LD_0LA0LF_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_0LA0LF_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4341.

Module TM4342.
Definition tm := TM_from_str "1RB---_1RC0LE_1LD1RF_0LE0LD_1RF1RC_0RB0RA".
Definition tm' := TM_from_str "1RB---_1RC1LD_1LD1RF_1RE0LD_0LB0LC_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4342.

Module TM4343.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LE0LD_1RE0RC_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LE0LD_1RE0RC_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4343.

Module TM4344.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_0LE0LD_1RE0RC_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC0LF_1LD1RF_0LE0LD_1RE0RC_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4344.

Module TM4345.
Definition tm := TM_from_str "1RB0RB_1RC0LF_1LD1RA_0LE0LD_1RE0RB_1RD---".
Definition tm' := TM_from_str "1RB0RF_1RC---_1LD1RA_0LE0LD_1RE0RF_1RC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4345.

Module TM4346.
Definition tm := TM_from_str "1RB0RB_1RC0LF_1LD1RA_0LE0LD_1RE0RB_0RB---".
Definition tm' := TM_from_str "1RB0RF_1RC---_1LD1RA_0LE0LD_1RE0RF_1RC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4346.

Module TM4347.
Definition tm := TM_from_str "1RB1LC_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---".
Definition tm' := TM_from_str "1RB1LC_1RC0LE_1LD1RE_1LB0LD_1RF0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4347.

Module TM4348.
Definition tm := TM_from_str "1RB0RC_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---".
Definition tm' := TM_from_str "1RB1LC_1RC0LE_1LD1RE_1LB0LD_1RF0RC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4348.

Module TM4349.
Definition tm := TM_from_str "1RB0RF_1RC1LB_1LD1RE_1LA0LD_1RA0RC_---1LA".
Definition tm' := TM_from_str "1RB1RF_1RC1LB_1LD1RE_1LA0LD_1RA0RC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4349.

Module TM4350.
Definition tm := TM_from_str "1RB1LF_1RC---_1LD1LC_1RE0RD_1LE1RA_0LC0LF".
Definition tm' := TM_from_str "1RB1LF_1RC---_1LD1LC_1RE0RD_1LF1RA_0LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4350.

Module TM4351.
Definition tm := TM_from_str "1RB1LC_1RC---_1LD0RC_1LE1LD_0LF1LA_1RB0LA".
Definition tm' := TM_from_str "1RB1LC_1RC---_1LD0RC_1LE0RA_0LF1LA_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4351.

Module TM4352.
Definition tm := TM_from_str "1RB0RE_1RC1LC_1LD0RA_0LE1LD_1LB0LF_0RB---".
Definition tm' := TM_from_str "1RB0RE_1RC1LC_1LD0RA_0LE0RB_1LB0LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4352.

Module TM4353.
Definition tm := TM_from_str "1RB1LE_1RC1LB_1LD0RD_1RE1RD_1LF0LB_---0LA".
Definition tm' := TM_from_str "1RB1LE_1RC1LB_1RD0RD_1RE1RD_1LF0LB_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4353.

Module TM4354.
Definition tm := TM_from_str "1RB1LF_1RC0RB_1LD---_1RE1RD_1LA1LB_1LE0LF".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_1RD---_1RE1RD_1LA1LB_1LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4354.

Module TM4355.
Definition tm := TM_from_str "1RB0RD_1RC0RF_1LD---_1LE1RD_0RA0LF_1LA0LE".
Definition tm' := TM_from_str "1RB0RD_1RC0RF_1RD---_1LE1RD_0RA0LF_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4355.

Module TM4356.
Definition tm := TM_from_str "1RB1LA_1RC0RD_1LD---_0RE1RD_1LF1RE_0LA0LF".
Definition tm' := TM_from_str "1RB1LA_1RC0RD_1RD---_0RE1RD_1LF1RE_0LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4356.

Module TM4357.
Definition tm := TM_from_str "1RB1RE_1RC---_1LD0RD_1LA1RD_1LF0RE_0LF0LA".
Definition tm' := TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RD_1LF0RE_0LF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4357.

Module TM4358.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD1RC_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_1RD1RC_1LA1RD_1LF0LA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4358.

Module TM4359.
Definition tm := TM_from_str "1RB1LE_1RC0RB_1LD0LF_1LA1RD_1LC0LA_---1RB".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_1LD1LF_1LA1RD_1LC0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4359.

Module TM4360.
Definition tm := TM_from_str "1RB0LC_1RC0RB_1LD1RC_---0LE_0LF1LF_0LA1RB".
Definition tm' := TM_from_str "1RB0LE_0LC1LC_0LA1RD_1RE0RD_1LF1RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4360.

Module TM4361.
Definition tm := TM_from_str "1RB1RC_1RC1LA_1LD0RF_---0LE_0LD0LF_1RA0LA".
Definition tm' := TM_from_str "1RB1RC_1RC0RF_1LD0RF_---0LE_0LD0LF_1RA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4361.

Module TM4362.
Definition tm := TM_from_str "1RB0RC_1RC1RF_1LD1RC_1LD0LE_1RA1LE_---1RA".
Definition tm' := TM_from_str "1RB0RC_1LC1RF_1LD1RC_1LD0LE_1RA1LE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4362.

Module TM4363.
Definition tm := TM_from_str "1RB0RC_1RC1RF_1LD1RC_0LC0LE_1RA1LE_---1RA".
Definition tm' := TM_from_str "1RB0RC_1LC1RF_1LD1RC_1LD0LE_1RA1LE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4363.

Module TM4364.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_1RD0LE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RD0LE_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4364.

Module TM4365.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LB0LE_1LC0LE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1LA1RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4365.

Module TM4366.
Definition tm := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_0RC0LE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RD0LE_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4366.

Module TM4367.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_0RC0LE_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RD0LE_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4367.

Module TM4368.
Definition tm := TM_from_str "1RB0RF_1RC1RF_1LD1RC_---0LE_1LA0LE_0RA0LC".
Definition tm' := TM_from_str "1RB0RF_1LC1RF_1LD1RC_---0LE_1LA0LE_0RA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4368.

Module TM4369.
Definition tm := TM_from_str "1RB1RD_1RC0RF_1LD0RA_1RA0LE_0RB1LD_1LC---".
Definition tm' := TM_from_str "1RB1RD_1RC1RF_1LD0RA_1RA0LE_0RB1LD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4369.

Module TM4370.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_1RF0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RF0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4370.

Module TM4371.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_0LC0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_0LC0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4371.

Module TM4372.
Definition tm := TM_from_str "1RB0LF_1RC1RB_1LD0RA_1LF0LE_---0LC_1LA1LF".
Definition tm' := TM_from_str "1RB0LF_1RC1RB_1LD0RA_1RF0LE_---0LC_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4372.

Module TM4373.
Definition tm := TM_from_str "1RB1LE_1RC0LA_1LD0RB_---0LE_1LF1LB_1RA0LC".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1LD0RB_---0LE_1LF1LB_1LB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4373.

Module TM4374.
Definition tm := TM_from_str "1RB0LF_1RC1RA_1LD0RB_---0LE_0LA1LA_1LD1RB".
Definition tm' := TM_from_str "1RB0LF_1RC1RA_1LD0RB_---0LE_0LA1LA_1LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4374.

Module TM4375.
Definition tm := TM_from_str "1RB0RF_1RC1RD_1LD0LA_0RA1LE_0LD0LE_1RD---".
Definition tm' := TM_from_str "1RB0RD_0RC1RE_1LD1RE_1LB---_0RA1LF_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4375.

Module TM4376.
Definition tm := TM_from_str "1RB0LA_1RC---_1LD0RF_0LA1LE_1LA1LC_0LE1RE".
Definition tm' := TM_from_str "1RB0LA_1RC---_1LD0RF_0LA1LE_1LA1LC_0LF1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4376.

Module TM4377.
Definition tm := TM_from_str "1RB0LA_1RC0LF_1LD0RC_0LA1LE_---1LB_0LC0RC".
Definition tm' := TM_from_str "1RB0LA_1RC0LF_1LD0RC_0LA1LE_---1LB_0LC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4377.

Module TM4378.
Definition tm := TM_from_str "1RB1LA_1RC0RC_1LD1RC_1RB1LE_1LF0LA_---1LD".
Definition tm' := TM_from_str "1RB1LD_1LC0RC_1LA1RC_1LF0LE_1RB1LE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4378.

Module TM4379.
Definition tm := TM_from_str "1RB1LA_1RC0RC_1LD1RC_0RA1LE_1LF0LA_---1LD".
Definition tm' := TM_from_str "1RB1LD_1LC0RC_1LA1RC_1LF0LE_1RB1LE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4379.

Module TM4380.
Definition tm := TM_from_str "1RB1RC_1RC1RB_1LD0RA_---1LE_1LF0LA_0LA0LC".
Definition tm' := TM_from_str "1RB1RC_1RC1RB_1LD0RA_---1LE_1LF0LA_1RD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4380.

Module TM4381.
Definition tm := TM_from_str "1RB0RA_1RC0RF_1LD---_1LE1RE_1RA1LF_1LC0LE".
Definition tm' := TM_from_str "1RB0RA_1RC0RF_1LD---_1LE0LE_1RA1LF_1LC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4381.

Module TM4382.
Definition tm := TM_from_str "1RB0LA_1RC1LB_0RD1RE_1LA---_1RA1RF_1LA0RC".
Definition tm' := TM_from_str "1RB0LA_1RC1LB_1RD1RE_1LB---_1RA1RF_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4382.

Module TM4383.
Definition tm := TM_from_str "1RB---_1RC0LF_0RD0RE_1LB0LA_1LA0RB_1LD0RF".
Definition tm' := TM_from_str "1RB---_1RC0LF_0RD0RE_1LB0LA_1LD0RB_1LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4383.

Module TM4384.
Definition tm := TM_from_str "1RB0RF_1RC0LB_0RD0LB_1LD1RE_0RA1LC_---1RB".
Definition tm' := TM_from_str "1RB0RF_1RC0LB_0RD0LB_1LD1RE_0RA1LC_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4384.

Module TM4385.
Definition tm := TM_from_str "1RB0RF_1RC0LB_0RD1LF_1LD1RE_0RA1LB_---1RB".
Definition tm' := TM_from_str "1RB0RF_1RC0LB_0RD0LB_1LD1RE_0RA1LC_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4385.

Module TM4386.
Definition tm := TM_from_str "1RB0LE_1RC0RC_0RD0LF_1LD1RA_1RC0LA_0LB---".
Definition tm' := TM_from_str "1RB0LE_1RC0RC_0RD0LF_1LD1RA_0RF0LA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4386.

Module TM4387.
Definition tm := TM_from_str "1RB0LE_1RC1RB_0RD0RA_0LE---_1LF1RF_0RE1LA".
Definition tm' := TM_from_str "1RB0LE_1RC1RB_1RD0RA_1LC---_1LF1RF_0RE1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4387.

Module TM4388.
Definition tm := TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1RC_1RF0LA_0LB1LF".
Definition tm' := TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4388.

Module TM4389.
Definition tm := TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1RC_1LF0LA_0LB1LF".
Definition tm' := TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4389.

Module TM4390.
Definition tm := TM_from_str "1RB0LE_1RC1LB_0RD0RB_1LE1RB_1LF0LA_---0LE".
Definition tm' := TM_from_str "1RB0LF_0LC---_1LF1RD_1RE1LD_0RC0RD_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4390.

Module TM4391.
Definition tm := TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1RC_1LF0LA_0LB0RB".
Definition tm' := TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4391.

Module TM4392.
Definition tm := TM_from_str "1RB0RA_1RC1LD_0RD0RA_1LE0LB_1LF---_1LB0LB".
Definition tm' := TM_from_str "1RB0RA_1RC1LD_0RD0RA_1LE0LB_1LF---_1LB1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4392.

Module TM4393.
Definition tm := TM_from_str "1RB0LA_1RC1RA_0RD0RC_1LE1RC_0LF---_---1LA".
Definition tm' := TM_from_str "1RB0LA_0LC1RA_0LF1RD_1LC1RE_0RD0RE_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4393.

Module TM4394.
Definition tm := TM_from_str "1RB0LE_1RC0LA_0RD---_1LE0RE_0LB1LF_0RB0LB".
Definition tm' := TM_from_str "1RB0RD_1RC0LF_0RD---_1LE0RE_0LB0LA_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4394.

Module TM4395.
Definition tm := TM_from_str "1RB1LF_1RC0LF_0RD0RE_1LE---_1RA0RD_0LB0LA".
Definition tm' := TM_from_str "1RB1LE_1RC0LE_1RD0RF_1LE---_0LB0LA_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4395.

Module TM4396.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0RD0RF_1LE---_1LA0LA_1LD0LA".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0RD0RF_1LE---_1LA1RA_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4396.

Module TM4397.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0RD1LE_1LE---_1LA1RE_1LD0LA".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0RD1RE_1LE---_1LA1RE_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4397.

Module TM4398.
Definition tm := TM_from_str "1RB0LE_1RC---_0RD0RF_1LE1RF_1LA0LA_1RC1LF".
Definition tm' := TM_from_str "1RB0LF_0LC---_1LF1RD_1RE1LD_0RC0RD_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4398.

Module TM4399.
Definition tm := TM_from_str "1RB0LA_1RC0LB_0RD0RF_1LE0RE_1LA1LC_---1RA".
Definition tm' := TM_from_str "1RB0LA_1RC0LB_0RD0RF_1LE0RE_1LA0RE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4399.

Module TM4400.
Definition tm := TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RC_1LE1RE".
Definition tm' := TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RC_1LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4400.

Module TM4401.
Definition tm := TM_from_str "1RB0LE_1RC1RE_0RD0LF_1LE0RF_0LA1LD_---1RB".
Definition tm' := TM_from_str "1RB0LE_1LC1RE_0RD1RC_1LE0RF_0LA1LD_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4401.

Module TM4402.
Definition tm := TM_from_str "1RB0LE_1RC1RE_0RD1RC_1LE0RF_0LA1LD_---1RB".
Definition tm' := TM_from_str "1RB0LE_1LC1RE_0RD1RC_1LE0RF_0LA1LD_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4402.

Module TM4403.
Definition tm := TM_from_str "1RB0LE_1RC---_0RD1RF_1LE1RB_0LA0RD_0RE0LD".
Definition tm' := TM_from_str "1RB0LF_1LC---_0RE1RD_0RF1RC_1LF1RB_0LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4403.

Module TM4404.
Definition tm := TM_from_str "1RB0LE_1RC---_0RD1RF_1LE1RB_0LA0RD_0RE1RC".
Definition tm' := TM_from_str "1RB0LF_1LC---_0RE1RD_0RF1RC_1LF1RB_0LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4404.

Module TM4405.
Definition tm := TM_from_str "1RB1LA_1RC0RF_0RD---_1LE1RE_0LA0LE_0RE1LC".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_0RD---_1LE1RE_0LA0LE_0RE1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4405.

Module TM4406.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1RF_1RE0LF_1RF0LF_1LA1RB".
Definition tm' := TM_from_str "1RB0LA_1RC---_0RD1RF_0RE0LF_1LB0LA_1LE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4406.

Module TM4407.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1RF_1RE0LF_1RF0LF_1LA1RB".
Definition tm' := TM_from_str "1RB0LA_1RC---_0RD1RF_0RE0LF_1LB0LA_1LA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4407.

Module TM4408.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1RF_1RE0LF_1RF1RC_1LA1RB".
Definition tm' := TM_from_str "1RB0LA_1RC---_0RD1RF_0RE0LF_1LB0LA_1LE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4408.

Module TM4409.
Definition tm := TM_from_str "1RB0LA_1RC---_0RD1RF_1RE0LF_1LE1RC_1LA1RB".
Definition tm' := TM_from_str "1RB0LA_1RC---_0RD1RF_0RE0LF_1LB0LA_1LE1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4409.

Module TM4410.
Definition tm := TM_from_str "1RB0RB_1RC1LC_0LD0RA_0LE1LB_1LB0LF_0LA---".
Definition tm' := TM_from_str "1RB0RB_1RC1LC_0LD0RA_0LE1LB_1RC0LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4410.

Module TM4411.
Definition tm := TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1RA---".
Definition tm' := TM_from_str "1RB1RD_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4411.

Module TM4412.
Definition tm := TM_from_str "1RB0RB_1RC1LC_0LD0RA_0LE0RD_1LB0LF_0LA---".
Definition tm' := TM_from_str "1RB0RB_1RC1LC_0LD0RA_0LE1LB_1RC0LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4412.

Module TM4413.
Definition tm := TM_from_str "1RB0LD_1RC1RE_0LD0RF_1LE1LD_1LA1LC_---1RB".
Definition tm' := TM_from_str "1RB0RE_1RC1RE_0LD0RF_1LE1LD_1LA1LC_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4413.

Module TM4414.
Definition tm := TM_from_str "1RB0RD_1RC1RF_0LD1LA_0RE1LD_---0LF_1RA1LE".
Definition tm' := TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_---0LF_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4414.

Module TM4415.
Definition tm := TM_from_str "1RB0RC_1RC0RE_0LD1RA_0LE1LD_1RF0LE_1RB---".
Definition tm' := TM_from_str "1RB0RC_1RC0RE_0LD1RA_0LE1LD_1RF0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4415.

Module TM4416.
Definition tm := TM_from_str "1RB---_1RC0RE_0LD1RF_0LE1LD_1RA0LE_1LB0RC".
Definition tm' := TM_from_str "1RB0RC_1RC0RE_0LD1RA_0LE1LD_1RF0LE_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4416.

Module TM4417.
Definition tm := TM_from_str "1RB0RC_1RC0RF_0LD0RE_1LB1LD_0LA1RA_---0LD".
Definition tm' := TM_from_str "1RB0RC_1RC1RF_0LD0RE_1LB1LD_0LA1RA_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4417.

Module TM4418.
Definition tm := TM_from_str "1RB0LE_1RC0RF_0LD0RE_0LA1LD_1RA1LB_---0LB".
Definition tm' := TM_from_str "1RB0LE_1RC1RF_0LD0RE_0LA1LD_1RA1LB_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4418.

Module TM4419.
Definition tm := TM_from_str "1RB1RC_1RC0RB_0LD0RA_1LE1RD_1LF0LC_1RA---".
Definition tm' := TM_from_str "1RB---_1RC0RB_0LD0RF_1LE1RD_0LA0LC_1RB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4419.

Module TM4420.
Definition tm := TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1RE0LA_---1RB".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD1RF_1RD0LA_1LD1RE_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4420.

Module TM4421.
Definition tm := TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_---0RA".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4421.

Module TM4422.
Definition tm := TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_---0RA".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4422.

Module TM4423.
Definition tm := TM_from_str "1RB0RD_1RC1RF_0LD0LE_1LC1RD_1RA1LE_---1RA".
Definition tm' := TM_from_str "1RB0RC_1LC1RF_1LD1RC_1LD0LE_1RA1LE_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4423.

Module TM4424.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0LD0LA_0LE0LE_0RA1LD_1LE---".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0LD0LA_1RE0LE_0RA1LD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4424.

Module TM4425.
Definition tm := TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0RE_1LF0RD_0LD---".
Definition tm' := TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0RE_1LF0RD_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4425.

Module TM4426.
Definition tm := TM_from_str "1RB0RD_1RC0RF_0LD1LB_0LF0RE_1LD---_1RA0LD".
Definition tm' := TM_from_str "1RB0RD_0RC0RE_1LD0LD_0LE0RF_1RA0LD_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4426.

Module TM4427.
Definition tm := TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LB1LE_0RE1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4427.

Module TM4428.
Definition tm := TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4428.

Module TM4429.
Definition tm := TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4429.

Module TM4430.
Definition tm := TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LB1LE_0LC0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4430.

Module TM4431.
Definition tm := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0RE1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4431.

Module TM4432.
Definition tm := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4432.

Module TM4433.
Definition tm := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0RE0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4433.

Module TM4434.
Definition tm := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LC0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4434.

Module TM4435.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_0RE1LF_1RA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4435.

Module TM4436.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0LA1LE_0RE1LF_1RA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0LA1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4436.

Module TM4437.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA1LF_1RA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4437.

Module TM4438.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0LA1LE_1RA1LF_1RA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0LA1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4438.

Module TM4439.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_0RE0LF_1LA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4439.

Module TM4440.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0LA1LE_0RE0LF_1LA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0LA1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4440.

Module TM4441.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA0LF_1LA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4441.

Module TM4442.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0LA1LE_1RA0LF_1LA---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0LA1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4442.

Module TM4443.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE1LE_1LA0LE_1LC---".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE0RC_1LA0LE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4443.

Module TM4444.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0LD0RA_1RC1LE_1LA0LE_1LC---".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LE0RC_1LA0LE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4444.

Module TM4445.
Definition tm := TM_from_str "1RB0RF_1RC0RA_1LC0LD_0LE1LD_1RE1RB_---1RB".
Definition tm' := TM_from_str "1RB1RF_1RC0RA_1LC0LD_0LE1LD_1RE1RB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4445.

Module TM4446.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1LC1LD_1LE1RD_0LB0LA_---0RE".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_1LC1LD_1LE1RD_1LE0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4446.

Module TM4447.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0LC1LD_0LF1LE_1RB1LA_0LA---".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0LC1LD_0LF1LE_0RE1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4447.

Module TM4448.
Definition tm := TM_from_str "1RB0LF_1RC0LB_0LC1RD_1RE---_1RF0RB_1LA0RE".
Definition tm' := TM_from_str "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4448.

Module TM4449.
Definition tm := TM_from_str "1RB1RB_1RC0LD_1LB0RF_0LE0LB_0RA1LE_0RE---".
Definition tm' := TM_from_str "1RB0LE_1RC0LD_1LB0RF_0LE0LB_0RA1LE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4449.

Module TM4450.
Definition tm := TM_from_str "1RB0LA_1RC1LD_1LB0RF_0RE0LB_---1LC_0RE0RA".
Definition tm' := TM_from_str "1RB0LA_1RC1LE_1LD0RF_---1LE_1LB0LB_0RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4450.

Module TM4451.
Definition tm := TM_from_str "1RB0LF_1RC1RD_1LB0RF_---0LE_0LA1LE_1RA1LB".
Definition tm' := TM_from_str "1RB0LE_1RC1RF_0LD0RE_0LA1LD_1RA1LB_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4451.

Module TM4452.
Definition tm := TM_from_str "1RB1LA_1RC0RD_1LA1RC_1LE1RD_0LF0LA_---1LE".
Definition tm' := TM_from_str "1RB1LA_1LC0RD_1LA1RC_1LE1RD_0LF0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4452.

Module TM4453.
Definition tm := TM_from_str "1RB1LA_1RC0RD_1LA1RC_1LE1RD_0LF0LA_---0LD".
Definition tm' := TM_from_str "1RB1LA_1LC0RD_1LA1RC_1LE1RD_0LF0LA_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4453.

Module TM4454.
Definition tm := TM_from_str "1RB0LC_1RC0RE_1LA1LD_0LC1RA_0RA1RF_0LD---".
Definition tm' := TM_from_str "1RB---_1RC0RF_1LD1LE_1RB0LC_0LC1RD_0RD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4454.

Module TM4455.
Definition tm := TM_from_str "1RB0LD_1RC1LB_1LA0RF_---1LE_1LA0LE_0LA0RF".
Definition tm' := TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4455.

Module TM4456.
Definition tm := TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1RD_---0LF_1RF0LB".
Definition tm' := TM_from_str "1LB0RC_0RC0LD_1RA1RC_1LE1RD_---0LF_1RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4456.

Module TM4457.
Definition tm := TM_from_str "1RB0RD_1RC1RF_1LA0LE_0RA1LB_1LA1LE_---1RD".
Definition tm' := TM_from_str "1RB0RF_1RC1RE_0LD0LD_1LA1LD_---1RF_0RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4457.

Module TM4458.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LC1LE_1LF0LA_0RE---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LC1LE_0LF0LA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4458.

Module TM4459.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LC1LE_1LF0LA_0RE---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LC1LE_0LF0LA_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4459.

Module TM4460.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC1LE_1RD0LA_---0RE".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC1LE_1RD0LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4460.

Module TM4461.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC1LE_1RD0LA_---0RE".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC1LE_0LA0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4461.

Module TM4462.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC1LE_1RD0LA_---0RE".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC1LE_0LA0RD_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4462.

Module TM4463.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC1LE_1RD0LA_---0RE".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC1LE_0LA0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4463.

Module TM4464.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC1LE_1RD0LA_---0RE".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC1LE_0LA0RD_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4464.

Module TM4465.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC1LE_1RD0LA_---0RE".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC1LE_0LA0LA_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4465.

Module TM4466.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LF1LE_1RD0LA_1LA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LF1LE_0LA0RD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4466.

Module TM4467.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LF1LE_1RD0LA_1LA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LF1LE_0LA0LA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4467.

Module TM4468.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LE_1LF1LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LE_1LF1LA_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4468.

Module TM4469.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LC0LE_1LF0RB_0RA---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LC0LE_1LF0RB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4469.

Module TM4470.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LE_0LF1LA_1RC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LE_1LF1LA_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4470.

Module TM4471.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC0LE_0RB1LA_---1RD".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC1LE_0RE1RC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4471.

Module TM4472.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC0LE_0RB1LA_---1LA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC1LE_0RE1RC_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4472.

Module TM4473.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LC0LE_0LB1LA_---1LA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LC0LE_0LB1LA_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4473.

Module TM4474.
Definition tm := TM_from_str "1RB1LD_1RC0LA_1LA0RB_0LE1LB_1RA0LF_---1RC".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1LD0RB_---1LE_0LF1LB_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4474.

Module TM4475.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_0LC0LB_1LF0RA_0RD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_0LC0LB_1LF0RA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4475.

Module TM4476.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_0LC0LB_0LF0RA_1RC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_0LC0LB_1LF0RA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4476.

Module TM4477.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LA0RD_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LA1RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4477.

Module TM4478.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0RF1RB_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LA1RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4478.

Module TM4479.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0RB1RB_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_0RE0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4479.

Module TM4480.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0LA1RB_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0LA0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4480.

Module TM4481.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LE0LA_1LF---_1LA1RF".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_0LD0RE_1LA1RD_1LF0LA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4481.

Module TM4482.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LE0LA_1LF---_1LA1RA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LA0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4482.

Module TM4483.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_0RF1LC".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LA1RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4483.

Module TM4484.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LA1LC".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LA1RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4484.

Module TM4485.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RA_0LE0LA_1LC0LF_---1RB".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1RA_0LE0LA_1LC1LF_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4485.

Module TM4486.
Definition tm := TM_from_str "1RB1LA_1RC0LD_0LA0RC_---1LE_1LF0LD_1LC0LD".
Definition tm' := TM_from_str "1RB1LA_1RC0LD_0LA0RC_---1LE_1LF0LD_1LC1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4486.

Module TM4487.
Definition tm := TM_from_str "1RB0LD_1RC0RA_0LA0RF_1LA1RE_1LE0LB_0RA---".
Definition tm' := TM_from_str "1RB0LD_1RC0RA_0LA0RE_1LA1RE_1LF---_0RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4487.

Module TM4488.
Definition tm := TM_from_str "1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD0RC_---1RA".
Definition tm' := TM_from_str "1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD0LF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4488.

Module TM4489.
Definition tm := TM_from_str "1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RB_---1RA".
Definition tm' := TM_from_str "1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD0LF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4489.

Module TM4490.
Definition tm := TM_from_str "1RB0LD_1RC0RA_0LA1RE_1LA0RE_1LF---_0LB0RB".
Definition tm' := TM_from_str "1RB0LD_1RC0RA_0LA0RE_1LA1RE_1LF---_0RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4490.

Module TM4491.
Definition tm := TM_from_str "1RB1LD_1RC0RB_0LA0RD_1LE0LA_1LF---_1LA0LA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_0LA0RD_1LE0LA_1LF---_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4491.

Module TM4492.
Definition tm := TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_---0LD".
Definition tm' := TM_from_str "1RB1RD_1LC0LF_0LA1RC_1RE1LD_1LB0RC_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4492.

Module TM4493.
Definition tm := TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LB0LF_---1LD".
Definition tm' := TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4493.

Module TM4494.
Definition tm := TM_from_str "1LB0LC_1RA0RD_1LF1LD_1RE1LA_0RC0RE_0RD---".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4494.

Module TM4495.
Definition tm := TM_from_str "1LB0LC_1RA1LB_1LF1LD_1RE1LA_0RC0RE_1LB---".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4495.

Module TM4496.
Definition tm := TM_from_str "1LB0LC_1RA1LB_1LF1LD_1RE1LA_0RC0RE_1RB---".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4496.

Module TM4497.
Definition tm := TM_from_str "1LB0LC_1RA0RD_0LF1LD_1RE1LA_0RC0RE_1RA---".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4497.

Module TM4498.
Definition tm := TM_from_str "1LB0LC_1RA1LB_0LF1LD_1RE1LA_0RC0RE_1RA---".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4498.

Module TM4499.
Definition tm := TM_from_str "1LB0LC_1RA0RF_0LB1LD_1RE1LA_0RC0RE_---1LA".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4499.

Module TM4500.
Definition tm := TM_from_str "1LB0RB_1RC1RD_1RE0LD_0LC1LC_1RA0RF_1RB---".
Definition tm' := TM_from_str "1LB0RE_1RC0LF_1RA0RD_1RE---_1RB1RF_0LB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4500.

Module TM4501.
Definition tm := TM_from_str "1LB---_1RC1LB_1RB0LD_1LA1LE_1RF1LC_0RD0RF".
Definition tm' := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4501.

Module TM4502.
Definition tm := TM_from_str "1RB1LA_1LB0RC_1LD1RC_0LF1LE_1LA0LA_---1LC".
Definition tm' := TM_from_str "1RB1LA_1LB0RC_1LD1RC_0LF1LE_1RA0LA_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4502.

Module TM4503.
Definition tm := TM_from_str "1RB1RE_0LC0RC_0RE0RD_1RE---_1LF0RA_0LA0LE".
Definition tm' := TM_from_str "1RB1RE_0LC0RC_0RE1RD_1LE---_1LF0RA_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4503.

Module TM4504.
Definition tm := TM_from_str "1RB1RC_1LC1RB_1LD0RA_1RA0LE_0LF---_0LB1LC".
Definition tm' := TM_from_str "1RB1RC_1LC1RB_1LD0RA_1RA0LE_0LF---_0LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4504.

Module TM4505.
Definition tm := TM_from_str "1RB1RC_1LC0RE_1LD0RA_0LA0LC_0RC1RF_1LC---".
Definition tm' := TM_from_str "1RB1RE_0LC0RC_0RE1RD_1LE---_1LF0RA_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4505.

Module TM4506.
Definition tm := TM_from_str "1RB1RC_1LC0RE_1LD0RA_0LA0LC_0RC0RF_0LA---".
Definition tm' := TM_from_str "1RB1RE_0LC0RC_0RE1RD_1LE---_1LF0RA_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4506.

Module TM4507.
Definition tm := TM_from_str "1LB0RE_1LC0LC_1RD0LF_---0RA_1LE0RF_1LB1LF".
Definition tm' := TM_from_str "1LB0LB_1RC0LF_---0RD_0RE0RE_1LE0RF_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4507.

Module TM4508.
Definition tm := TM_from_str "1LB1LA_1LC0LC_1RD0LA_---0RE_---0RF_1LF0RA".
Definition tm' := TM_from_str "1LB0LB_1RC0LF_---0RD_0RE0RE_1LE0RF_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4508.

Module TM4509.
Definition tm := TM_from_str "1LB0RF_1LC0RC_0RD0LD_1LE1RB_1RA0LB_1RD---".
Definition tm' := TM_from_str "1RB0LF_0RC0RE_0RD0LD_1LA1RF_1RD---_1LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4509.

Module TM4510.
Definition tm := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1LE---_1LF1LA_0RB1RF".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA1RD_0LB---_1LF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4510.

Module TM4511.
Definition tm := TM_from_str "1LB1LA_1LC0RD_0RB1LE_1RB1RD_---1LF_1LA0LF".
Definition tm' := TM_from_str "1LB0RE_1LC0RD_0RB1LE_1RB1RD_---1LF_1LA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 3 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4511.

Module TM4512.
Definition tm := TM_from_str "1RB0RC_1LA---_1RE1LD_0LC1LF_1RA0RE_1LC0LF".
Definition tm' := TM_from_str "1LB---_0LC1LF_1RD1LB_1RE0RD_0RA0RC_1LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4512.

Module TM4513.
Definition tm := TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE---_0LA0RF_0LC1LD".
Definition tm' := TM_from_str "1LB0RB_0LC1LF_1RD1LE_0RA0LB_0LD0RB_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4513.

Module TM4514.
Definition tm := TM_from_str "1RB0RE_0LC---_1RE1LD_1RA1LC_1RF0LC_0RD0RC".
Definition tm' := TM_from_str "1LB---_0RC0RD_1RF1LD_1RE1LC_1RB0LD_0RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4514.

Module TM4515.
Definition tm := TM_from_str "1RB1RE_1LC0RA_---1LD_1RB0LE_1LD1RF_1LC0RB".
Definition tm' := TM_from_str "1LB1LC_1LC1RF_1RD0LB_---0RE_0RA1RB_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4515.

Module TM4516.
Definition tm := TM_from_str "1RB1LC_1LC---_1RE1LD_0RE0LA_1RA1RF_1RD0RC".
Definition tm' := TM_from_str "1LB---_1RC1RF_0RA1LD_1RB1LE_0RB0LC_1RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4516.

Module TM4517.
Definition tm := TM_from_str "1RB---_1LC0LE_0LA1LD_1RE1LB_1RF0RE_1LB0LD".
Definition tm' := TM_from_str "1LB1LC_1LC---_1RD1LF_1RE0RD_1LF0LC_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4517.

Module TM4518.
Definition tm := TM_from_str "1RB---_1LC1RB_1LF0LD_1RD1RE_0LE0RB_0LA0LC".
Definition tm' := TM_from_str "1LB0LF_0LC---_1RC1RD_0LD0RE_1LF1RE_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4518.

Module TM4519.
Definition tm := TM_from_str "1RB0RC_1LC1RD_1RA0LD_0RE1RF_1LC0LE_0LE---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_1RD0LE_1RA0RC_0RB1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4519.

Module TM4520.
Definition tm := TM_from_str "1RB0RC_1LC1RD_1RA0LD_0RE0LE_1LC0RF_0LC---".
Definition tm' := TM_from_str "1LB0RC_1LC1RD_1RA0LD_0RE0LE_1LC1RF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4520.

Module TM4521.
Definition tm := TM_from_str "1RB0RF_1LC---_0LE0LD_1RE1LC_1RA0LC_1RD1RB".
Definition tm' := TM_from_str "1LB---_1RC0RA_1RE1LD_0LE0LC_1RF0LD_0RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4521.

Module TM4522.
Definition tm := TM_from_str "1RB0LA_1LC---_1RD1LC_1LA1RE_1RC1RF_1RB0RD".
Definition tm' := TM_from_str "1LB---_1RC1RE_1RD1LC_1LF1RB_0RA0RD_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4522.

Module TM4523.
Definition tm := TM_from_str "1RB0RD_1LC---_1RD1LC_1LF1RE_1RC1RA_0LE0LF".
Definition tm' := TM_from_str "1LB---_1RC1RE_1RD1LC_1LF1RB_0RA0RD_0LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4523.

Module TM4524.
Definition tm := TM_from_str "1RB0RD_1LC---_1RD1LC_1LF1RE_1RC1RA_0LA0LF".
Definition tm' := TM_from_str "1LB---_1RC1RE_1RD1LC_1LF1RB_0RA0RD_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4524.

Module TM4525.
Definition tm := TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF0RF_1RD1RE".
Definition tm' := TM_from_str "1LB1LF_1RC1RF_1RE0LD_---1LC_0RA1LE_1RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 5 4 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4525.

Module TM4526.
Definition tm := TM_from_str "1RB0LC_0LC0RD_1LA1LC_1RE1LD_---0RF_1LF0RC".
Definition tm' := TM_from_str "1RB0LD_1LC0RE_1LB0RD_1LA1LD_1RF1LE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 5 4 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4526.

Module TM4527.
Definition tm := TM_from_str "1RB1LC_1LA0RE_0LD1RB_1RA0LE_1LD1RF_0RA---".
Definition tm' := TM_from_str "1LB0RC_0LC0LD_1LD1RE_1RA0LC_0RF---_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 7 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4527.

Module TM4528.
Definition tm := TM_from_str "1RB0RD_1LC---_1RE1LD_1LC0LF_1RA0RE_1LD0LE".
Definition tm' := TM_from_str "1LB---_1LC0LE_1LD0LB_1RE1LC_1RF0RE_0RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 7 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4528.

Module TM4529.
Definition tm := TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF1LA_0RB0LC".
Definition tm' := TM_from_str "1LB---_0LC1LA_0RD0LE_1LE1LF_0LF0RF_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 7 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4529.

Module TM4530.
Definition tm := TM_from_str "1RB0RA_1LC0LC_0LD0RD_1RA1LE_1LC1LF_0LE---".
Definition tm' := TM_from_str "1LB1RE_1LC1LF_0LD0RD_1RE1LB_0RA0RE_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 7 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4530.

Module TM4531.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_0LD0LF_1LD---".
Definition tm' := TM_from_str "1LB1LD_0LC0LF_1LD0RA_1RE1LB_0RA0RE_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 7 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4531.

Module TM4532.
Definition tm := TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LA1LE_1LA0RF_---0RA".
Definition tm' := TM_from_str "1LB1LE_0LC1LC_1LD0RF_0RA1RE_1RF0LB_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 7 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4532.

Module TM4533.
Definition tm := TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF1RF_0RD0RF".
Definition tm' := TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1RF_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 7 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4533.

Module TM4534.
Definition tm := TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF0LD_0RD0RF".
Definition tm' := TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF0LA_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 7 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4534.

Module TM4535.
Definition tm := TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA0RF_1RB0RE_1LC---".
Definition tm' := TM_from_str "1LB1LE_1LC---_0LD0LB_1LE0RB_1RF1LC_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 8 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4535.

Module TM4536.
Definition tm := TM_from_str "1RB---_1LC0RC_1RE0LD_1LB0LA_0RF0RE_0LA0RD".
Definition tm' := TM_from_str "1LB0RC_0LC---_1LD1LB_1LE0RE_1RF0LC_0RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 8 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4536.

Module TM4537.
Definition tm := TM_from_str "1RB1LC_1LA0RF_1LD0LF_1RE---_1LF0RE_0LD1LA".
Definition tm' := TM_from_str "1LB0RC_1LC0RB_0LD1LE_1RB---_1RA1LF_1LD0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 11 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4537.

Module TM4538.
Definition tm := TM_from_str "1RB---_0RC1LD_1RD1RF_0LE0RC_1RA1LF_1RE0LF".
Definition tm' := TM_from_str "1LB1RE_1RC1LF_0LD0RB_1RF1LE_1RD0LE_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 9 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4538.

Module TM4539.
Definition tm := TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LE_0RB0RF_0LB---".
Definition tm' := TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF0LF_0RC0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 12 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4539.

Module TM4540.
Definition tm := TM_from_str "1LB0LA_1RB1LC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1LB0LA_1LC1RC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 10 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4540.

Module TM4541.
Definition tm := TM_from_str "1LB0LA_1RC1RC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1LB0LA_1LC1RC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 10 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4541.

Module TM4542.
Definition tm := TM_from_str "1LB0LA_1LC1LC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1LB0LA_1LC1RC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 10 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4542.

Module TM4543.
Definition tm := TM_from_str "1RB0LA_1RC1RD_1LB1RA_---0RE_1LF0RC_1LF0LA".
Definition tm' := TM_from_str "1LB0RE_1LC---_1RD0LC_1RF1RA_1LB0RF_1LD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 10 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4543.

Module TM4544.
Definition tm := TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0RB---".
Definition tm' := TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 12 9 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4544.

Module TM4545.
Definition tm := TM_from_str "1LB0RB_1RC1RF_---0LD_1RE1LD_0RE1RA_1LC1RF".
Definition tm' := TM_from_str "1RB0RF_1LC0LE_---0LD_1RE1LD_0RE1RA_1RC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 12 10 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4545.

Module TM4546.
Definition tm := TM_from_str "1LB0RE_1LC1RD_1RB0LE_0RA1LC_1RA1LF_0LB---".
Definition tm' := TM_from_str "1RB---_1RC1LE_1LD0RB_1RF0LB_0LF---_1LD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 12 12 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4546.

Module TM4547.
Definition tm := TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA---_1RC0RF_1LA0RC".
Definition tm' := TM_from_str "1RB1LA_1RC1RD_1LA1RE_1RF0RC_1LF1RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 15 10 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4547.

Module TM4548.
Definition tm := TM_from_str "1LB1RA_1RC0LE_0RD1RC_0LA0RE_1RD1LF_0LC---".
Definition tm' := TM_from_str "1RB---_1RC1LE_1LD0RB_1RF0LB_0LF---_1LD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 13 12 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4548.

Module TM4549.
Definition tm := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1RC---_1RF1LA_0RB1RF".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1RB---_1RF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 15 12 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4549.

Module TM4550.
Definition tm := TM_from_str "1RB0RE_1LC1LE_1LA1LD_0RE---_1RF1RA_0LB1LF".
Definition tm' := TM_from_str "1RB0RE_1LC1LE_1LA1LD_0RB---_1RF1RA_0LB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 17 12 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4550.

Module TM4551.
Definition tm := TM_from_str "1LB1RA_0RC0LB_1LA1RD_1RB0RE_1LA0RF_---1RE".
Definition tm' := TM_from_str "1LB1RA_0RC0LB_1LA1RD_0RB0RE_1LA0RF_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 18 17 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4551.

Module TM4552.
Definition tm := TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RF0RE_---0RD_0LC1RB".
Definition tm' := TM_from_str "1RB1LB_1RC0LD_1RD0RF_0LB1RE_1LA0RB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 21 16 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4552.

Module TM4553.
Definition tm := TM_from_str "1LB1RD_1RC0LB_0LD0RD_1RE0RF_1RA---_1LC1RA".
Definition tm' := TM_from_str "1LB1RE_1RC0LB_0LE0RD_1RA---_1RD0RF_1LC1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 20 20 6 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4553.

Module TM4554.
Definition tm := TM_from_str "1LB0LE_1RC1RE_1RA0RD_0RC---_1RF1LA_0RB1RF".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1RB---_1RF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 27 27 9 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4554.

Module TM4555.
Definition tm := TM_from_str "1LB1RC_1LC0LC_1LD1RE_1RA0RF_1RC0RD_---0LB".
Definition tm' := TM_from_str "1LB1LC_1RC0RD_1LD1RB_1RF1RE_---0LA_1LF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 30 26 8 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4555.

Module TM4556.
Definition tm := TM_from_str "1LB1RE_1LC---_1LD0RF_0RA0LB_0RB1RF_0RC0LC".
Definition tm' := TM_from_str "1LB---_1LC0RF_0RD0LA_1RE0LC_0RA1RF_0RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 39 22 9 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4556.

Module TM4557.
Definition tm := TM_from_str "1LB0RB_1RC1RB_1LD1RA_---0LE_1LD0LF_1RA1LF".
Definition tm' := TM_from_str "1RB0RB_1RC1RB_1LD1RA_---0LE_1LD0LF_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 46 40 9 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4557.

Module TM4558.
Definition tm := TM_from_str "1LB---_1LC0RF_0RD0LA_1RE0LC_0RA1RF_0RB0LB".
Definition tm' := TM_from_str "1RB1RE_1LC0RF_0RA0LD_1LB---_0RD1RF_0RB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 61 44 12 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4558.

Module TM4559.
Definition tm := TM_from_str "1LB0RC_1RA0LD_1RA0RB_1LE0RC_1LB0LF_0LB---".
Definition tm' := TM_from_str "1LB0RC_1RA0LD_1RA0RC_1LE0RC_1LB0LF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4559.

Module TM4560.
Definition tm := TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RA_1RB0RF_0RB---".
Definition tm' := TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RA_1RB0RF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4560.

Module TM4561.
Definition tm := TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_1RB0RA".
Definition tm' := TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4561.

Module TM4562.
Definition tm := TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA0LF_1RB0RA_0LA---".
Definition tm' := TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA0LF_1RB0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4562.

Module TM4563.
Definition tm := TM_from_str "1RB---_1LB0RC_0RD1RD_1LE1RF_1LD0LF_1RA0LF".
Definition tm' := TM_from_str "1RB---_1LB0RC_0RD1RD_1LE1RF_1LE0LF_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4563.

Module TM4564.
Definition tm := TM_from_str "1LB0RC_1RB1RA_0RD0RA_1LE---_1LD0LF_0LB0LF".
Definition tm' := TM_from_str "1LB0RC_1RB1RA_0RD0RA_1LE---_1LE0LF_0LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4564.

Module TM4565.
Definition tm := TM_from_str "1RB0LF_0LC0RC_1RA1LD_0LE1LF_1RA---_0LA0RA".
Definition tm' := TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE---_1RB0LF_0LE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4565.

Module TM4566.
Definition tm := TM_from_str "1LB0LE_0RC1RE_0LA1RD_1LE0RF_1LA0RB_1LA---".
Definition tm' := TM_from_str "1LB0LF_0RC1RE_0LA1RD_1LE0RF_1LA0RB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4566.

Module TM4567.
Definition tm := TM_from_str "1LB1LC_0RC0LF_1RD0RC_1LE0RB_1LB0LD_0LA---".
Definition tm' := TM_from_str "1LB1LC_0RC0LF_1RD0RC_1LE0RB_1LA0LE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4567.

Module TM4568.
Definition tm := TM_from_str "1RB---_0RC1LB_1RD1RF_1LE1LD_0RA0LE_1RC0LB".
Definition tm' := TM_from_str "1RB---_0RC1LD_1RD1RF_1LE1LB_0RA0LE_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4568.

Module TM4569.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF1RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF1RB_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4569.

Module TM4570.
Definition tm := TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0LA0RD".
Definition tm' := TM_from_str "1RB1LE_0RC0LF_1LD0RF_0LA---_0LB1LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4570.

Module TM4571.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RD".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0RF_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4571.

Module TM4572.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LD_0LA0RD".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB1LD_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4572.

Module TM4573.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LA_0RB1RF_0LC---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4573.

Module TM4574.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LA_0RB0RF_0LC---".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0RB_0LC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4574.

Module TM4575.
Definition tm := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RB_0LD0RE".
Definition tm' := TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LB_0LC0RE_0LD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4575.

Module TM4576.
Definition tm := TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA0RB_0RC0LB_---0RD".
Definition tm' := TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA0RB_0RC0LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4576.

Module TM4577.
Definition tm := TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4577.

Module TM4578.
Definition tm := TM_from_str "1RB1LB_0RC0RF_1LD1RE_0LA1LD_1RC1RB_---1LD".
Definition tm' := TM_from_str "1RB1LB_0RC0RF_1LD1RE_0LA1LF_1RC1RB_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4578.

Module TM4579.
Definition tm := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RD_0LA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4579.

Module TM4580.
Definition tm := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA---_0LF0LD_0RA0LB".
Definition tm' := TM_from_str "1LB0RB_0LC1RF_1RD1LE_0RA---_0LF0LD_0RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4580.

Module TM4581.
Definition tm := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LA_1RA1RF_0RD1RB".
Definition tm' := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LD_1RA1RF_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4581.

Module TM4582.
Definition tm := TM_from_str "1RB0RA_0RC0RD_1LD0RA_0LE---_1RA0LF_0LD1LA".
Definition tm' := TM_from_str "1RB0RC_0RC0RD_1LD0RA_0LE---_1RA0LF_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4582.

Module TM4583.
Definition tm := TM_from_str "1RB0RA_0RC1RA_1LD0RA_0LE---_1RA0LF_0LD1LA".
Definition tm' := TM_from_str "1RB0RC_0RC1RA_1LD0RA_0LE---_1RA0LF_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4583.

Module TM4584.
Definition tm := TM_from_str "1RB0LD_0RC---_1LD0RF_1LE0LA_0LA1LD_0RB1RD".
Definition tm' := TM_from_str "1RB0LD_0RC---_1LD0RF_1LE0LD_0LA1LD_0RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4584.

Module TM4585.
Definition tm := TM_from_str "1RB0LD_0RC---_1LD0RF_1LE0LA_0LA0LB_0RB1RD".
Definition tm' := TM_from_str "1RB0LD_0RC---_1LD0RF_1LE0LD_0LA0LB_0RB1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4585.

Module TM4586.
Definition tm := TM_from_str "1LB1LA_0LC1LC_1RD0LF_1LE1RE_1LA0RD_---1LA".
Definition tm' := TM_from_str "1LB1LA_0LC1LC_1RD0LF_1LE1RE_1LF0RD_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4586.

Module TM4587.
Definition tm := TM_from_str "1LB0RF_0LC1LA_0LD---_1RE0LA_1RD1RF_1LA0RA".
Definition tm' := TM_from_str "1LB0RF_0LC1LA_0LD---_1RE0LA_1RE1RF_1LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4587.

Module TM4588.
Definition tm := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA0LA".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA0LA_0RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4588.

Module TM4589.
Definition tm := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LC_0RC0RF_---0LD".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LC_0RB0RF_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4589.

Module TM4590.
Definition tm := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LC_---0RF_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LE_1LC0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4590.

Module TM4591.
Definition tm := TM_from_str "1RB0RF_0RC0RE_1LC0LD_1RB1LD_0RA0LC_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LE_1LC0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4591.

Module TM4592.
Definition tm := TM_from_str "1LB1LD_1RC0LF_1LA1RD_0LE0RB_---1LC_1LA1LC".
Definition tm' := TM_from_str "1LB1LD_1RC0LF_1LA1RD_0LE0RB_---1LC_1LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4592.

Module TM4593.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_1RA0RA".
Definition tm' := TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LE0LC_1LB---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4593.

Module TM4594.
Definition tm := TM_from_str "1LB0RB_1RC0LA_1LF0LD_---1RE_0RB1RD_1RD1LC".
Definition tm' := TM_from_str "1LB0RB_1RC0LA_1LF0LD_---1RE_0RB1RE_1RE1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4594.

Module TM4595.
Definition tm := TM_from_str "1LB0RF_1RC---_0RA0LD_1LB1LE_0LF1LC_1RC1RB".
Definition tm' := TM_from_str "1LB0RF_1RC---_0RA0LD_1LB1LE_0LF1LC_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4595.

Module TM4596.
Definition tm := TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA1RF_0LC---".
Definition tm' := TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LF_1RA1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4596.

Module TM4597.
Definition tm := TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_0RE---".
Definition tm' := TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1LF_0RE0RA_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4597.

Module TM4598.
Definition tm := TM_from_str "1LB0LA_1RC0LF_0LE0RD_1RC0RB_1RF1LC_1LA---".
Definition tm' := TM_from_str "1LB0LA_1RC0LF_0LE0RD_1RC0RD_1RF1LC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4598.

Module TM4599.
Definition tm := TM_from_str "1LB0LF_1RC---_1RD1LC_1LF1RE_1RB0RD_1LC0LA".
Definition tm' := TM_from_str "1LB0LA_1RB1LC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4599.

Module TM4600.
Definition tm := TM_from_str "1LB0RD_1RC1LF_1RD1RC_0RE0RA_1RA---_0LF1LB".
Definition tm' := TM_from_str "1LB0RA_1RC1LF_1RD1RC_0RE0RD_1RA---_0LF1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4600.

Module TM4601.
Definition tm := TM_from_str "1LB1LF_1RC1RE_0LD0RC_1LE---_0LA1RB_1LA0RB".
Definition tm' := TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LE---_0LA1RE_1LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4601.

Module TM4602.
Definition tm := TM_from_str "1LB1LF_1RC1LD_1RD0RC_1LE0RB_---1LF_0LA0RC".
Definition tm' := TM_from_str "1LB1LC_1RC1LE_0LA0RD_1RE0RD_1LF0RB_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4602.

Module TM4603.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RD1LA_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_1LA0LD_1LE0LC_1RA---_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4603.

Module TM4604.
Definition tm := TM_from_str "1LB1LE_1RC1LF_1RD0RC_1LA0RB_0LA0RC_1LA---".
Definition tm' := TM_from_str "1LB1LC_1RC1LF_0LA0RD_1RE0RD_1LA0RB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4604.

Module TM4605.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1RD0RC_1RA1RA_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4605.

Module TM4606.
Definition tm := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA0LA_---0LF_1LB1RA".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA0LA_---0LF_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4606.

Module TM4607.
Definition tm := TM_from_str "1RB1RC_1RC0LE_1RD0RA_0LB1LF_---1LD_0LD0RC".
Definition tm' := TM_from_str "1RB0RD_1RC0LE_1RD0RA_0LB1LF_---1LD_0LD0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4607.

Module TM4608.
Definition tm := TM_from_str "1LB1RE_1LC0LF_1RD1LB_1RC0RA_0RA0LD_---0LE".
Definition tm' := TM_from_str "1LB1RE_1LC0LF_1RD1LB_1RD0RA_0RA0LD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4608.

Module TM4609.
Definition tm := TM_from_str "1LB0LA_1LC1LC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1LB0LB_1LC0LA_1RD1LC_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4609.

Module TM4610.
Definition tm := TM_from_str "1RB0LA_1RC0LF_0RD0RC_1LE0LA_1LD0LB_---0LA".
Definition tm' := TM_from_str "1RB0LA_1RC0LF_0RD0RC_1LE0LA_1LD0LB_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4610.

Module TM4611.
Definition tm := TM_from_str "1LB---_1LC0LA_0RD1RF_1LE1RD_1LD0RC_1LB0RC".
Definition tm' := TM_from_str "1LB---_1LC0LA_0RD1RF_1LE1RD_1LE0RC_1LB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4611.

Module TM4612.
Definition tm := TM_from_str "1LB---_1LC0LA_0RD1RE_1LE1RD_1LF0RC_1LE0LA".
Definition tm' := TM_from_str "1LB---_1LC0LA_0RD1RF_1LE1RD_1LE0RC_1LB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4612.

Module TM4613.
Definition tm := TM_from_str "1RB1RF_1RC0RA_0LD1LA_1RE1LD_1RD0LC_---1LE".
Definition tm' := TM_from_str "1RB1RF_1RC0RA_0LD1LA_1RE1LD_1RE0LC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4613.

Module TM4614.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD0LC_1RA1RE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_0RD0LC_1RA1RE_1LA0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4614.

Module TM4615.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_1RF1RE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_0RD1RA_1RF1RE_1LA0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4615.

Module TM4616.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_0RF1RE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_0RD1RA_0RF1RE_1LA0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4616.

Module TM4617.
Definition tm := TM_from_str "1LB0RC_1LC0LA_0RD1RA_0LB1RE_1LA0RF_1LB---".
Definition tm' := TM_from_str "1LB0RC_1LC0LF_0RD1RA_0LB1RE_1LA0RF_1LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4617.

Module TM4618.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RC1RD_0RF1LE_1LB1RE_0RA---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_0RD1RE_0RA1RC_1LB1LD_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4618.

Module TM4619.
Definition tm := TM_from_str "1LB1LE_1LC0LD_1RB0LA_0LC1RE_0RF---_1RB0RC".
Definition tm' := TM_from_str "1LB1LE_1LC0LD_1RB0LA_0LC1RE_0RF---_1RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4619.

Module TM4620.
Definition tm := TM_from_str "1LB1LD_1LC---_0RA0LC_1RE0RE_0RF1RD_1RB0RA".
Definition tm' := TM_from_str "1LB1LD_1LC---_0RA0LC_1RE0RE_0RF1RD_1RB1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4620.

Module TM4621.
Definition tm := TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB---_1LA1RF_1RC---".
Definition tm' := TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB1RC_1LA1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4621.

Module TM4622.
Definition tm := TM_from_str "1LB0LA_0RC0RE_0LE1RD_1LC1RB_1LA1RF_1RC---".
Definition tm' := TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB1RC_1LA1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4622.

Module TM4623.
Definition tm := TM_from_str "1RB1LA_0RC1RE_1LD0LA_1LC---_0RA0RF_0RB0LF".
Definition tm' := TM_from_str "1RB0RF_0RC1RA_1LD0LE_1LC---_1RB1LE_0RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4623.

Module TM4624.
Definition tm := TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RA0RE_0RB1RF_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB0RE_0RB0RF_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4624.

Module TM4625.
Definition tm := TM_from_str "1RB1LF_1RC1LD_1RD0RA_0LB1RE_---0LF_1LB1LB".
Definition tm' := TM_from_str "1RB1LF_1RC1LD_1RD0RA_0LB1RE_---0LF_1LE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4625.

Module TM4626.
Definition tm := TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Definition tm' := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LC1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4626.

Module TM4627.
Definition tm := TM_from_str "1RB0RA_1RC0LC_0LD0RA_1LB1LE_0LA0LF_1RD---".
Definition tm' := TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LB1LE_0LA1LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4627.

Module TM4628.
Definition tm := TM_from_str "1LB0RF_0RC0RE_1LC0LD_1RB1LD_0RA0LC_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LE_1LC0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 4 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4628.

Module TM4629.
Definition tm := TM_from_str "1LB---_1LC0LA_0RD0RF_0RF0RE_1RF1RD_1LA1RC".
Definition tm' := TM_from_str "1LB---_1LC0LA_0RD0RF_1LF0RE_1RF1RD_1LA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 3 3 2 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4629.

Module TM4630.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RD0RA_0LA1RE_1RC0LB_1RD---".
Definition tm' := TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB1RC_1LA1RF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 6 2 2 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4630.

Module TM4631.
Definition tm := TM_from_str "1RB0RF_1LB0LC_1RD1LC_0RB0RE_0RA0LB_---0RB".
Definition tm' := TM_from_str "1RB0RF_1RC1LB_0RD0RE_1LD0LB_0RA0LD_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 0 7 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4631.

Module TM4632.
Definition tm := TM_from_str "1LB1RF_1LC0LB_0RD0RA_0LA1RE_1RC1RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_0LC1RA_1LD1RF_1LE0LD_0RB0RC_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 7 4 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM4632.

Module TM4633.
Definition tm := TM_from_str "1RB0LD_1RC1RF_1RD0RA_1LA0LE_1RD0LC_1RB---".
Definition tm' := TM_from_str "1RB0LF_1LC0LA_1RD0LB_1RF1RE_1RD---_1RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDFBAE") 2348%N 2159%N. Qed.
End TM4633.

Module TM4634.
Definition tm := TM_from_str "1LB1LC_0RA0LC_0LD1LE_1RE1LF_0RF---_0LB0RC".
Definition tm' := TM_from_str "1LB0RB_0LC0LF_1RD1LE_0RA0LB_0LD0RB_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4634.

Module TM4635.
Definition tm := TM_from_str "1RB1RC_0LA0RD_1LD0RF_---1LE_1RF0LC_0LA1RA".
Definition tm' := TM_from_str "1RB1RC_0LA1RF_1LD0RF_---1LE_1RF0LC_0LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4635.

Module TM4636.
Definition tm := TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1RD_1RB1LF_1LC0LE".
Definition tm' := TM_from_str "1RB0RF_1LC---_1LD1RC_1RF1LE_1LB0LD_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4636.

Module TM4637.
Definition tm := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---1LC".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RF1RB_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4637.

Module TM4638.
Definition tm := TM_from_str "1RB1LC_1LA0RD_1LA0LA_1RB1LE_1RF0LB_---1RE".
Definition tm' := TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RF1RB_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4638.

Module TM4639.
Definition tm := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Definition tm' := TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC---_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4639.

Module TM4640.
Definition tm := TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_0LD---".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_0RB1RD_1LE1RA_---0LF_0LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4640.

Module TM4641.
Definition tm := TM_from_str "1LB0LA_1RB1LC_1RD1LC_1LA1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4641.

Module TM4642.
Definition tm := TM_from_str "1RB0RA_1LB1RC_1LD1RC_1RA1LE_1LF0LD_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LC---_0RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4642.

Module TM4643.
Definition tm := TM_from_str "1RB0RA_1LB1RC_1LD1RC_1RA1LE_1LF0LD_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LC---_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4643.

Module TM4644.
Definition tm := TM_from_str "1LB1RA_1RB0LC_1RD1LC_1RE0RA_---0RF_0RA1RC".
Definition tm' := TM_from_str "1LB1RA_1RB0LC_1RD1LC_1RE0RA_---0RF_1LC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4644.

Module TM4645.
Definition tm := TM_from_str "1LB0LE_1RB0LC_1LA0RD_1RE0LF_1LC0RF_1RA---".
Definition tm' := TM_from_str "1RB---_1LC0LF_1RD0LD_1LB0RE_1RF0LA_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4645.

Module TM4646.
Definition tm := TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LC---".
Definition tm' := TM_from_str "1RB0RC_1LA0LD_---1LB_0LA1LE_1RF1LB_0RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4646.

Module TM4647.
Definition tm := TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RA---".
Definition tm' := TM_from_str "1LB0RD_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4647.

Module TM4648.
Definition tm := TM_from_str "1LB0LF_0RC1LE_0LE1RD_1RA0RC_1RD1LA_0LE---".
Definition tm' := TM_from_str "1LB---_0RC1LE_0LE1RD_1RA0RC_1RD1LF_1LB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4648.

Module TM4649.
Definition tm := TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0RC---".
Definition tm' := TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC0RB_0LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4649.

Module TM4650.
Definition tm := TM_from_str "1RB0RA_0LC1RF_0LE1LD_1LC0LC_1RA0LA_---0RA".
Definition tm' := TM_from_str "1RB0RA_0LC1RF_0LE1LD_1LC0LC_1RA0LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4650.

Module TM4651.
Definition tm := TM_from_str "1RB0RF_0LC1LF_1LF1LD_0RD1LE_1RF---_1RA0LB".
Definition tm' := TM_from_str "1RB0RF_0LC1LF_0RA1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4651.

Module TM4652.
Definition tm := TM_from_str "1RB0RF_0LC1LF_1LF1LD_0RD1LE_1RF---_1RA0LB".
Definition tm' := TM_from_str "1RB0RF_0LC1LE_1LF1LD_1RE0LF_1RA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4652.

Module TM4653.
Definition tm := TM_from_str "1RB0RF_0LC1LF_1LF1LD_0RD1LE_1RF---_1RA0LB".
Definition tm' := TM_from_str "1RB0RF_0LC1LE_0RA1LD_1RE0LF_1RA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4653.

Module TM4654.
Definition tm := TM_from_str "1LB0RF_0RC0LB_0LE1RD_0RE1RF_1LA---_0RA0LA".
Definition tm' := TM_from_str "1LB1RC_0RA0LD_0RD1RF_1LE---_1LB0RF_0RE0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4654.

Module TM4655.
Definition tm := TM_from_str "1LB1RA_0RC1LD_---1RD_1RE1RF_1LA0RC_0RE0LF".
Definition tm' := TM_from_str "1LB1RA_0RC0LF_---1RD_1RE1RF_1LA0RC_0RE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4655.

Module TM4656.
Definition tm := TM_from_str "1RB0RF_0LC1LE_0LF1LD_1RE0LF_1RA0LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC1LF_0LF1LD_0RD1LE_1RF---_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4656.

Module TM4657.
Definition tm := TM_from_str "1RB0RF_0LC1LE_1LF1LD_1RE1LD_1RA0LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC1LE_0RA1LD_1RE1LD_1RA0LB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4657.

Module TM4658.
Definition tm := TM_from_str "1RB0RF_0LC1LE_1LF1LD_1RE1LD_1RA0LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC1LD_1RD1LC_1RE0LB_0LD0RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4658.

Module TM4659.
Definition tm := TM_from_str "1RB0RF_0LC1LE_1LF1LD_1RE1LD_1RA0LB_1RA---".
Definition tm' := TM_from_str "1RB0RF_0LC1LD_1RD1LC_0RE0LB_0LE1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4659.

Module TM4660.
Definition tm := TM_from_str "1LB0RE_0RC0LA_1RE0LD_0LB---_0RF1RD_1RA1LC".
Definition tm' := TM_from_str "1LB0RE_0RC0LA_1RE0LD_0LB---_0RF1RD_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4660.

Module TM4661.
Definition tm := TM_from_str "1RB0LB_0LC0LA_1RE0RD_1LB1RC_1RF---_1RD1LF".
Definition tm' := TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RC_1RF---_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4661.

Module TM4662.
Definition tm := TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LC_1LF---_1LD1RD".
Definition tm' := TM_from_str "1LB0RB_0RC0RA_1LE0LD_1RB1LC_1LF---_1LD1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4662.

Module TM4663.
Definition tm := TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LC_1LF---_1LD1RD".
Definition tm' := TM_from_str "1LB1RB_1RC1LE_0RE0RD_0LC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4663.

Module TM4664.
Definition tm := TM_from_str "1LB0RC_0RC0LF_1RD0RD_0LE1RB_1RC1LE_---0LA".
Definition tm' := TM_from_str "1LB1RE_0RC0LF_1RD0RD_0LE1RB_1RC1LE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4664.

Module TM4665.
Definition tm := TM_from_str "1LB0RD_0RC0LB_1LD1RC_1LA0RE_0RF1RA_0LA---".
Definition tm' := TM_from_str "1LB0RD_0RC0LB_1LD1RC_1LA0RE_0RF0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4665.

Module TM4666.
Definition tm := TM_from_str "1LB1LD_0RC1RE_1RD1RB_1LA0RC_1RF0LA_---1RA".
Definition tm' := TM_from_str "1LB1LD_0RC1RE_1RD1RB_1LA0RC_1RF0LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4666.

Module TM4667.
Definition tm := TM_from_str "1LB1LB_0RC1RE_0LD0RB_1LA0LD_1RF0LD_1RB---".
Definition tm' := TM_from_str "1LB0LE_0RC1RE_0LD0RB_1LA0LD_1RF0LD_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4667.

Module TM4668.
Definition tm := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LB1RF_---0RC".
Definition tm' := TM_from_str "1RB0LC_0RC0RE_1RD0LA_1LA0RD_1LE1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4668.

Module TM4669.
Definition tm := TM_from_str "1RB0LA_0RC1RB_1RD1RB_0LE1LD_---1LF_0LA0LB".
Definition tm' := TM_from_str "1RB0LA_0RC0RF_1RD1RB_0LE1LD_---1LF_0LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4669.

Module TM4670.
Definition tm := TM_from_str "1LB---_0LC0LF_1LD0RF_0RE0LA_1RC1RE_0LD0RE".
Definition tm' := TM_from_str "1LB---_0LC0LF_1LD0RF_0RE0LA_1RC1RE_0LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4670.

Module TM4671.
Definition tm := TM_from_str "1LB---_0LC0LF_1LD0RF_0RE0LA_1RC1RE_0LD1RB".
Definition tm' := TM_from_str "1LB---_0LC0LF_1LD0RF_0RE0LA_1RC1RE_0LD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4671.

Module TM4672.
Definition tm := TM_from_str "1LB---_0LC1RF_1LD0RE_1LE1LF_1RC1LA_1LA0RF".
Definition tm' := TM_from_str "1LB---_0LC1RF_1LD0RE_1LE1LF_1RF0RD_1LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4672.

Module TM4673.
Definition tm := TM_from_str "1LB0RA_0LC0LF_1LD---_1LE0RD_1RA0LE_0RC1LC".
Definition tm' := TM_from_str "1LB0RA_0LC0LF_1LD---_1LE0RD_1RA0LE_0RF1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4673.

Module TM4674.
Definition tm := TM_from_str "1LB1LE_0LC0RF_1RD0LA_0RA1RB_1LB---_1RE1RD".
Definition tm' := TM_from_str "1LB---_0LC0RD_1RA0LF_1RF1RE_0RF1RB_1LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4674.

Module TM4675.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF1LE_1RC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF1LF_1RC0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4675.

Module TM4676.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RD_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4676.

Module TM4677.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF1RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LB_0RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4677.

Module TM4678.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF1RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RC_0LC0RF_1RD0RE_0RA1LB_0LF---_0LD0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4678.

Module TM4679.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF1RB_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LB_0RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4679.

Module TM4680.
Definition tm := TM_from_str "1LB1RE_0LC1RE_1RD1LB_0RA---_0RF0LC_0LC0RD".
Definition tm' := TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4680.

Module TM4681.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA0LD_0RB1RF_0LD---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LB_0RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4681.

Module TM4682.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0LD_0RB0RF_1LC---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LB_0RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4682.

Module TM4683.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LE_0RA---_0RB1LF_0LE1RC".
Definition tm' := TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4683.

Module TM4684.
Definition tm := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB0RF_0LB---".
Definition tm' := TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA1LB_0RB0RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4684.

Module TM4685.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0RA_0LB1LF_0LA---".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4685.

Module TM4686.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LF_0LD0RA".
Definition tm' := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0LA0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4686.

Module TM4687.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LF_0LD0RA".
Definition tm' := TM_from_str "1LB0RD_0LC1RA_1RA1LD_0LE0RB_0RA0LF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4687.

Module TM4688.
Definition tm := TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1RB_0LD0RA".
Definition tm' := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA0LF_0LD0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4688.

Module TM4689.
Definition tm := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA---_0LF1RE_1LA0LB".
Definition tm' := TM_from_str "1LB0RB_0LC1RD_1RD1LE_0RA---_0LF1RF_1LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4689.

Module TM4690.
Definition tm := TM_from_str "1LB0RB_0LC1LE_1RD1LA_0RA0LF_0RD---_0RC0LB".
Definition tm' := TM_from_str "1LB0RB_0LC1RE_1RD1LA_0RA0LF_0LA0LD_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4690.

Module TM4691.
Definition tm := TM_from_str "1LB1LA_0LC0RE_1RD0LA_0RA1RB_0RF0LE_1RD---".
Definition tm' := TM_from_str "1LB---_0LC0RE_1RD0LD_1LB1LD_1RA1RF_0RD1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4691.

Module TM4692.
Definition tm := TM_from_str "1LB1RE_0LC0RC_1RD1LF_0LA---_0RA0LB_0LE1LD".
Definition tm' := TM_from_str "1LB1RD_0LC0RC_1RD1LE_0RA0LB_0LD1LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4692.

Module TM4693.
Definition tm := TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_0LA1RD".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RF_0RA0LE_0LD0RB_0LE1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4693.

Module TM4694.
Definition tm := TM_from_str "1RB1RD_0RC1LE_1LD1RC_1RB0LF_---1LF_0LE0LA".
Definition tm' := TM_from_str "1RB1RA_0RC1LE_1LD1RC_0LA0LF_---1LF_0LE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4694.

Module TM4695.
Definition tm := TM_from_str "1RB0RC_0RC0RD_1LD0RA_0LE---_1RA0LF_0LD1LA".
Definition tm' := TM_from_str "1RB0RC_1LB1RA_1LD0RA_0LE---_1RA0LF_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4695.

Module TM4696.
Definition tm := TM_from_str "1LB0RC_0LC0LA_1RD0LF_0RE---_0LA0RF_1LA1RE".
Definition tm' := TM_from_str "1LB0RC_0LC0LD_1RD0LF_0RE---_0LA0RF_1LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4696.

Module TM4697.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0LE---_1RF1RE_1LF1LA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4697.

Module TM4698.
Definition tm := TM_from_str "1LB---_0LC1LD_1RD1RC_0RE0LF_1LB0RC_0LA0RF".
Definition tm' := TM_from_str "1LB0RC_0LC1LD_1RD1RE_0RA0LF_1RD---_1LE1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4698.

Module TM4699.
Definition tm := TM_from_str "1LB0RF_0LC0LB_1RD0LE_0RE---_1RA0RB_1LD1RC".
Definition tm' := TM_from_str "1LB0RF_0LC0LB_1RD0LE_0RE---_1RA0RB_1LF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4699.

Module TM4700.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LE---_1RF1RE_1RA1LF".
Definition tm' := TM_from_str "1LB0LB_0LC0LA_1RD0RF_1RE---_1RF1LE_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4700.

Module TM4701.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LE---_1RF1RE_1RA1LF".
Definition tm' := TM_from_str "1LB1RC_0LC0LF_1RD0RA_1RE---_1RA1LE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4701.

Module TM4702.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0RD_1LE0LA_1LF---_1LA1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4702.

Module TM4703.
Definition tm := TM_from_str "1RB0RB_0RC0RA_1LD0LF_1LE---_1LF1RF_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4703.

Module TM4704.
Definition tm := TM_from_str "1RB0RB_0RC0RA_1LD0LF_1LE---_1LF0LF_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0RF_0LA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4704.

Module TM4705.
Definition tm := TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE---_1RA0RD_1RA0RB".
Definition tm' := TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE---_1RA0RD_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4705.

Module TM4706.
Definition tm := TM_from_str "1LB0RD_0LC---_1RD0LF_1RE0RD_0RA0RB_0LB1LD".
Definition tm' := TM_from_str "1LB0RD_0LC---_1RD0LF_1RE0RA_1LE1RD_0LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4706.

Module TM4707.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1RC".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4707.

Module TM4708.
Definition tm := TM_from_str "1LB0RB_0LC0LF_1RD1LB_1RE1RA_---0RA_1LC1RD".
Definition tm' := TM_from_str "1LB0RB_0LC0LF_1RD0LD_1RE1RA_---0RA_1LC1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4708.

Module TM4709.
Definition tm := TM_from_str "1LB0RB_0LC1RF_1RD1LD_1LE0LB_0RA1RE_0LD---".
Definition tm' := TM_from_str "1LB0RB_0LC1RF_1RD1LD_1RE0LB_0RA1RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4709.

Module TM4710.
Definition tm := TM_from_str "1LB0RF_0LC1RA_0LD1LE_0RE0LF_1RA---_0RA0RB".
Definition tm' := TM_from_str "1LB0RF_0LC0LD_0LD1LE_0RE0LF_1RA---_0RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4710.

Module TM4711.
Definition tm := TM_from_str "1RB---_0RC0LE_0RD1RF_1LE0LA_1LB0LD_0RD0RD".
Definition tm' := TM_from_str "1RB---_0RC0LE_0RD1RF_1LE0LA_1LB0LD_0LF0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4711.

Module TM4712.
Definition tm := TM_from_str "1LB1RF_0LC---_0LD0LB_1LE1LA_0RA0LF_0RE1LE".
Definition tm' := TM_from_str "1LB1RF_0LC---_0LD0LB_1LE1LA_0RA0LF_0RE1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4712.

Module TM4713.
Definition tm := TM_from_str "1LB1RF_0LC---_0LD0LB_1LE1LA_0RA0RA_0RE1LE".
Definition tm' := TM_from_str "1LB1RF_0LC---_0LD0LB_1LE1LA_0RA0RF_0RE1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4713.

Module TM4714.
Definition tm := TM_from_str "1LB1RE_0LC0LF_0RD0LE_1RA---_0RA0RB_1LB1LD".
Definition tm' := TM_from_str "1LB1RE_0LC0LF_0RD0LE_1RA---_0RA0RD_1LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4714.

Module TM4715.
Definition tm := TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RA_0LA0LB_1LD1RC".
Definition tm' := TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RA_0LA0LD_1LD1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4715.

Module TM4716.
Definition tm := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1RF---_1LA1LF".
Definition tm' := TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA1LE_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4716.

Module TM4717.
Definition tm := TM_from_str "1LB1RD_0LC0LB_1RC0RA_1RE0RA_1RF---_1RA1LF".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4717.

Module TM4718.
Definition tm := TM_from_str "1LB1RD_0LC0LB_1RC0RA_1RE0RA_1RF---_1RA0LD".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4718.

Module TM4719.
Definition tm := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LD_0LC0RF_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LE_1LC0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4719.

Module TM4720.
Definition tm := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LC_0RB0RF_---0LE".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LE_1LC0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4720.

Module TM4721.
Definition tm := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LC_0RF0LD_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LE_1LC0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4721.

Module TM4722.
Definition tm := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0LE0LC_0RE0RF_---0RC".
Definition tm' := TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RE0LE_1LC0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4722.

Module TM4723.
Definition tm := TM_from_str "1RB1LE_1LC0RB_0RD1RD_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA0RE_1LF0LA_0LF0LA_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4723.

Module TM4724.
Definition tm := TM_from_str "1LB0LE_1RC0RF_0LC1RD_1LA1RB_0RD1LA_0RD---".
Definition tm' := TM_from_str "1LB0LE_1RC---_0LC1RD_1LA1RF_0RD1LA_1RC0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4724.

Module TM4725.
Definition tm := TM_from_str "1RB0LB_1LC0RE_1LF1LD_1RA0LD_1RC0RA_---1LE".
Definition tm' := TM_from_str "1RB0LB_1LC0RE_1LF1LD_1RA0LD_0LD0RA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4725.

Module TM4726.
Definition tm := TM_from_str "1RB0RC_1LC0RE_1RA1LD_0LC0LA_1RF1RA_---1LA".
Definition tm' := TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF0LA_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4726.

Module TM4727.
Definition tm := TM_from_str "1RB1RF_1LC0RA_---1LD_0LE1LB_1LF1LA_1RB1LC".
Definition tm' := TM_from_str "1RB1LC_1LC0RF_---1LD_0LE1LB_1LF1LF_1RB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4727.

Module TM4728.
Definition tm := TM_from_str "1RB1LF_1LC0RB_0RF1LD_0RE---_1LA1RE_1LE0LA".
Definition tm' := TM_from_str "1RB1LE_0LC0RB_1RE1LD_0RB---_1LF0LA_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4728.

Module TM4729.
Definition tm := TM_from_str "1RB1LF_1LC0RB_1RE1LD_0RE---_1LA1RE_1LE0LA".
Definition tm' := TM_from_str "1RB1LE_0LC0RB_1RE1LD_0RB---_1LF0LA_1LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4729.

Module TM4730.
Definition tm := TM_from_str "1LB1RE_1RC0LF_1LD1RD_1LE0RD_1LA0LC_---1LB".
Definition tm' := TM_from_str "1LB1LE_1RC0LF_1LD1RD_1LE0RD_1LA0LC_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4730.

Module TM4731.
Definition tm := TM_from_str "1LB1RF_1RC0LA_0RD0LD_1RA0RE_1RB1LE_0LB---".
Definition tm' := TM_from_str "1RB1LE_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4731.

Module TM4732.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_1LC---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4732.

Module TM4733.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB1LF_0RB---".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4733.

Module TM4734.
Definition tm := TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA---_0LE1LF_1RE0LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA---_0LE1LF_1RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4734.

Module TM4735.
Definition tm := TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LA_0LC0LF_0RC---".
Definition tm' := TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LA_0LC1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4735.

Module TM4736.
Definition tm := TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA---_1LA1LF_1RE0LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA---_1LA1LF_1RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4736.

Module TM4737.
Definition tm := TM_from_str "1RB1RC_1LC0RA_1RF0LD_1LA1LE_1LA0RF_---0RA".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_---0LD_1LA0RB_1RB0LF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4737.

Module TM4738.
Definition tm := TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_0LF0RA_1RA---".
Definition tm' := TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LD_0LF0RA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4738.

Module TM4739.
Definition tm := TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0RA---".
Definition tm' := TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RD0LE_1LB---_0RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4739.

Module TM4740.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0LE0LD_0RC0LC_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RC_1RF---_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4740.

Module TM4741.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LA0LD_0RC0LC_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1RC_1LA0LB_1RD1LC_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4741.

Module TM4742.
Definition tm := TM_from_str "1RB0RB_1LC0RA_0LE0LD_1LC0LF_1RA---_0RA0RA".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_0LF1LD_0RD0LE_1LC1LC_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4742.

Module TM4743.
Definition tm := TM_from_str "1RB---_1LC1RF_0LE0LD_1LC1LA_0RA0LF_0RB0RA".
Definition tm' := TM_from_str "1RB---_1LC1RF_0LE0LD_1LC1LA_0RA0LF_0RB0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4743.

Module TM4744.
Definition tm := TM_from_str "1RB0LA_1LC---_1LC0LD_1RD0RE_0RC0RF_1LF1RA".
Definition tm' := TM_from_str "1RB0LA_1LC---_1LF0LD_1RD0RE_0RC0RF_1LB1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4744.

Module TM4745.
Definition tm := TM_from_str "1RB1RE_1LC0RE_1RA0LD_0LE1LF_0RF---_0LB1RC".
Definition tm' := TM_from_str "1RB1RE_1LC0RE_1RA0LD_0LB1LF_0RF---_0LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4745.

Module TM4746.
Definition tm := TM_from_str "1RB0RB_1LC0RA_1LA0LD_1LE---_0LF1RE_0LB0LF".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LA0LD_1LE---_0LF1RF_0LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4746.

Module TM4747.
Definition tm := TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RF_0RB0RE_1LE---".
Definition tm' := TM_from_str "1LB0LA_1RC0LA_1RA1RD_0LD0RE_1RF---_0RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4747.

Module TM4748.
Definition tm := TM_from_str "1LB1LC_1RC---_1RD1LC_1LF1RE_1RB0RD_1LA0LF".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4748.

Module TM4749.
Definition tm := TM_from_str "1LB0RA_1RC---_1RD1LC_1LF1RE_1RB0RD_0LA0LF".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4749.

Module TM4750.
Definition tm := TM_from_str "1RB1LE_1LC---_1LD1RC_1RF1LE_1LB0LA_1RD0RF".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LC---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4750.

Module TM4751.
Definition tm := TM_from_str "1RB0LB_1LC1LD_1RD1RC_0LE0RA_---1LF_1LA0LA".
Definition tm' := TM_from_str "1RB0LB_1LC1LD_1RD1RC_0LE0RA_---1LF_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4751.

Module TM4752.
Definition tm := TM_from_str "1LB---_1RC1LF_0LD1RC_0RD1LE_1LA0LB_1LC0RF".
Definition tm' := TM_from_str "1LB---_1RC1LF_0LD1RC_0RE1LE_1LA0LB_1LC0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4752.

Module TM4753.
Definition tm := TM_from_str "1RB---_1LC0LB_1RD1LC_1LB1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1RB1RC_1LA0LB_1RD1LC_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4753.

Module TM4754.
Definition tm := TM_from_str "1RB0LB_1LC0LA_1RD1LC_1LB1RE_1RF0RD_1RC---".
Definition tm' := TM_from_str "1RB1RC_1LA0LB_1RD1LC_1LB1RE_1RF0RD_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4754.

Module TM4755.
Definition tm := TM_from_str "1RB0RD_1LC0LB_1RD1LC_1RE1RA_1RF---_1LB1RC".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1LB1RD_1RE1LD_1RF1RA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4755.

Module TM4756.
Definition tm := TM_from_str "1RB0LF_1LC1RC_1LD0RC_1LE0LB_1LA1LD_---1LA".
Definition tm' := TM_from_str "1RB0LF_1LC1RC_1LD0RC_1LE0LB_1LA1RD_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4756.

Module TM4757.
Definition tm := TM_from_str "1RB0LF_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA0RB".
Definition tm' := TM_from_str "1RB0LF_1LC1RD_0LD0LC_1RE0RB_1RF---_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4757.

Module TM4758.
Definition tm := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Definition tm' := TM_from_str "1LB0RF_1RC1LE_0LD0RC_0RB1RE_0LA0LF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4758.

Module TM4759.
Definition tm := TM_from_str "1LB0RD_1RC1LF_0RD0RC_1LE1LB_0RB---_0LA0LD".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_1RD0RC_0LA0LE_1LF0RA_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4759.

Module TM4760.
Definition tm := TM_from_str "1LB1RA_1RC1LF_0RD0RC_1RE0LD_1LA---_1LE0LB".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_0RB0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4760.

Module TM4761.
Definition tm := TM_from_str "1LB1RA_1RC1LE_0RD0RC_1RA1LD_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_0RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4761.

Module TM4762.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA1LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA0LE_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4762.

Module TM4763.
Definition tm := TM_from_str "1LB1RD_1RC0RC_0LA1RB_1LE0LA_1LF0LD_0RC---".
Definition tm' := TM_from_str "1LB0LF_0RC---_1RD0RD_0LE1RC_1LC1RF_1LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4763.

Module TM4764.
Definition tm := TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RB0RA_0LC0LF_1RE---".
Definition tm' := TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RB0RA_0LC1LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4764.

Module TM4765.
Definition tm := TM_from_str "1RB0RE_1LC0RA_0LD1LB_0RA1LE_1RF0LB_---1RC".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_0LD1LB_1RD1LE_1RF0LB_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4765.

Module TM4766.
Definition tm := TM_from_str "1LB0LE_1RC0LA_1RD1RB_0RE0RF_1LF1LB_0RB---".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_1RD1RB_0RE0RF_1LF0RE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4766.

Module TM4767.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0LB1RF_---0RB".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RA1RF_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4767.

Module TM4768.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_0LB0RF_---0LE".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RA1RF_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4768.

Module TM4769.
Definition tm := TM_from_str "1LB0RE_1RC1LD_1RA0RB_0LB0LC_1RF1RC_---1LC".
Definition tm' := TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF0LC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4769.

Module TM4770.
Definition tm := TM_from_str "1RB0RC_1LC0RA_0LD0LB_1RE0LD_1RF---_1RB0RE".
Definition tm' := TM_from_str "1RB1RE_1LC0RA_0LD0LB_1RE0LD_1RF---_1RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4770.

Module TM4771.
Definition tm := TM_from_str "1LB0LB_1RC0RE_0LD0RB_0LA1LD_0RB1RF_0LC---".
Definition tm' := TM_from_str "1LB0LB_1RC0RE_0LD0RB_0LA1LD_1RF1RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4771.

Module TM4772.
Definition tm := TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA0LE_0LF1LC_0RA---".
Definition tm' := TM_from_str "1RB0RB_1LC1RD_1LD0LB_0RA1LE_1LF0RC_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4772.

Module TM4773.
Definition tm := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1LE_0LC---".
Definition tm' := TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1LB_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4773.

Module TM4774.
Definition tm := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA1LF_---0LF_1LB1RA".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA0LA_---0LF_1LB1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4774.

Module TM4775.
Definition tm := TM_from_str "1LB1RE_1LC0LB_1LD0LE_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_1LD1LC_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4775.

Module TM4776.
Definition tm := TM_from_str "1RB---_1RC0LD_1RD1RF_1LB1LE_0LB0RE_0LF0RA".
Definition tm' := TM_from_str "1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4776.

Module TM4777.
Definition tm := TM_from_str "1RB1LF_1RC1LA_1RD0LA_0LE0RC_---1LA_0LD1LC".
Definition tm' := TM_from_str "1RB1LF_1RC1RD_1RD0LA_0LE0RC_---1LA_0LD1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4777.

Module TM4778.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_0RF0RE_1RB0LF".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_0RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4778.

Module TM4779.
Definition tm := TM_from_str "1RB0LA_1RC---_1RD0RB_1LE0RF_0LA0LD_1RD1RB".
Definition tm' := TM_from_str "1RB0LA_1RC---_1RD0RB_1LE0RF_0LA0LD_1RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4779.

Module TM4780.
Definition tm := TM_from_str "1LB1RE_1LC0LD_1LD0LA_1RE1LA_0RF1RA_---0RA".
Definition tm' := TM_from_str "1LB1RE_1LC0LD_1LD0LA_1RD1LA_0RF1RA_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4780.

Module TM4781.
Definition tm := TM_from_str "1RB1RE_1RC1LB_1LD1RF_0RC1LA_---0LD_1RA0RC".
Definition tm' := TM_from_str "1RB1RE_1RC1LB_1LD1RF_1LC1LA_---0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4781.

Module TM4782.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LE1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC0LF_1LD1RE_1LB0LD_1RA0RC_0RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4782.

Module TM4783.
Definition tm := TM_from_str "1RB---_1RC0RF_1LD1LB_1RE0LD_1LB0RA_0RE0LC".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0RF0LE_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4783.

Module TM4784.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_1RA1RA_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0RF1RA_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4784.

Module TM4785.
Definition tm := TM_from_str "1LB1RA_1LC0LF_1RD0RF_1RE1LD_1RC0RA_---0LE".
Definition tm' := TM_from_str "1LB1RA_1LC0LF_1LD1LD_1RE1LD_1RE0RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4785.

Module TM4786.
Definition tm := TM_from_str "1LB1RA_1LC0LF_1RD1RD_1RE1LD_0LC0RA_---0LE".
Definition tm' := TM_from_str "1LB1RA_1LC0LF_1LD1RD_1RE1LD_0LC0RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4786.

Module TM4787.
Definition tm := TM_from_str "1LB1RA_1LC1LE_1RD0RA_1RC1LD_1LF0LD_---1LE".
Definition tm' := TM_from_str "1LB1RA_1LC1LE_1LD0RA_1RC1LD_1LF0LD_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4787.

Module TM4788.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1RF_0LF0LE_1LB0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1LB0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4788.

Module TM4789.
Definition tm := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LE_0RF0LC_0LC0RA".
Definition tm' := TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0RF0LE_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4789.

Module TM4790.
Definition tm := TM_from_str "1LB0RA_1LC---_1RD0LF_0RE0LE_1RF0LD_0RA0LA".
Definition tm' := TM_from_str "1LB0LE_1LC---_1RD0LD_0RF0LA_0RC0LC_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4790.

Module TM4791.
Definition tm := TM_from_str "1RB1LE_1RC0RB_0RD0LF_0LE---_1LF1LD_0LA0RA".
Definition tm' := TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA1LD_1LD1LF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4791.

Module TM4792.
Definition tm := TM_from_str "1LB---_1LC1LF_0LD1LA_0LE0LC_1RF1RB_0RE0RB".
Definition tm' := TM_from_str "1LB---_1LC1LF_0LD1LA_0LE0LC_1RF1RB_0RE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4792.

Module TM4793.
Definition tm := TM_from_str "1RB0RC_1RC1LD_0RD0RA_1LE0LB_1LF---_1LB1RF".
Definition tm' := TM_from_str "1RB---_1RC1LD_0RD0RC_1LE0LB_1LF---_1LB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4793.

Module TM4794.
Definition tm := TM_from_str "1LB1RF_1LC0RD_0LD0LB_1RE0LA_0RF---_0LB0RA".
Definition tm' := TM_from_str "1LB1RF_1LC0RD_0LD0LE_1RE0LA_0RF---_0LB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4794.

Module TM4795.
Definition tm := TM_from_str "1LB0LC_1LC0RC_0LD1RE_1RE1LF_0RB---_0LA1RA".
Definition tm' := TM_from_str "1LB0LC_1LC0RC_0LD1RE_1RE1LF_0RB---_0LA1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4795.

Module TM4796.
Definition tm := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_0LA0LE".
Definition tm' := TM_from_str "1LB0LC_1LC0RC_0LD0RE_1RE1LF_0RB---_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4796.

Module TM4797.
Definition tm := TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LA".
Definition tm' := TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4797.

Module TM4798.
Definition tm := TM_from_str "1RB1LB_1RC0LE_0RD0LD_1LE0RE_0LA1RF_0LB---".
Definition tm' := TM_from_str "1LB0LD_0RC1RB_1LD0RD_0LE1RF_1RA1LA_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4798.

Module TM4799.
Definition tm := TM_from_str "1LB1RA_1LC0RB_0LD---_1LE1RD_0LF1RB_1RF1LA".
Definition tm' := TM_from_str "1LB1RB_1LC0RB_0LD---_1LE1RD_0LF1RF_1RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4799.

Module TM4800.
Definition tm := TM_from_str "1LB1RA_1LC0RB_0LD1RB_1LE1RB_0LF---_1RF1LA".
Definition tm' := TM_from_str "1LB1RB_1LC0RB_0LD1RF_1LE1RB_0LF---_1RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4800.

Module TM4801.
Definition tm := TM_from_str "1RB---_1RC0RA_0RD0LE_1RE0LF_1LC1LD_1RA0RB".
Definition tm' := TM_from_str "1RB---_1RC0RA_0RD0LE_1RE0LF_1LC1LD_1RA1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4801.

Module TM4802.
Definition tm := TM_from_str "1LB---_1LC0LA_0RD1RE_1LE1RD_0LF0RC_0RF1RA".
Definition tm' := TM_from_str "1LB---_1LC0LA_0RD1RE_1LE1RD_1LF0RC_0RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4802.

Module TM4803.
Definition tm := TM_from_str "1LB0LA_1LC0RA_0RD0LA_1RB1RE_0RA1RF_0RC---".
Definition tm' := TM_from_str "1LB1LF_1LC0RA_0RD0LA_1RB1RE_0RA1RF_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4803.

Module TM4804.
Definition tm := TM_from_str "1RB0RF_1RC0RA_0LD0RB_0LA1LE_0RE0LA_1LC---".
Definition tm' := TM_from_str "1RB0RF_1RC0RA_0LD0RB_0LA1LE_0LA0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4804.

Module TM4805.
Definition tm := TM_from_str "1LB1RA_1LC0LF_1RC1RD_1RE1LD_1RE0RA_---0LE".
Definition tm' := TM_from_str "1LB1RA_1LC0LF_1LD1LD_1RE1LD_1RE0RA_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4805.

Module TM4806.
Definition tm := TM_from_str "1RB0LA_1RC1RD_1LB1RA_---0RE_1LF0RC_1LF0LA".
Definition tm' := TM_from_str "1RB0LA_1RC1RD_1LB1RA_---0RE_1LF0RC_1LF1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4806.

Module TM4807.
Definition tm := TM_from_str "1RB0LD_1RC0RF_1LA1RA_0RB1LE_0LC1RA_0RA---".
Definition tm' := TM_from_str "1RB0LE_1RC0RF_0LD1RA_1LA1RD_0RB1LC_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4807.

Module TM4808.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA0LD_1RE0RA_1RF---_1RC1LA".
Definition tm' := TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LA_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4808.

Module TM4809.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LA1RD".
Definition tm' := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4809.

Module TM4810.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LA1LB".
Definition tm' := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4810.

Module TM4811.
Definition tm := TM_from_str "1RB1LD_1RC0RE_1LA0LB_1LF0LA_0LA0RB_1LC---".
Definition tm' := TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1LD0RD_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4811.

Module TM4812.
Definition tm := TM_from_str "1LB1RD_1LC---_0RA0LA_0RE0RD_0LA0LF_1LF1LA".
Definition tm' := TM_from_str "1LB1RD_1LC---_0RA0LD_0RE0RD_0LA0LF_1LF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4812.

Module TM4813.
Definition tm := TM_from_str "1LB0LC_1RA0RD_---1RB_0RA1RE_1LF1RB_0LD0LF".
Definition tm' := TM_from_str "1LB0LC_1RA0RD_1LE1RB_0RA1RC_---0LF_0LD0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4813.

Module TM4814.
Definition tm := TM_from_str "1RB0LB_1LA1LC_1LA1RD_0RF1RE_0RF1RA_---1RC".
Definition tm' := TM_from_str "1RB0LC_1LA1LC_1LA1RD_0LB1RE_0RF1RA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4814.

Module TM4815.
Definition tm := TM_from_str "1RB1LA_1LA1RC_0RC0RD_1LE1RD_0LF0LA_---1LD".
Definition tm' := TM_from_str "1RB1LA_1LA1RC_0RC0RD_1LE1RE_1LF1RE_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4815.

Module TM4816.
Definition tm := TM_from_str "1RB0LC_1LB1LA_0LD0LA_1RD1RE_---1LF_0RB0RF".
Definition tm' := TM_from_str "1RB0LC_1LB1LA_0LD0LA_1RE---_1RE0RF_0RB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4816.

Module TM4817.
Definition tm := TM_from_str "1LB1RE_0RC1LC_---1LD_1RA1LF_1LB0RD_0LB0LE".
Definition tm' := TM_from_str "1LB0RD_0RC1LC_---1LD_1RE1LF_---1RA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4817.

Module TM4818.
Definition tm := TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0RB---".
Definition tm' := TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE0RC_0RB0LF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4818.

Module TM4819.
Definition tm := TM_from_str "1RB0RB_0LC1RA_1LA1RD_1LE0LC_1LF0LD_0RA---".
Definition tm' := TM_from_str "1RB0RB_0LC1RA_1LA1RD_1LE0LC_1LF0LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4819.

Module TM4820.
Definition tm := TM_from_str "1RB0LE_0LC1RF_0RA1LD_1LC0RB_1LB---_0RD0RE".
Definition tm' := TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC---_0RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4820.

Module TM4821.
Definition tm := TM_from_str "1LB0RE_0RC0LE_1RA1RD_0RE1RF_1LA0LE_0RB---".
Definition tm' := TM_from_str "1LB0RE_0RC0LE_1RA1RD_0RE1RF_1LA1LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4821.

Module TM4822.
Definition tm := TM_from_str "1RB1RC_0LC0RA_0RD1LD_1LE0RA_0LF---_1LC0LF".
Definition tm' := TM_from_str "1RB1RC_0LC1RC_0RD1LD_1LE0RA_0LF---_1LC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4822.

Module TM4823.
Definition tm := TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RE0RA".
Definition tm' := TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4823.

Module TM4824.
Definition tm := TM_from_str "1RB0RF_0LC0LC_1RF1LD_1RE1LB_---0LD_1RA0RD".
Definition tm' := TM_from_str "1RB0RF_0LC0LC_1RF1LD_1RE1LB_---0LD_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4824.

Module TM4825.
Definition tm := TM_from_str "1RB---_0LC0RE_0LD1LC_1LE0LE_1RB0RF_0RA0RA".
Definition tm' := TM_from_str "1RB---_0LC0RE_0LD1LC_1LE0LE_1RB0RF_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4825.

Module TM4826.
Definition tm := TM_from_str "1LB0LC_0RC0LD_1RA1RB_0LE1LF_---1RC_1RC1LB".
Definition tm' := TM_from_str "1LB0LF_0RC0LD_1RA1RB_1LE1LF_---0RA_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4826.

Module TM4827.
Definition tm := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0LA---_1RC0LF_1RF0LC".
Definition tm' := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0LA---_1RE0LF_1RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4827.

Module TM4828.
Definition tm := TM_from_str "1LB0RE_0RC1LD_---1RA_1LE1LE_1RC1LF_0LB0LA".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_---1RD_1LE0RB_1RC1LA_0LE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4828.

Module TM4829.
Definition tm := TM_from_str "1RB0RF_0RC0LD_1RD0LE_1LB1LC_1RF0RA_1RA---".
Definition tm' := TM_from_str "1RB0RF_0RC0LD_1RD0LE_1LB1LC_1RF1RA_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4829.

Module TM4830.
Definition tm := TM_from_str "1RB0LA_0RC0RF_1RD0LA_1LE1RB_---0LC_1LB0RD".
Definition tm' := TM_from_str "1RB0LA_0RC0RF_1RD0LA_1LE1RB_---1LF_0LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4830.

Module TM4831.
Definition tm := TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RB_0LB---_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4831.

Module TM4832.
Definition tm := TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RB_0LB---_0RD1RE".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4832.

Module TM4833.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1RE_1LC0LD".
Definition tm' := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF1RF_1LC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4833.

Module TM4834.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0LF_0LB0RD_0RA---".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0RF_0LA1LB_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4834.

Module TM4835.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0LF_0LB0RC_0RA---".
Definition tm' := TM_from_str "1RB1LC_0RC---_1LD0RE_0LA0RF_0LA1LB_0LE0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4835.

Module TM4836.
Definition tm := TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0RA_0LB1LF_0LC---".
Definition tm' := TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0LD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4836.

Module TM4837.
Definition tm := TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA0RF_0LF---_0LB0RB".
Definition tm' := TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RD_0LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4837.

Module TM4838.
Definition tm := TM_from_str "1RB0RE_0RC---_1LD0LC_0LA0LD_1RE1RF_0RB---".
Definition tm' := TM_from_str "1RB0RE_0RC---_1LD0LC_0LA0LD_1RE1RF_1LE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4838.

Module TM4839.
Definition tm := TM_from_str "1RB0RE_0RC---_1LD0LC_0LA0LD_1RE1LF_0RB1RF".
Definition tm' := TM_from_str "1RB0RE_0RC---_1LD0LC_0LA0LD_1RE1RF_1LE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4839.

Module TM4840.
Definition tm := TM_from_str "1RB0LC_0RC1RD_1LD1LC_0LA0RE_0RF0LE_1RB---".
Definition tm' := TM_from_str "1RB---_0RC1RD_1LD1LC_0LE0RF_1RC0LC_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4840.

Module TM4841.
Definition tm := TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0LA_1LC---".
Definition tm' := TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD0LA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4841.

Module TM4842.
Definition tm := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_1RE---".
Definition tm' := TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4842.

Module TM4843.
Definition tm := TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA---_1RF0LC_1RE1LF".
Definition tm' := TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0RE_1LF0RD_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4843.

Module TM4844.
Definition tm := TM_from_str "1RB1LD_0RC1RB_1LD1RC_1LA0LE_0LF1RB_---0LE".
Definition tm' := TM_from_str "1RB1LD_0RC1RE_1LD1RC_1LA0LE_0LF1RB_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4844.

Module TM4845.
Definition tm := TM_from_str "1RB1RA_0RC---_1LD1LE_1LC0RF_1RA0LF_1LB0RD".
Definition tm' := TM_from_str "1RB1RA_0RC---_1LD1LE_1LC0RF_1RA0LF_1LE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4845.

Module TM4846.
Definition tm := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1RC1LE_1LF0LA_---1LE".
Definition tm' := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1LC1LE_1LF0LA_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4846.

Module TM4847.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0LE---_1RF1RE_1LF1LA".
Definition tm' := TM_from_str "1RB1LC_0RC0RB_1LD1RF_1LE---_1LA0LA_0LE1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4847.

Module TM4848.
Definition tm := TM_from_str "1RB0RF_0RC1RA_1LD1RA_0LE0LD_1RA1LD_0RA---".
Definition tm' := TM_from_str "1RB0RF_0RC1RA_1LD0RD_0LE0LD_1RA1LD_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4848.

Module TM4849.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA1RA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4849.

Module TM4850.
Definition tm := TM_from_str "1RB1LC_0RC0RB_1LD0LA_0RE---_1LF1LE_1LA1RA".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA0LA_0RE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4850.

Module TM4851.
Definition tm := TM_from_str "1RB1LA_0RC0RF_1LD0LA_1LE1LC_---1RC_1RD0RE".
Definition tm' := TM_from_str "1RB1LA_0RC0RE_1LD0LA_0LA1LC_1RD0RF_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4851.

Module TM4852.
Definition tm := TM_from_str "1RB0LE_0RC1RE_0RD0RE_1LE---_0LF1RA_0RA1LF".
Definition tm' := TM_from_str "1RB0LE_0RC1RE_1RD0RE_1RE---_0LF1RA_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4852.

Module TM4853.
Definition tm := TM_from_str "1RB1LD_0RC1LC_0RD0RB_1LE1RB_0LF---_0LA0LE".
Definition tm' := TM_from_str "1RB1LD_0RC1LC_0RD0RD_1LE1RB_0LF---_0LA0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4853.

Module TM4854.
Definition tm := TM_from_str "1RB1LA_0RC0RD_0LD0RB_1LD1LE_0LA0LF_1RE---".
Definition tm' := TM_from_str "1RB---_0RC0RD_0LD0RB_1LD1LE_0LF1LA_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4854.

Module TM4855.
Definition tm := TM_from_str "1LB0RF_0LC0LB_0RD1RE_1RD0RE_1LB0RA_---0RE".
Definition tm' := TM_from_str "1LB0RF_1RB0RC_1LD0RA_0LE0LD_0RB1RC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4855.

Module TM4856.
Definition tm := TM_from_str "1RB1LF_0RC0RB_0LD0LA_1LE---_1LA1RE_1LD0LA".
Definition tm' := TM_from_str "1RB1LE_1RC0RB_0LC1LD_1LA1RD_1LF0LA_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4856.

Module TM4857.
Definition tm := TM_from_str "1RB0RB_0RC1LF_1LC1RD_1RA0LE_1RB0LD_1LD---".
Definition tm' := TM_from_str "1RB0RB_0RC0LF_1LC1RD_1RA0LE_0RF0LD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4857.

Module TM4858.
Definition tm := TM_from_str "1RB0RC_0RC0LD_1LA1RE_0LA1LD_0RF0RD_---1LC".
Definition tm' := TM_from_str "1RB1LA_0RC1LD_1LD0RE_1RD0LA_1RF1LE_---1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4858.

Module TM4859.
Definition tm := TM_from_str "1LB0RB_1RC0LA_1LE1LD_---1RA_0RF1LC_0LA1RF".
Definition tm' := TM_from_str "1LB0RB_1RC0LA_1LE1LD_---1RA_0RF1LC_0LC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4859.

Module TM4860.
Definition tm := TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_---0LF_1RA1LF".
Definition tm' := TM_from_str "1LB1RC_1RA0LE_1RD0LD_1LB0RA_---0LF_1RD1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4860.

Module TM4861.
Definition tm := TM_from_str "1LB1RA_1RC1LE_0LB1RD_1LA1LF_1LD0LB_---0RC".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RB1RD_1LA1LF_1LD0LB_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4861.

Module TM4862.
Definition tm := TM_from_str "1LB1RF_1RC1LB_1LE1RD_1RB0RC_1RA0LE_0LB---".
Definition tm' := TM_from_str "1RB1RB_0LC---_1RD1LC_1LF1RE_1RC0RD_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4862.

Module TM4863.
Definition tm := TM_from_str "1RB0LC_1LC0RE_0RB1LD_1RB0LD_---1RF_1RA1LA".
Definition tm' := TM_from_str "1RB1LC_1LA0RD_1RB0LC_---1RE_1RF1LB_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4863.

Module TM4864.
Definition tm := TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB0LD_0RF---_1RF1RA".
Definition tm' := TM_from_str "1RB1LC_1LA0RD_1RB0LC_---1RE_1RF1LB_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4864.

Module TM4865.
Definition tm := TM_from_str "1RB1RE_1LC0RC_1LE1LD_0RE---_1LF0RA_0LA0LB".
Definition tm' := TM_from_str "1RB1RE_1LC0RE_1LE1LD_0RE---_1LF0RA_0LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4865.

Module TM4866.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_1RE0RA".
Definition tm' := TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LE0LC_1LB---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4866.

Module TM4867.
Definition tm := TM_from_str "1RB0RF_1LC1RC_1RA0LD_0RA1LE_0LB1RC_0RC---".
Definition tm' := TM_from_str "1RB0RF_0LC1RD_1LD1RC_1RA0LE_0RA1LB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4867.

Module TM4868.
Definition tm := TM_from_str "1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RB---".
Definition tm' := TM_from_str "1RB1RE_1LC0RD_1LD0LD_1RA0LC_0LB0RF_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4868.

Module TM4869.
Definition tm := TM_from_str "1RB1LB_1LC0RE_1LA0LD_0LB---_0LC1RF_0RA1LB".
Definition tm' := TM_from_str "1RB1LA_1LC0RF_1LE0LD_0LB---_0RA1LB_0LC1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4869.

Module TM4870.
Definition tm := TM_from_str "1RB1LC_1LC0LE_1RE0LD_1LB0LF_---0RA_0RA1LC".
Definition tm' := TM_from_str "1RB0RF_1LC0LE_1RE0LD_1LB1LA_---0RA_0LB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4870.

Module TM4871.
Definition tm := TM_from_str "1RB1LF_1LC1LA_1LE0LD_0LC0RE_0RA0LA_1RD---".
Definition tm' := TM_from_str "1RB---_1LC0RE_1LE0LD_0LC0RE_0RF0LF_1RB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4871.

Module TM4872.
Definition tm := TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LB_1LE---".
Definition tm' := TM_from_str "1RB0RB_1LC0RA_1LE1LD_0RE0LF_1RA0LB_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4872.

Module TM4873.
Definition tm := TM_from_str "1RB0RB_1LC0RD_1RE0LD_0RE0RF_0LB0RA_0LE---".
Definition tm' := TM_from_str "1RB0RB_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4873.

Module TM4874.
Definition tm := TM_from_str "1RB0LF_1LC0RE_---0LD_1LE0RB_0LF1RA_0RA1LD".
Definition tm' := TM_from_str "1LB1RC_0RC1LF_1RD0LB_1LE0RA_---0LF_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4874.

Module TM4875.
Definition tm := TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LE0RB_0LC1RA_---1LD".
Definition tm' := TM_from_str "1LB1RC_0RC1LF_1RD0LB_1LE0RA_---0LF_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4875.

Module TM4876.
Definition tm := TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LB_1LA1LF_1LC1RF".
Definition tm' := TM_from_str "1RB1RA_0LC0RA_1LD1RC_---0LE_1LF0LB_1LA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4876.

Module TM4877.
Definition tm := TM_from_str "1RB---_1LC0RF_0RD1LC_1RD0LE_0LC0RA_0RE1LB".
Definition tm' := TM_from_str "1RB---_1LC0RF_1RC0LD_0LE0RA_0RC1LE_0RD1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4877.

Module TM4878.
Definition tm := TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_---1RE".
Definition tm' := TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4878.

Module TM4879.
Definition tm := TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_0LB---".
Definition tm' := TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4879.

Module TM4880.
Definition tm := TM_from_str "1LB0LC_1RC0LF_0RD0RC_1LE0RA_0LA---_1RE1LD".
Definition tm' := TM_from_str "1LB0LC_1RC0LF_0RD0RC_1LE0RA_0LA---_1RF1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4880.

Module TM4881.
Definition tm := TM_from_str "1LB1RA_1RC1LF_1LD0RC_0RD1LE_0RA---_1LA0LB".
Definition tm' := TM_from_str "1LB1RA_1RC1LD_1RA0RC_1LA0LE_0LF1LD_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4881.

Module TM4882.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1LD0RC_1RA1LF_1LA0LB_0RA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_0LD0RC_1RE1LF_1LA0LB_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4882.

Module TM4883.
Definition tm := TM_from_str "1RB---_1LC0RD_0LE1RB_0RB0RC_0LF1LA_0RA0LD".
Definition tm' := TM_from_str "1RB---_1LC0RE_0LF0LD_0RA0LE_0RB0RC_0LD1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4883.

Module TM4884.
Definition tm := TM_from_str "1RB0RF_1LC0RD_1LA1LB_---1RE_0RA1LA_1RC0LB".
Definition tm' := TM_from_str "1RB0RF_1LC0RD_1LA1LB_---1RE_0RA1LE_1RC0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4884.

Module TM4885.
Definition tm := TM_from_str "1LB0RD_1RC1RA_0LA0RB_1LE0LF_1LF---_1LC0LE".
Definition tm' := TM_from_str "1LB0RD_1RC1RA_0LA0RB_1LE1LF_1LF---_1LC0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4885.

Module TM4886.
Definition tm := TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_---1RC".
Definition tm' := TM_from_str "1LB1LC_1RC1LE_1RD0RB_1LE1RC_1RE0LF_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4886.

Module TM4887.
Definition tm := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC1LF_1LD---".
Definition tm' := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC0LF_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4887.

Module TM4888.
Definition tm := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC1LF_0RC---".
Definition tm' := TM_from_str "1LB0LE_1RC0RB_1LD0RB_0LA0RA_1LC0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4888.

Module TM4889.
Definition tm := TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE1LF_0RC0RE_1LC---".
Definition tm' := TM_from_str "1RB0RA_1LC1RB_1LE1LD_1RB0LC_1RA1LF_1LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4889.

Module TM4890.
Definition tm := TM_from_str "1RB0LC_1LC0LD_1LE1LA_---1RA_1RF1LB_0RC0RF".
Definition tm' := TM_from_str "1RB0RA_1LC0LE_1LF1LD_1RB0LC_---1RD_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4890.

Module TM4891.
Definition tm := TM_from_str "1RB0LB_1LC0RD_---1LA_0LE1RE_0RF0LB_0LA1RD".
Definition tm' := TM_from_str "1RB0LB_1LC0RD_---1LA_0LA1RE_0RF1LC_1LF1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4891.

Module TM4892.
Definition tm := TM_from_str "1RB0LB_1LC0RD_---1LA_0LE1RE_0RF0LB_0LA1RD".
Definition tm' := TM_from_str "1RB0LB_1LC0RD_---1LA_0LE1RE_0RF1LC_0LA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4892.

Module TM4893.
Definition tm := TM_from_str "1LB0RE_1RC1LD_---1RA_0LB1LE_1RC1LF_0RB0LA".
Definition tm' := TM_from_str "1LB0RB_1RC1LD_---1RA_0LB1LE_1RC1LF_1LC0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4893.

Module TM4894.
Definition tm := TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC---_0LF1LE_1RF1RB".
Definition tm' := TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE---_0LF1LE_1RF1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4894.

Module TM4895.
Definition tm := TM_from_str "1RB1RF_1RC1LB_1RD0RA_0LE0LB_---1LD_0RC0LE".
Definition tm' := TM_from_str "1RB1RF_1RC1LB_1RD0RA_0LE0LB_---1LD_0RC0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4895.

Module TM4896.
Definition tm := TM_from_str "1RB1RE_1RC1LF_1RD0RC_1LE0LF_---1LD_1RA1LB".
Definition tm' := TM_from_str "1RB0LF_1RC1LF_1RD0RC_1LE0LF_---1LD_1RA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4896.

Module TM4897.
Definition tm := TM_from_str "1RB0LA_1RC0LC_1LD0RE_1LF1LA_0LA0RB_---1LE".
Definition tm' := TM_from_str "1RB0LA_1RC0LC_1LD0RE_1LF1LA_1RD0RB_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4897.

Module TM4898.
Definition tm := TM_from_str "1RB---_1RC0RA_1LD0RE_0LF0LC_1RC1RA_1RA0LF".
Definition tm' := TM_from_str "1RB---_1RC0RA_1LD0RE_0LF0LC_1RC0RD_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4898.

Module TM4899.
Definition tm := TM_from_str "1RB1LF_1RC0RD_1LD0LE_0LA0LC_1LC0RA_1RE---".
Definition tm' := TM_from_str "1RB---_1RC0RD_1LD0LE_1LF0LC_1LC0RA_0RF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4899.

Module TM4900.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1RE0LD_0LF1LB_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LE_1LA0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4900.

Module TM4901.
Definition tm := TM_from_str "1RB---_1RC0RB_1LD0RA_0RF0LE_1LD0LC_1LA1RD".
Definition tm' := TM_from_str "1RB---_1RC0RB_1LD0RA_1LE0LD_0RF0LD_1LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4901.

Module TM4902.
Definition tm := TM_from_str "1RB0RC_1RC0LC_0RD1RE_1LE1RF_0LB---_0RA1LA".
Definition tm' := TM_from_str "1RB0RC_1RC0LC_0RD1RE_1LE1RF_0LB---_0RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4902.

Module TM4903.
Definition tm := TM_from_str "1RB---_1RC0RA_0LD1LE_1RE1LD_1RF0LC_0RD0RA".
Definition tm' := TM_from_str "1RB---_1RC0RA_0LD1LF_1RE1LD_1RE0LC_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4903.

Module TM4904.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0LD0LA_1RE0LE_0RA1LD_1LE---".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_0LD0LA_0LE0RC_0RA1LD_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4904.

Module TM4905.
Definition tm := TM_from_str "1RB0RF_1RC0RA_0LD---_1LE0LE_0RF1LD_1RD1LA".
Definition tm' := TM_from_str "1RB0RD_0RC0RA_1LD---_1RE1LA_1LF0LF_0RD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4905.

Module TM4906.
Definition tm := TM_from_str "1LB1RC_1LC0LF_0RD1LD_---0RE_1RA1RA_1LA1RE".
Definition tm' := TM_from_str "1LB1RC_1LC0LF_0RD0LD_---0RE_1RA0LB_1LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4906.

Module TM4907.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LA1LA".
Definition tm' := TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4907.

Module TM4908.
Definition tm := TM_from_str "1RB1LE_0LC1RF_1LA1RD_0RB0RE_1RB0LC_---1RC".
Definition tm' := TM_from_str "1RB0LC_0LC1RF_1LE1RD_0RB0RA_---1LA_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4908.

Module TM4909.
Definition tm := TM_from_str "1LB1LE_0RC0LA_---1RD_1RE0RA_0LF0RB_0RA1LA".
Definition tm' := TM_from_str "1LB1LE_0RC0LA_---1RD_1RE0RA_0LF0RB_0RF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4909.

Module TM4910.
Definition tm := TM_from_str "1LB1RF_0RC1LB_0LC1RD_1RE0RA_1RA---_1RB0LF".
Definition tm' := TM_from_str "1LB1RF_0RC1LB_0LD1RD_1RE0RA_1RA---_1RB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4910.

Module TM4911.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1LE_0LA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1LD_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4911.

Module TM4912.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0LD---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4912.

Module TM4913.
Definition tm := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_1RB---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4913.

Module TM4914.
Definition tm := TM_from_str "1RB0LA_0RC---_1RD0LE_0LE1RE_0RF1LF_0LA0RA".
Definition tm' := TM_from_str "1RB0LA_0RC---_1RD1RF_0LE1RE_0RF1LF_0LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4914.

Module TM4915.
Definition tm := TM_from_str "1RB0RF_0RC1LD_1RD0RA_0LE1RC_0LB1LE_---0LE".
Definition tm' := TM_from_str "1RB1RF_0RC1LD_1RD0RA_0LE1RC_0LB1LE_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4915.

Module TM4916.
Definition tm := TM_from_str "1RB0RF_0RC0RB_1RD0LE_1RE0RA_1LC0LE_0LE---".
Definition tm' := TM_from_str "1RB---_0RC0RB_1RD0LE_1RE1RF_1LC0LE_0LF0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4916.

Module TM4917.
Definition tm := TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0RC_0RC0LD".
Definition tm' := TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_0LA1RB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4917.

Module TM4918.
Definition tm := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1LE_1RA0RB".
Definition tm' := TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1LF_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4918.

Module TM4919.
Definition tm := TM_from_str "1RB1RE_0RC0RD_1LD0RC_0RE---_1RA0LF_1LE0LC".
Definition tm' := TM_from_str "1RB1RE_0RC0RD_1LD1LE_0RE---_1RA0LF_1LE0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4919.

Module TM4920.
Definition tm := TM_from_str "1RB0LC_0RC0RD_1LD0RC_1RE0LE_1RA0LF_---1LA".
Definition tm' := TM_from_str "1RB0LC_0RC0RD_1LD1LA_1RE0LE_1RA1LF_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4920.

Module TM4921.
Definition tm := TM_from_str "1RB0LF_0RC1RA_0RD1RF_1LE---_1LB0LE_0RB1LE".
Definition tm' := TM_from_str "1RB0LE_0RC1RA_1RD1RE_1LC---_0RB1LF_1LB0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4921.

Module TM4922.
Definition tm := TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA0LA_0LE1RE".
Definition tm' := TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA0LA_0LE1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4922.

Module TM4923.
Definition tm := TM_from_str "1RB1LA_1RC0RE_1RD1RE_1LD0LA_0LF0RD_---1LB".
Definition tm' := TM_from_str "1RB1LA_1RC0RE_1RD1RE_1LD0LA_1LF0RD_---0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4923.

Module TM4924.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1RC0LA".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1RC1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4924.

Module TM4925.
Definition tm := TM_from_str "1RB0LD_1RC1RE_1LD0RA_1LA0LA_0LC0RF_0LE---".
Definition tm' := TM_from_str "1RB1RC_0LA0RA_1RD---_1LE0RF_1LF0LF_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4925.

Module TM4926.
Definition tm := TM_from_str "1RB0RB_1RC0LF_1LD1RA_0LE0LD_1RE0RB_1LC---".
Definition tm' := TM_from_str "1RB0RF_1RC---_1LD1RA_0LE0LD_1RE0RF_1RC1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4926.

Module TM4927.
Definition tm := TM_from_str "1RB0RF_1RC0RD_1LD0RA_---0LE_1LB1RC_0LE1RC".
Definition tm' := TM_from_str "1RB1RE_1RC0RD_1LD0RA_---0LE_1LB0LF_0RB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4927.

Module TM4928.
Definition tm := TM_from_str "1RB1LD_1RC0RF_1LD0RC_1LA0LE_1RD0LC_---0RA".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_1LD0RC_1LA0LE_1RE0LC_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4928.

Module TM4929.
Definition tm := TM_from_str "1RB1LA_1RC1RB_1LD1RF_---0LE_1RA0LB_1RA0RC".
Definition tm' := TM_from_str "1RB1LA_1RC1RB_1LD1RF_---0LE_0RF0LB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4929.

Module TM4930.
Definition tm := TM_from_str "1RB0LE_1RC0RC_0RD1LF_1LD1RA_1RC0LA_1LA---".
Definition tm' := TM_from_str "1RB0LE_1RC0RC_0RD0LF_1LD1RA_0RF0LA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4930.

Module TM4931.
Definition tm := TM_from_str "1RB0LF_1RC1RA_0RD0RE_1LE1LA_0RA---_1LA0LD".
Definition tm' := TM_from_str "1RB0LF_1RC1RA_0RD0RE_1LE0RD_0RA---_1LA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4931.

Module TM4932.
Definition tm := TM_from_str "1RB---_1RC0RA_0LD1LE_1RE1LD_1RF0LC_0LE0RA".
Definition tm' := TM_from_str "1RB---_1RC0RA_0LD1LF_1LF1LE_1RF1LE_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4932.

Module TM4933.
Definition tm := TM_from_str "1RB---_1RC0RA_0LD1LE_1RE1LD_1RF0LC_0LE0RA".
Definition tm' := TM_from_str "1RB---_1RC0RA_0LD1LF_0RB1LE_1RF1LE_1RB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4933.

Module TM4934.
Definition tm := TM_from_str "1RB0LD_1RC0RE_0LD1RF_1LA1LD_1RA0RA_---1LB".
Definition tm' := TM_from_str "1RB0LE_0RC0RD_1LD0RF_1RA0RA_1LA1LE_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4934.

Module TM4935.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA1LF_0RD---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_1LA1LE_0RE1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4935.

Module TM4936.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA1LF_0RD---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4936.

Module TM4937.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD1LA_0RB1LE_1RA1LF_0RD---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_1LA1LE_1RA0LF_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4937.

Module TM4938.
Definition tm := TM_from_str "1RB1LD_1RC0RF_0LD1RF_0RF1LE_---1LF_1RB0LA".
Definition tm' := TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LF1LE_---1LF_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4938.

Module TM4939.
Definition tm := TM_from_str "1RB1LA_1RC0RF_1LC1LD_1LE1RD_0RC0LA_---0RE".
Definition tm' := TM_from_str "1RB1LA_1RC0RF_1RD1LD_1LE1RD_0RC0LA_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4939.

Module TM4940.
Definition tm := TM_from_str "1RB0LD_1RC1RB_1LA1LE_---1LA_1LC0RF_1RE1RE".
Definition tm' := TM_from_str "1RB0LD_1RC1RB_1LA1LE_---1LA_1LC0RF_1LF1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4940.

Module TM4941.
Definition tm := TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_0LA1RF_---0LD".
Definition tm' := TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RC0RF_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4941.

Module TM4942.
Definition tm := TM_from_str "1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD0LF_---1RA".
Definition tm' := TM_from_str "1RB0LC_0LC1RF_1LE1RD_0RC0LF_0LA1LA_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4942.

Module TM4943.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_1LE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_0RB0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 3 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4943.

Module TM4944.
Definition tm := TM_from_str "1LB---_1LC1LE_0RD1RC_1RF1RB_1LD0LB_1RE---".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA1RD_0LB---_1LF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 3 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4944.

Module TM4945.
Definition tm := TM_from_str "1RB0RD_0LC0RE_0RA1LD_1RE0LF_1RA1LB_1LA---".
Definition tm' := TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RE0RD_1RB0RC_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4945.

Module TM4946.
Definition tm := TM_from_str "1RB0RD_0LC0RE_0RA1LD_1RE0LF_1RA1LB_1LA---".
Definition tm' := TM_from_str "1LB---_1RC0RF_1RD0RC_0RE0RB_0LF1RA_1LF0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4946.

Module TM4947.
Definition tm := TM_from_str "1RB0RE_0LC1RF_1LD1LC_1RA0LC_1RD0RD_---1LA".
Definition tm' := TM_from_str "1LB0RF_1RC0RC_1RE0LD_1LC1LD_0RA0RB_---1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4947.

Module TM4948.
Definition tm := TM_from_str "1LB1LE_1RC0LF_0RC1RD_1LA1RD_---1LB_1RA0LB".
Definition tm' := TM_from_str "1LB1LC_1RC0LD_1LD1LC_1RE0LB_0RE0RF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4948.

Module TM4949.
Definition tm := TM_from_str "1RB0LE_1LC1RA_0RA0LD_0LE0LA_1RC0LF_---0RA".
Definition tm' := TM_from_str "1LB1RC_1LC0LD_1RA1LD_1RF1LE_---0RB_0LC0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4949.

Module TM4950.
Definition tm := TM_from_str "1LB0RC_1RC0LE_1LD1RC_1RF0LB_1RE1RA_---0RD".
Definition tm' := TM_from_str "1LB0LE_1LC1RB_1RD0LA_---0RC_1RE1RF_1LA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4950.

Module TM4951.
Definition tm := TM_from_str "1RB0LB_1LC0RD_---1LA_0LE1RE_0RF1LC_0LA1RD".
Definition tm' := TM_from_str "1LB1RD_1LC0RD_1RB0LF_---1RE_0RA0LF_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 4 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4951.

Module TM4952.
Definition tm := TM_from_str "1LB1RE_1LC0LB_0RC1RD_1RA1LD_1RF0RA_1RD---".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 5 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4952.

Module TM4953.
Definition tm := TM_from_str "1RB1LA_1LC1RF_1LA0LD_0RE0LC_1RA---_1RE0RB".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_0RD1LD_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 6 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4953.

Module TM4954.
Definition tm := TM_from_str "1LB1RA_1LC1LD_0RA1LB_---1RE_1LF0RF_1RB0LE".
Definition tm' := TM_from_str "1LB1RA_1LC0RC_1RD0LB_1LF1LE_---1RB_0RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 5 4 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4954.

Module TM4955.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_1LE0RE".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_0RB0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 6 4 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4955.

Module TM4956.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RD_1RE1LA_0RA0RF_1LE0RE".
Definition tm' := TM_from_str "1LB1RB_1RC1LE_0RE0RD_0RB0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 6 4 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4956.

Module TM4957.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_0RA0RF_1LE0RE".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_0RE0RD_0RB0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 6 4 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4957.

Module TM4958.
Definition tm := TM_from_str "1RB1LD_1RC0RB_0RD1RF_1LE0LA_1LF---_1LA1RF".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_1RD1RE_1LE---_1LA1RE_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 6 4 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4958.

Module TM4959.
Definition tm := TM_from_str "1RB0RA_0RC0LE_0LD---_1LE1LC_0LF0RF_1RA1LD".
Definition tm' := TM_from_str "1RB1RE_0LC0RC_1RE1LD_1LB1LF_0RA0RE_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 8 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4959.

Module TM4960.
Definition tm := TM_from_str "1LB1RA_1RC0LD_1RA1RC_1RE1LD_0RF0RA_---1RE".
Definition tm' := TM_from_str "1LB1RA_1LC0LD_1RA1RC_1RE1LD_0RF0RA_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 8 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4960.

Module TM4961.
Definition tm := TM_from_str "1LB1RA_1RC0LD_1RA1RC_1RE1LD_0RF0RA_---0RD".
Definition tm' := TM_from_str "1LB1RA_1LC0LD_1RA1RC_1RE1LD_0RF0RA_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 8 7 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4961.

Module TM4962.
Definition tm := TM_from_str "1LB0RE_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 9 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4962.

Module TM4963.
Definition tm := TM_from_str "1LB1RB_1RC1LE_0RD0RC_1LD0LB_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RB_1RC1LE_0RE0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 9 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4963.

Module TM4964.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RE1RA_1RF0RB_1RA---".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_1LD1LE_1RE---_1RA1LE_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 7 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4964.

Module TM4965.
Definition tm := TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA1LD_1RD0RA_1RD---".
Definition tm' := TM_from_str "1LB0RB_0LC---_1LD0LC_1RE1LD_0RA1RF_1RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 9 8 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4965.

Module TM4966.
Definition tm := TM_from_str "1LB1RA_1RC1LE_1RA0RD_0RC0RC_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4966.

Module TM4967.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0RD1RE_1LE---_1LA1RE_1LD0LA".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4967.

Module TM4968.
Definition tm := TM_from_str "1LB0RC_1RB1RA_0RD---_1LE0LD_0LF0LE_1RC0RB".
Definition tm' := TM_from_str "1LB0LA_0LC0LB_1RD0RE_0RA---_1RE1RF_0RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 13 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4968.

Module TM4969.
Definition tm := TM_from_str "1LB0LA_0LC0LB_1RD0RE_0RA---_1RE1RF_0RD1RA".
Definition tm' := TM_from_str "1LB0LA_0LC0LB_1RD0RE_0RA---_1RE1RF_0RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 13 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4969.

Module TM4970.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_0LC0RA".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_0RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 11 8 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4970.

Module TM4971.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0LE0LD_0RB0LC_1RF0RB_1RA---".
Definition tm' := TM_from_str "1LB---_1LC1RD_0LD0LC_1RE0RB_1RF---_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 9 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4971.

Module TM4972.
Definition tm := TM_from_str "1LB0RD_1LC1RB_1RD1LE_1RB0RA_1LF0LC_1LB---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 11 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4972.

Module TM4973.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1LE0RD_0RE1RB_1LA0LC".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 11 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4973.

Module TM4974.
Definition tm := TM_from_str "1LB0RE_1LC1RB_1RD1LE_1RB0RD_1LF0LC_1LA---".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RD0RC_1LA1RA_1LF0LB_1LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 11 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4974.

Module TM4975.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RB0RE_---0RD_1LA0LC".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 11 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4975.

Module TM4976.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LE---_1RF1RE_1RA1LA".
Definition tm' := TM_from_str "1RB1LB_1LC1RF_0LF0LD_1LE0LC_1RA---_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 10 10 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4976.

Module TM4977.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_0LE0RE".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_1RA0RD_1RC0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 12 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4977.

Module TM4978.
Definition tm := TM_from_str "1RB1LD_1RC0RB_1LD1RF_1LE0LA_1LF---_1LA1RF".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_0RD0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 13 8 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4978.

Module TM4979.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0RC1RB_1RA0RC".
Definition tm' := TM_from_str "1LB1RF_1LC0LB_1LD1LE_1RE---_1RA1LE_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 15 7 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4979.

Module TM4980.
Definition tm := TM_from_str "1LB0LA_0LC0LB_1RD0RE_0RA---_1RE1RF_0RD0LB".
Definition tm' := TM_from_str "1LB0LA_0LC0LB_1RD0RE_0RA---_1RE1RF_0RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 18 6 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4980.

Module TM4981.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LA0LD_1LC0LC_1RF0RB_1RA---".
Definition tm' := TM_from_str "1LB1RF_0LC0LB_1LD0RC_1RE---_1RA1LE_1RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 15 14 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4981.

Module TM4982.
Definition tm := TM_from_str "1LB---_1LC1RC_1RD1LF_0RF0RE_1LF0RD_1LA0LC".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RD_1RE1LA_0RF0RE_1LF0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 20 17 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4982.

Module TM4983.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LA0LD_0LB0LC_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1LA1RB_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 20 19 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4983.

Module TM4984.
Definition tm := TM_from_str "1RB---_1RC0LF_1LD1RF_0LE0LD_1RE0RC_1RA0RC".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_1LA0LD_0LE0LC_1RA---_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 20 20 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4984.

Module TM4985.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_0RF0RE_0LF0RD_1LA0LC".
Definition tm' := TM_from_str "1LB1RA_1RC1LE_0RE0RD_1RB0RC_1LF0LB_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 22 18 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4985.

Module TM4986.
Definition tm := TM_from_str "1LB---_1LC1RD_0LD0LC_1RE0RB_1RF---_1RB1LF".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_0LF0LD_1LE0LC_1RA---_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 22 18 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4986.

Module TM4987.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0LF1RB_1RA0RC".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LA0LD_0LB0LC_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 21 20 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4987.

Module TM4988.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0LA1RB_1RA0RC".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_1LA0LD_0LE0LC_1RA---_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 21 20 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4988.

Module TM4989.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1RA1RC".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_1LA0LD_0LB0LC_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 22 20 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4989.

Module TM4990.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LC0LF_0RB0LE".
Definition tm' := TM_from_str "1RB---_1RC0LF_1LD1RF_0LE0LD_1RE0RC_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 24 20 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4990.

Module TM4991.
Definition tm := TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_1RC0LF_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1LA0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 25 21 7 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4991.

Module TM4992.
Definition tm := TM_from_str "1RB---_1RC1LC_1LD1RF_0LE0LD_1RE0RC_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1LA0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 25 21 7 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4992.

Module TM4993.
Definition tm := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_0RF0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LC_1LD1RF_1LE0LD_1RC0LF_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 26 20 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4993.

Module TM4994.
Definition tm := TM_from_str "1RB1LF_1RC0RB_1RD1RE_1LE---_1LA1RE_1LD0LA".
Definition tm' := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 25 22 9 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4994.

Module TM4995.
Definition tm := TM_from_str "1LB1RA_1RC1LE_0RE0RD_0RB0RC_1LF0LB_1LA---".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_0RF0RE_1LF0RD_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 28 23 7 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4995.

Module TM4996.
Definition tm := TM_from_str "1RB---_1RC1LC_1LD1RF_0LF0LE_1RD0LD_1RA0RC".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LD_1LE1RA_0LA0LF_1LB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 27 25 7 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4996.

Module TM4997.
Definition tm := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RF0RE_0LA1LC".
Definition tm' := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_0RE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 36 22 9 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4997.

Module TM4998.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_0LF0LE_1RF0LD_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_0LF0LE_1LA0LD_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 1 43 35 9 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM4998.

Module TM4999.
Definition tm := TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF0LF_0RC0RB".
Definition tm' := TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC0RB_0LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 120 70 16 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM4999.

Module TM5000.
Definition tm := TM_from_str "1LB0RC_0LC0LB_1RC0RD_1LA0RE_1LA1RF_---1LA".
Definition tm' := TM_from_str "1LB1RD_0LC0LB_1RC1LA_---0RE_1LA0RF_1LA0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5000.

Module TM5001.
Definition tm := TM_from_str "1RB0RA_1LC1LB_0LD0LB_0LE1RB_0LF---_1RF1RA".
Definition tm' := TM_from_str "1RB0RA_1LC1LB_0LD0LB_0LE0LF_0LF---_1RF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5001.

Module TM5002.
Definition tm := TM_from_str "1LB0RE_1LC1RE_0LD0LC_1RD1LB_---0RF_1LB0RA".
Definition tm' := TM_from_str "1LB1RF_1LC0RD_0LD0LC_1RD0RE_1LB0RA_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5002.

Module TM5003.
Definition tm := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1LE0LA_---0LF_1LB1LC".
Definition tm' := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1LE0LA_---0LF_1RC1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5003.

Module TM5004.
Definition tm := TM_from_str "1RB1LE_0RC1RB_1LD0RC_1LE0LB_1LF0LD_1LA---".
Definition tm' := TM_from_str "1RB1RE_0RC1RB_1LD0RC_1LE0LB_1LF0LD_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5004.

Module TM5005.
Definition tm := TM_from_str "1RB1LA_0RC0RC_1LC1RD_1LE1RD_---1LF_0LD0LA".
Definition tm' := TM_from_str "1RB1LA_0RC0RC_1LD1RC_1LE1LF_---1RC_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5005.

Module TM5006.
Definition tm := TM_from_str "1RB0RD_1LC0LE_1RE0LD_1LB0LF_---0RA_0RA1LC".
Definition tm' := TM_from_str "1RB0RF_1LC0LE_1RE0LD_1LB1LA_---0RA_0LB0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5006.

Module TM5007.
Definition tm := TM_from_str "1RB0RE_1LC1LE_1RA0LD_1LB0LF_---0RD_0RA1LC".
Definition tm' := TM_from_str "1RB1RE_1LC0LE_1RA0LD_1LB0LF_---0RA_0RA1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5007.

Module TM5008.
Definition tm := TM_from_str "1RB0LD_1RC0RF_1LA1LF_1LC0LE_0RB1LA_---0RD".
Definition tm' := TM_from_str "1RB0LD_1RC1RF_1LA0LF_1LC0LE_0RB1LA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5008.

Module TM5009.
Definition tm := TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE0RD".
Definition tm' := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LB_0RD1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 10 10 6 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5009.

Module TM5010.
Definition tm := TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RB_0RC1LD_0RD1RE".
Definition tm' := TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 10 10 6 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5010.

Module TM5011.
Definition tm := TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1RD_1RB1LF_1LC0LE".
Definition tm' := TM_from_str "1RB1LE_1LC---_1LD1RC_1RF1LE_1LB0LA_1RD0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5011.

Module TM5012.
Definition tm := TM_from_str "1LB1LC_1RA---_0LE1RD_1RE0RC_1LA1LF_1LE0RF".
Definition tm' := TM_from_str "1LB1LC_1RA---_0LE1RD_0RF0RC_1LA1LF_1LE0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5012.

Module TM5013.
Definition tm := TM_from_str "1RB0LC_1LA0RD_1RA0LA_0RE---_0LC0RF_1RE1RA".
Definition tm' := TM_from_str "1RB0LC_1LA1RD_1RA0LA_1LE---_0LC0RF_1RE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5013.

Module TM5014.
Definition tm := TM_from_str "1RB0LC_1LA0RE_0LD---_0RE0LF_1LB0RB_1LD1LB".
Definition tm' := TM_from_str "1RB1LC_1LA0RF_1RD---_0RF0LE_1LD0LD_1LB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5014.

Module TM5015.
Definition tm := TM_from_str "1RB0RF_0LC1RA_1RD1LB_0RE---_0LB1RE_1LF0RC".
Definition tm' := TM_from_str "1RB0RF_0LC1RA_1RD1LB_0RE---_1RB1RE_1LF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5015.

Module TM5016.
Definition tm := TM_from_str "1RB1RF_0RC1LD_1RD---_1LE0RA_0LB1LA_0RD0LB".
Definition tm' := TM_from_str "1RB1RF_0RC1LD_1RD---_1LE0RA_0LB1RF_0RD0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5016.

Module TM5017.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LF_0LF0LB_0RC0LD".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5017.

Module TM5018.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0LB_0RC0LD".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5018.

Module TM5019.
Definition tm := TM_from_str "1LB1RC_0LC0LB_1RD0RA_0LE---_1RF1RE_1RA1LF".
Definition tm' := TM_from_str "1LB1RE_1LC0LB_1LD0LE_1RA1LD_1RF0RA_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5019.

Module TM5020.
Definition tm := TM_from_str "1RB1RE_0RC1RB_0RD1RB_0RE---_0RF0LF_1LF1LA".
Definition tm' := TM_from_str "1RB1RE_0RC1RB_0RD0RF_0RE---_0RF0LF_1LF1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5020.

Module TM5021.
Definition tm := TM_from_str "1LB1RE_0LC---_0LD0LB_1RE1LA_0RF1LF_0RA0RE".
Definition tm' := TM_from_str "1LB1RE_0LC---_0LD0LB_1RE1LA_0RF1LF_1LE0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5021.

Module TM5022.
Definition tm := TM_from_str "1RB0LC_1LC0RA_1RA1LD_0LE1LA_1RC0LF_---1LB".
Definition tm' := TM_from_str "1RB0LF_1LC0RA_---1LD_0LE1LA_1RF1LC_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5022.

Module TM5023.
Definition tm := TM_from_str "1LB0RA_1RC1LF_0LF1RD_1RE---_1RA1RC_0RE0LE".
Definition tm' := TM_from_str "1LB0RA_0RC1LC_0RD0LD_1RA1RE_0LC1RF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5023.

Module TM5024.
Definition tm := TM_from_str "1LB0RB_1RC0LE_0RC0RD_1RA1RC_1LA1LF_1LE---".
Definition tm' := TM_from_str "1LB0RB_1RC0LF_0RC1RD_0RE0LA_1LF---_1LA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5024.

Module TM5025.
Definition tm := TM_from_str "1RB---_1LC1LF_1RD0LD_0LB0RE_1RC1RD_0RD0LA".
Definition tm' := TM_from_str "1RB---_1LC1LF_1RD0LD_0LB0RE_1RC0RE_0RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5025.

Module TM5026.
Definition tm := TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0LE_1LA0LB_1RA1RF".
Definition tm' := TM_from_str "1RB1LA_1LC0RE_---0LD_1LE0LF_1RA1RE_1LA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5026.

Module TM5027.
Definition tm := TM_from_str "1RB1LD_1LC1LE_1LA1RC_1LB0LA_---1RF_1RA0RF".
Definition tm' := TM_from_str "1RB1LD_1LC1LE_1LA1RC_1LB0LA_---1RF_0LA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5027.

Module TM5028.
Definition tm := TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LB0LA_---0RF_1RA0RE".
Definition tm' := TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LB0LA_---0RF_0LA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5028.

Module TM5029.
Definition tm := TM_from_str "1LB---_1RC1LA_1LD1RC_1RF1LE_1LC0LD_0RB0RF".
Definition tm' := TM_from_str "1LB---_1RC1LA_1LD1RC_1RF1LE_1LC0LD_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5029.

Module TM5030.
Definition tm := TM_from_str "1LB0LD_1RC---_1LD1RC_1RF1LE_1LC1LA_0RE0RF".
Definition tm' := TM_from_str "1LB0RA_1RC---_1LD1RC_1RA1LE_1LC1LF_1LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5030.

Module TM5031.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0LE_1RA---".
Definition tm' := TM_from_str "1RB0RF_1LC1RB_0RC1RD_0RA1LE_1LC0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5031.

Module TM5032.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RA0LE_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_0LF0LD_1LE0LC_1RA---_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5032.

Module TM5033.
Definition tm := TM_from_str "1RB---_1LC0RD_0LD0LB_1RE1RB_0LF0RF_0RB0RA".
Definition tm' := TM_from_str "1RB---_1LC0RD_0LD0LB_1RE0LD_0LF0RF_0RB0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5033.

Module TM5034.
Definition tm := TM_from_str "1LB0RF_1LC1RE_1LD0RB_1RB0LC_0RA1RC_---1RD".
Definition tm' := TM_from_str "1LB1RF_1LC1RE_1LD0RB_1RB0LC_0RA1RC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5034.

Module TM5035.
Definition tm := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_1RA0RF_1LA0LC".
Definition tm' := TM_from_str "1LB---_1LC1RB_1RD1LF_1RE0RD_0RF0RF_1LA0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5035.

Module TM5036.
Definition tm := TM_from_str "1LB1RD_1LC---_1RD0LD_0RA0RE_0RA0LF_1LE0LB".
Definition tm' := TM_from_str "1LB1RD_1LC---_1RD0LE_0RA0RE_0RA0LF_1LE0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5036.

Module TM5037.
Definition tm := TM_from_str "1LB1RD_1LC---_1RD1LB_0RA0RE_0RA0LF_1LE0LB".
Definition tm' := TM_from_str "1LB1RD_1LC---_1RD0LE_0RA0RE_0RA0LF_1LE0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5037.

Module TM5038.
Definition tm := TM_from_str "1LB0LE_1LC0RC_0RD0LA_0RE1RB_1RB0LF_1RD---".
Definition tm' := TM_from_str "1LB0LE_1LC0RC_0RD0LA_0RE1RB_1LC0LF_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5038.

Module TM5039.
Definition tm := TM_from_str "1LB0RD_1LC0LE_1RA0RF_1RA1RC_1LF1LC_---0LB".
Definition tm' := TM_from_str "1LB0RD_1LC0LE_1RA0RF_1RA1RD_1LF1RB_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5039.

Module TM5040.
Definition tm := TM_from_str "1LB0RC_1RA0LE_1RD0RF_0LD0RB_1LB1LA_0RB---".
Definition tm' := TM_from_str "1LB0RC_1RA0LE_1RD0RF_0LD0RB_1LB1LE_0RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5040.

Module TM5041.
Definition tm := TM_from_str "1LB1LD_0RC0LE_1RB1RD_1LB1LF_1LA0LC_---1RB".
Definition tm' := TM_from_str "1LB0LF_0RC0LD_1RB1RA_1LE0LC_1RB1LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5041.

Module TM5042.
Definition tm := TM_from_str "1LB1LD_0RC1LC_0LD1RD_0RE0LE_1LF0RE_0LA---".
Definition tm' := TM_from_str "1LB0RE_0RC1LC_0LD1RD_0RE0LE_1LF0RE_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5042.

Module TM5043.
Definition tm := TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1LB_0RB1LA_---0RA".
Definition tm' := TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1LB_1LA0RA_---0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5043.

Module TM5044.
Definition tm := TM_from_str "1LB0RF_0RC0LD_1RA1RB_0LE1LF_---1RC_1RC1LB".
Definition tm' := TM_from_str "1LB0LF_0RC0LD_1RA1RB_1LE1LF_---0RA_1RC1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5044.

Module TM5045.
Definition tm := TM_from_str "1RB1RD_0LC1RA_0LC1LA_0RF0RE_1LB1RE_0RE---".
Definition tm' := TM_from_str "1RB1RD_0LC1RA_0LD1LA_0RF0RE_1LB1RE_0RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5045.

Module TM5046.
Definition tm := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA1RA_1RA0RF".
Definition tm' := TM_from_str "1RB1LC_0RC0RF_1LD0LA_1LE---_1LA1RA_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5046.

Module TM5047.
Definition tm := TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LE---_1LB0RA_0RA0RB".
Definition tm' := TM_from_str "1RB1RF_1LC0RE_1LA0LD_0LE---_1LB0RA_1RD0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5047.

Module TM5048.
Definition tm := TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LE---".
Definition tm' := TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB1RF_0LD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5048.

Module TM5049.
Definition tm := TM_from_str "1LB0RE_1RC1LF_0RD0RC_1LD0LA_1LC---_1LA0LA".
Definition tm' := TM_from_str "1LB1LB_1RC1LF_1LD0RC_1RE---_1LA1RE_0LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5049.

Module TM5050.
Definition tm := TM_from_str "1RB0LB_1RC0LA_1LB0RD_0RE---_0LA0RF_1RE1RB".
Definition tm' := TM_from_str "1RB0LB_1RC0LA_1LB1RD_1LE---_0LA0RF_1RE0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5050.

Module TM5051.
Definition tm := TM_from_str "1LB1RD_0RC0LE_---1RD_1RA0RB_1LF1LD_0LA1LD".
Definition tm' := TM_from_str "1LB1RE_0RC0LF_---1RD_0LA1LE_1RA0RB_1LD1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5051.

Module TM5052.
Definition tm := TM_from_str "1RB1RF_0RC1LC_1RD1LE_1LB0LD_0RA---_0RE0RB".
Definition tm' := TM_from_str "1RB1RE_0RC1LC_1RD1RE_1LB0LD_0RF0RB_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5052.

Module TM5053.
Definition tm := TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LB---_0LA0RF".
Definition tm' := TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LB---_1RA0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5053.

Module TM5054.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LF0LE_1RC1LF".
Definition tm' := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_0LA0LF_1LB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5054.

Module TM5055.
Definition tm := TM_from_str "1RB1LD_1RC0RB_0RD0RD_1LE0LA_1LF---_1LA1RF".
Definition tm' := TM_from_str "1RB1LF_1RC0RB_1RD0RF_1LE---_1LA1RE_1LD0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5055.

Module TM5056.
Definition tm := TM_from_str "1RB1LD_1RC0LA_1LA0RB_0LE1LB_1RA0LF_---1LC".
Definition tm' := TM_from_str "1RB1LE_1RC0LA_1LD0RB_---1LE_0LF1LB_1RA1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5056.

Module TM5057.
Definition tm := TM_from_str "1RB1LD_1RC1RE_1LA0LE_0LC0LA_1RF1RB_---0RA".
Definition tm' := TM_from_str "1RB1LD_1LC1RE_1LA1RC_0LC0LA_1RF1RB_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5057.

Module TM5058.
Definition tm := TM_from_str "1RB1LD_1RC---_1LA1RC_1LE0LA_1RF0LB_1RA0RF".
Definition tm' := TM_from_str "1LB1RA_0RC1LE_1LD0RC_1RA---_1LF0LB_1RC0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5058.

Module TM5059.
Definition tm := TM_from_str "1LB1RB_0LC---_1LD1RE_0RA0LD_1RF0RC_1RC1LF".
Definition tm' := TM_from_str "1LB1RB_1RC---_1RD1LC_1LF1RE_1RC0RD_0RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 5 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5059.

Module TM5060.
Definition tm := TM_from_str "1RB1LA_1LC1RF_1RA1RD_---1LE_0RB0LE_1RC0RB".
Definition tm' := TM_from_str "1LB0LA_1LC1RE_1RD1RF_1RB1LD_1RC0RB_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5060.

Module TM5061.
Definition tm := TM_from_str "1RB1LB_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1LB0LA_1LC1RD_0LD0LA_1RE0RB_1RF---_1RB1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5061.

Module TM5062.
Definition tm := TM_from_str "1RB---_1LC1RE_0LE0LD_0RB0LC_1RA0RF_0LD1RB".
Definition tm' := TM_from_str "1LB0LC_1LC1RD_0LD0LA_1RE0RF_1RB---_1LC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5062.

Module TM5063.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1RA0LD_0RB0LD_1RF0RB_1RC---".
Definition tm' := TM_from_str "1LB0LA_1LC1RE_1RD0LA_1RB1LD_1RF0RB_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5063.

Module TM5064.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1RA0LD_0RB0LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1LB0LA_1LC1RE_1LD0LA_1RB1LD_1RF0RB_1RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5064.

Module TM5065.
Definition tm := TM_from_str "1RB0RD_1LC0RE_0RD0LC_1LE1RA_1LF---_1RD1LF".
Definition tm' := TM_from_str "1LB0LA_1LC1RE_1LD---_1RB1LD_1RF0RB_1LA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 4 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5065.

Module TM5066.
Definition tm := TM_from_str "1LB1RD_0LC1LE_0RD0LD_1RA1RE_0RA0RF_---0LA".
Definition tm' := TM_from_str "1LB1RD_0LC1LE_0LD0LD_1RA1RE_0RA0RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 8 6 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5066.

Module TM5067.
Definition tm := TM_from_str "1LB0LB_1RC1RE_1LD1RB_0LA1LE_0RC0RF_---0LC".
Definition tm' := TM_from_str "1LB1RD_0LC1LE_0LD0LD_1RA1RE_0RA0RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 8 6 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5067.

Module TM5068.
Definition tm := TM_from_str "1LB1RF_1RC0LB_1LE1RD_1RC---_1RA1LE_1RE0RA".
Definition tm' := TM_from_str "1LB1RE_0LC0LB_1LD1RF_1RA1LD_1RD0RA_1RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 8 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5068.

Module TM5069.
Definition tm := TM_from_str "1LB1RD_0LC1LE_0RC0LD_1RA1RE_0RA0RF_---0LA".
Definition tm' := TM_from_str "1LB1RD_0LC1LE_1RC0LD_1RA1RE_0RA0RF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 9 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5069.

Module TM5070.
Definition tm := TM_from_str "1RB1LD_0RC1RE_1RD0RD_1LA1LE_0LA0LF_---0RA".
Definition tm' := TM_from_str "1RB1LE_0RC1RD_1LD0RE_0LA0LF_1LA1LD_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 10 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5070.

Module TM5071.
Definition tm := TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LA1LC_1LD0RE_---0LB".
Definition tm' := TM_from_str "1RB0RE_0RC1RB_0LD0RF_1LE0RD_1LA1LC_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 12 10 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5071.

Module TM5072.
Definition tm := TM_from_str "1RB0RC_1RC1LB_1LD1RA_0RE0LD_1LF1RF_0LC---".
Definition tm' := TM_from_str "1LB1RE_0RC0LB_1LE1RD_0LA---_1RF0RA_1RA1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 13 12 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5072.

Module TM5073.
Definition tm := TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LB---_0LE0RA".
Definition tm' := TM_from_str "1LB0LD_1LC---_1LD1RC_1RE1LA_1RC0RF_0RB0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 16 11 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5073.

Module TM5074.
Definition tm := TM_from_str "1RB0RD_1RC1RE_1RD1LC_1LB1RA_---1LF_0RD0LF".
Definition tm' := TM_from_str "1RB1RD_1RC1LB_1LA1RF_---1LE_1LC0LE_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 19 18 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5074.

Module TM5075.
Definition tm := TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1LC0LF_1RE0LF".
Definition tm' := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1LA1RF_1RA0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 19 18 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5075.

Module TM5076.
Definition tm := TM_from_str "1LB1RE_1RC0LB_0LE0RD_1RA---_1RD0RF_1LC1RA".
Definition tm' := TM_from_str "1RB---_1LC1RE_0LE0LD_1LB0LD_1RA0RF_1LC1RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 21 19 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5076.

Module TM5077.
Definition tm := TM_from_str "1RB1LD_1RC0LD_1LB0RF_---1LE_0LA0RF_1RD0LA".
Definition tm' := TM_from_str "1LB1LE_1LC---_1RD1LA_1RE0LA_0LC0RF_1RA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 26 24 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5077.

Module TM5078.
Definition tm := TM_from_str "1LB---_1LC0RE_1LD1LA_1RB0RF_0RD0RD_1RB0LA".
Definition tm' := TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_0RA0RA_0LE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 386 167 20 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5078.

Module TM5079.
Definition tm := TM_from_str "1LB1RD_0LC1LE_1RC0LD_1RA1RE_0RA0RF_---0LA".
Definition tm' := TM_from_str "1LB1RE_0LC1LD_1RD0LE_0RA0RF_1RA1RD_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 2 51 27 8 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5079.

Module TM5080.
Definition tm := TM_from_str "1RB1RE_1RC1LB_1LD1LE_1RF1LB_1RA0LC_---0RD".
Definition tm' := TM_from_str "1RB1LA_1LC1LD_1RE1LA_1RF0LB_---0RC_1RA1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 4126%N 4101%N. Qed.
End TM5080.

Module TM5081.
Definition tm := TM_from_str "1RB0LA_0RC1LA_1RD0RF_0RE0LD_1LE1RA_0RD---".
Definition tm' := TM_from_str "1RB0LA_0RC0LB_1RD0RF_0RE0LD_1LE1RA_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5081.

Module TM5082.
Definition tm := TM_from_str "1LB0LF_0LC1LA_1RD0RE_1RC---_1LB1RE_0LB0RF".
Definition tm' := TM_from_str "1LB1RA_0LC1LD_1RC0RA_1LB0LE_0LB0LF_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5082.

Module TM5083.
Definition tm := TM_from_str "1RB1RD_0RC1LC_0RD1RF_0RE0LE_1LE1LA_---1RB".
Definition tm' := TM_from_str "1RB1RD_0RC1RB_0RD0RE_1LB0LE_1LF1LA_1LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5083.

Module TM5084.
Definition tm := TM_from_str "1LB1RE_0LC1LD_1RA1LE_0RA0LB_1RA0LF_---1RD".
Definition tm' := TM_from_str "1LB1RE_0LC1LD_1RD1LE_0RA0LB_1RA0LF_---1RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5084.

Module TM5085.
Definition tm := TM_from_str "1RB0RA_1LC0RA_0LF0RD_0RD0LE_1LB---_1LA1LD".
Definition tm' := TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LA0LE_1LB0LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5085.

Module TM5086.
Definition tm := TM_from_str "1LB---_1RC0LD_1RD0RB_0LE0RD_1LB1LF_0RF0LA".
Definition tm' := TM_from_str "1LB1LF_1RC0LE_1RE0RD_1RC---_0LA0RE_1RB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5086.

Module TM5087.
Definition tm := TM_from_str "1RB---_0RC1LF_1RD0LD_1RE1RF_0LB0LD_1RA0LF".
Definition tm' := TM_from_str "1RB---_0RC1LF_1RD0LE_1RE1RF_1LF0LD_1RA0LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5087.

Module TM5088.
Definition tm := TM_from_str "1LB0LB_0LC0LF_1RD1LD_1RE1LA_---0RF_1LB0RF".
Definition tm' := TM_from_str "1LB0LB_0LC0LF_1RD1LE_0RC---_1RF1LA_1LB0RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5088.

Module TM5089.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA---_0LE1LF_1RF0LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LE_0LC0RD_1RA---_0LE1LF_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5089.

Module TM5090.
Definition tm := TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA---_1LA1LF_1RF0LA".
Definition tm' := TM_from_str "1LB1RB_1RC0LE_0LC0RD_1RA---_1LA1LF_1RE0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5090.

Module TM5091.
Definition tm := TM_from_str "1RB0LC_1RC0RF_0LD0RC_1LA1LE_1RA0LF_1RB---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD0RC_1LA1LE_1RA1LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5091.

Module TM5092.
Definition tm := TM_from_str "1LB1RD_1LC---_1RA1LE_1RE0RA_0LC1LF_1RA0LD".
Definition tm' := TM_from_str "1LB1RD_1LC---_1RA1LE_1LE0RA_0LC1LF_1RA0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5092.

Module TM5093.
Definition tm := TM_from_str "1LB1LF_0RC1RC_1LD1RB_1LE0LD_---0RA_0LA1RB".
Definition tm' := TM_from_str "1LB1LF_0RC1RC_1LD1RB_1LE0LD_---0RA_0LA1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5093.

Module TM5094.
Definition tm := TM_from_str "1RB0LD_0RC0LE_1RD1RE_1LA0LD_0LE0RF_1RA---".
Definition tm' := TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0LC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5094.

Module TM5095.
Definition tm := TM_from_str "1RB0RF_0RC1LE_0RD---_1LA0LD_0LA0LE_1RF0RB".
Definition tm' := TM_from_str "1RB0RF_0RC0LC_1RD---_1LE0LB_0LA0LE_1RF0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5095.

Module TM5096.
Definition tm := TM_from_str "1RB1LC_1LC0RD_1RD1RC_1LE0RB_0LE0LF_---0LA".
Definition tm' := TM_from_str "1RB1RC_1LC0RD_1RD1RC_1LE0RB_0LE0LF_---0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5096.

Module TM5097.
Definition tm := TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RA0LE_0LE0RF_1RC---".
Definition tm' := TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_0LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5097.

Module TM5098.
Definition tm := TM_from_str "1LB1RA_0LC0LE_1RD0RA_1LD1RC_1LD0LF_---1LC".
Definition tm' := TM_from_str "1LB1RA_0LC0LE_1RD0RA_0RA1RC_1LD0LF_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5098.

Module TM5099.
Definition tm := TM_from_str "1RB0LA_1LC1RD_0RB0LC_1LA1RE_1LF0RD_---1LE".
Definition tm' := TM_from_str "1LB1RC_0RA0LB_1LD1RE_1RA0LD_1LF0RC_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 4872%N 4978%N. Qed.
End TM5099.

Module TM5100.
Definition tm := TM_from_str "1LB1LC_0RA1LA_1RD1LF_---1RE_1LB0RC_0LB0LE".
Definition tm' := TM_from_str "1LB1LB_1RC1LF_---1RD_1LE0RB_0RA1LA_0LE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5100.

Module TM5101.
Definition tm := TM_from_str "1RB0RC_0LA0RE_1RD---_1LE0LF_1RF0LD_1RB1RA".
Definition tm' := TM_from_str "1RB0RC_0LA0RE_1RD---_1LE0LF_1RF0LD_0LF1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5101.

Module TM5102.
Definition tm := TM_from_str "1LB1RC_1RA1LD_1LB0RE_---1LE_1RA1LF_0LB0LC".
Definition tm' := TM_from_str "1LB0RD_0LC1LC_0RD1LD_1RE1LF_---1RA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5102.

Module TM5103.
Definition tm := TM_from_str "1LB1RC_1RA1LD_1LB0RE_---1LE_1RA1LF_0LB0LC".
Definition tm' := TM_from_str "1LB0RE_1LC1LC_1RD1LE_0LB0LA_1RF1LD_---1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5103.

Module TM5104.
Definition tm := TM_from_str "1LB0RD_0RB1LC_0RC1LD_1RE1LF_---1RA_0LB0LA".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_---1RD_1LE0RB_0RB1LA_0LE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5104.

Module TM5105.
Definition tm := TM_from_str "1LB1RE_0RC1LC_---1LD_1RA1LF_1LB0RD_0LB0LE".
Definition tm' := TM_from_str "1LB1LE_1RC1LA_---1RD_1LB0RE_1RC1LF_0LB0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5105.

Module TM5106.
Definition tm := TM_from_str "1LB1RE_0RC1LC_---1LD_1RA1LF_1LB0RD_0LB0LE".
Definition tm' := TM_from_str "1LB0RE_1RC1LF_---1RD_1LE0RB_1RC1LA_0LE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5106.

Module TM5107.
Definition tm := TM_from_str "1LB1RE_0RC1LC_---1LD_1RA1LF_1LB0RD_0LB0LE".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_---1RA_0LA1LE_1RC1LF_0LB0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5107.

Module TM5108.
Definition tm := TM_from_str "1LB1RE_0RC1LC_---1LD_1RA1LF_1LB0RD_0LB0LE".
Definition tm' := TM_from_str "1LB0RE_1RC1LD_---1RA_0LB1LE_1RC1LF_0RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5108.

Module TM5109.
Definition tm := TM_from_str "1LB0RC_0RC1LE_1RF1LD_0RB0LA_0LB1LC_---1RA".
Definition tm' := TM_from_str "1LB0RD_0RB1LC_0RC1LD_1RE1LF_---1RA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5109.

Module TM5110.
Definition tm := TM_from_str "1LB1LC_0RC1LA_1RE1LD_0LB0LF_---1RF_1LB0RC".
Definition tm' := TM_from_str "1LB0RD_0RB1LC_0RC1LD_1RE1LF_---1RA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5110.

Module TM5111.
Definition tm := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LB0RB_---1RA_0LA1LC".
Definition tm' := TM_from_str "1LB0RD_0RB1LC_0RC1LD_1RE1LF_---1RA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5111.

Module TM5112.
Definition tm := TM_from_str "1LB0RC_0RC1LF_1RE1LD_0LB0LA_---1RA_---1LC".
Definition tm' := TM_from_str "1LB0RD_0RB1LC_0RC1LD_1RE1LF_---1RA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5112.

Module TM5113.
Definition tm := TM_from_str "1LB0LB_0RC0LE_1RD1RC_0RE0RF_1LA1LE_---0RA".
Definition tm' := TM_from_str "1LB1RD_0RC0LE_1RD1RC_0RE0RF_1LA1LE_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5113.

Module TM5114.
Definition tm := TM_from_str "1RB1RA_0RC0RF_1LD1LC_1LE1RB_0RA0LC_---0RD".
Definition tm' := TM_from_str "1RB1RA_0RC0RF_1LD1LC_1LE0LE_0RA0LC_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5114.

Module TM5115.
Definition tm := TM_from_str "1LB1LD_0LC0LF_0RD1LA_1RE1LB_---1RF_1LC0RD".
Definition tm' := TM_from_str "1LB0RD_0RB1LC_0RC1LD_1RE1LF_---1RA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5115.

Module TM5116.
Definition tm := TM_from_str "1RB1LD_0RC1RF_1LC0LA_1LB0LE_0RB1LE_---0RD".
Definition tm' := TM_from_str "1RB1LD_0RC1RF_1LC0LA_0RD0LE_0RB1LE_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5116.

Module TM5117.
Definition tm := TM_from_str "1LB0RE_0LC1LD_1RA1RC_1RC0LB_0RF0RD_---1RD".
Definition tm' := TM_from_str "1LB0RF_0LC1LD_1RA0LE_1RC0LB_---1RD_0RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5117.

Module TM5118.
Definition tm := TM_from_str "1LB1LA_1RC0LE_0RA1RD_1LA0RC_0LF0LD_---1LD".
Definition tm' := TM_from_str "1LB0RE_1RC0LF_0RA1RD_1LA0RC_---1LD_0LE0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5118.

Module TM5119.
Definition tm := TM_from_str "1LB---_1RC1LD_1RD0RC_0LE1RC_0LA0LF_1RA0LB".
Definition tm' := TM_from_str "1LB---_1RC1LD_1RD0RC_0LE1RC_1LA0LF_1RA0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5119.

Module TM5120.
Definition tm := TM_from_str "1RB0LD_1RC0RF_1LD---_0LB1LE_1LA1LF_1RA1RD".
Definition tm' := TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LE_1RA1RF_0LB1LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5120.

Module TM5121.
Definition tm := TM_from_str "1LB0RF_1LC1LD_0RD0LA_1LC0LE_1LF---_1RA0RB".
Definition tm' := TM_from_str "1LB0RF_0RB1LC_1LD0LE_0RC0LA_1LF---_1RA0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5121.

Module TM5122.
Definition tm := TM_from_str "1LB0LD_0LC1LF_1RD0LA_0RE0LE_1LF0RC_1LA---".
Definition tm' := TM_from_str "1LB1LF_0LC1LF_1RD0LA_0RE0LE_1LF0RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5122.

Module TM5123.
Definition tm := TM_from_str "1LB1LE_0LC1LF_1RD0LA_0RE0LE_1LA0RC_1LA---".
Definition tm' := TM_from_str "1LB1LF_0LC1LF_1RD0LA_0RE0LE_1LF0RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5123.

Module TM5124.
Definition tm := TM_from_str "1LB0LA_1RC1LC_1LA1RD_0RE0RC_1RB0RF_---0RB".
Definition tm' := TM_from_str "1LB0LA_1RC1LC_1LA1RD_0RE0RC_1RB1RF_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5124.

Module TM5125.
Definition tm := TM_from_str "1LB1LA_1RC0LC_1LF1RD_0RE1RB_1RA1RD_---1LA".
Definition tm' := TM_from_str "1LB1LA_1RC0LE_1RA1RD_0RC1RB_1LF1RD_---1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5125.

Module TM5126.
Definition tm := TM_from_str "1RB0RE_1LC0RA_1LD0LD_1LA0LB_1RF0LC_---1RA".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_---0LD_1LA0LB_1RF0LF_1LD1RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5126.

Module TM5127.
Definition tm := TM_from_str "1LB1RA_1RC1LE_0RE0RD_0LB0RC_1LF0LB_1LA---".
Definition tm' := TM_from_str "1RB0RA_1LC0RC_1LE0LD_1RA1LC_1LF---_1LD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5127.

Module TM5128.
Definition tm := TM_from_str "1LB0LE_1RC---_1RD1LC_1LF1RE_1RB0RD_1LA0LF".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_0LF0LD_1LE0LC_1RA---_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5128.

Module TM5129.
Definition tm := TM_from_str "1RB1RA_1RC0RC_0LD0RA_1LE1LD_0LA0LF_---0LB".
Definition tm' := TM_from_str "1RB1RA_1RC1LE_0LD0RA_1LE1LD_0LA0LF_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5129.

Module TM5130.
Definition tm := TM_from_str "1RB1LE_1RC0RB_0LD0RE_1LA1RD_1LF0LA_1LD---".
Definition tm' := TM_from_str "1RB0RA_1LC0RC_1LE0LD_1RA1LC_1LF---_1LD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5130.

Module TM5131.
Definition tm := TM_from_str "1LB1RD_1LC0LB_1RA1LA_0RE0RA_1RC0RF_---0RC".
Definition tm' := TM_from_str "1LB1RD_1LC0LB_1RA1LA_0RE0RA_1RC1RF_---0LD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5131.

Module TM5132.
Definition tm := TM_from_str "1RB1LD_1RC0RB_0LA0RD_1LE0LA_1LF---_1LA1RF".
Definition tm' := TM_from_str "1RB0RA_1LC0RC_1LE0LD_1RA1LC_1LF---_1LD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5132.

Module TM5133.
Definition tm := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0LA---_1RE0LF_1RF0LC".
Definition tm' := TM_from_str "1LB1LA_0RC1LE_1LD1RB_0RB---_0LA0LF_1RF0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5133.

Module TM5134.
Definition tm := TM_from_str "1LB1LA_0RC1LD_1LD1RB_0LA0LE_1RE0LF_---1RB".
Definition tm' := TM_from_str "1LB1LA_0RC1LD_1LD1RB_0LE0LF_---1LA_1RF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5134.

Module TM5135.
Definition tm := TM_from_str "1RB1LE_1LC1RE_0LA1LD_0RB0LC_1RB0LF_---1RD".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD1RE_0LA1LB_1RC0LF_---0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5135.

Module TM5136.
Definition tm := TM_from_str "1RB---_1RC1RD_1LD1RF_0LE0LD_1RE0RC_1RA0RC".
Definition tm' := TM_from_str "1RB---_1RC1RD_1LD1RF_1LE0LD_1RC1LE_1RA0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5136.

Module TM5137.
Definition tm := TM_from_str "1RB0LA_1RC1LD_1LB0RE_1LB0LB_0RF0RA_---0RD".
Definition tm' := TM_from_str "1RB0LA_1RC1LE_1LD0RF_---1LE_1LB0LB_0RD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5137.

Module TM5138.
Definition tm := TM_from_str "1RB1LA_1LC1RE_0LE0LD_0RB0LD_1RF0RB_1RA---".
Definition tm' := TM_from_str "1LB0LA_1LC1RD_0LD0LA_1RE0RB_1RF---_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 4 3 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5138.

Module TM5139.
Definition tm := TM_from_str "1RB1LF_1RC0RB_0RD0RF_1LE---_1LA1RE_1LD0LA".
Definition tm' := TM_from_str "1LB1RA_1RC1LF_0RF0RD_1RE0RC_1LA---_1LE0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 6 4 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5139.

Module TM5140.
Definition tm := TM_from_str "1LB1RA_0RC0LB_1LA1RD_1RB0RE_1LA0RF_---1RE".
Definition tm' := TM_from_str "1LB1RA_1LC0LB_0RD0RB_0RE1RD_1LA0RF_---1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 10 9 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5140.

Module TM5141.
Definition tm := TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RE0LE_1RF0RB_1RA---".
Definition tm' := TM_from_str "1RB1LA_1LC1RF_0LF0LD_1LE0LC_1RA---_1RE0RB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 12 8 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5141.

Module TM5142.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_0LF0LF_1RA0RC".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_0LE0LD_0LB0LC_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 11 10 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5142.

Module TM5143.
Definition tm := TM_from_str "1RB---_1RC1LB_1LD1RF_1LE0LD_1RF0LF_1RA0RC".
Definition tm' := TM_from_str "1RB1LA_1LC1RE_0LE0LD_1LB0LC_1RF0RB_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 16 15 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5143.

Module TM5144.
Definition tm := TM_from_str "1RB---_1RC0RC_1LD1LE_1RE0LC_1RF0RD_1LE1RA".
Definition tm' := TM_from_str "1LB1RC_1RA0RF_1RD---_1RE0RE_1LF1LB_1RB0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFBA") 5457%N 5489%N. Qed.
End TM5144.

Module TM5145.
Definition tm := TM_from_str "1RB1RE_1LC1LE_0RD0LB_0RA1RD_1LF0RC_---1LC".
Definition tm' := TM_from_str "1LB1LE_0RC0LA_0RD1RC_1RA1RE_1LF0RB_---1LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 6757%N 4669%N. Qed.
End TM5145.

Module TM5146.
Definition tm := TM_from_str "1RB1RE_1RC0RF_0LD---_1LE0LE_1RF1LD_1RA0LB".
Definition tm' := TM_from_str "1RB0LC_1RC1RF_1RD0RA_0LE---_1LF0LF_1RA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDEFA") 10879%N 3416%N. Qed.
End TM5146.

Module TM5147.
Definition tm := TM_from_str "1LB1LE_1RC0LD_1RD0RB_0LA0RD_1RB0LF_0RD---".
Definition tm' := TM_from_str "1LB1LE_1RC0LD_1RD0RB_0LA1LB_1RB1LF_0RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5147.

Module TM5148.
Definition tm := TM_from_str "1LB0LF_1LC---_0RD1RD_1LA1RE_1RD0RC_0LD1LE".
Definition tm' := TM_from_str "1LB0LF_1RC---_1RE0RD_0RE1RE_1LA1RC_0LE1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5148.

Module TM5149.
Definition tm := TM_from_str "1LB1RC_0RA0LD_1LD0RF_1LE0LD_1LB0LC_1RE---".
Definition tm' := TM_from_str "1RB1RE_1LC0LF_0RA0LD_1LB0LD_---0RA_1LD0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5149.

Module TM5150.
Definition tm := TM_from_str "1RB1LB_1LC1RB_0RA0LD_1RE1LD_1RA0RF_---0RC".
Definition tm' := TM_from_str "1RB1RB_1LC1RB_1LC0LD_1RE1LD_1RA0RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 1 1 1 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5150.

Module TM5151.
Definition tm := TM_from_str "1RB0LC_1RC0RA_0LD0RC_1LA1LE_1RA1LF_0RD---".
Definition tm' := TM_from_str "1RB0LC_1RC0RA_0LD1LA_1LA1LE_0RE1LF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 2 2 2 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5151.

Module TM5152.
Definition tm := TM_from_str "1LB0LE_1RC0LA_0RD1RB_1LD1RE_1LF0RB_---1LC".
Definition tm' := TM_from_str "1LB0LE_1RC0LA_0RD1RB_1LE1RE_1LF0RB_---1LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 4 4 4 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5152.

Module TM5153.
Definition tm := TM_from_str "1LB---_1LC0LE_1RD1RE_1RA0RD_1RF1LB_0RC1RF".
Definition tm' := TM_from_str "1LB0LE_1RC1RE_1RA0RD_1RC---_1RF1LA_0RB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 16 16 8 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5153.

Module TM5154.
Definition tm := TM_from_str "1RB0RE_1RC0RA_0LD0RB_0LF1LE_1LC0LF_1LA---".
Definition tm' := TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RF_1RA0RC_0RF0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 1 0 0 false). Qed.
End TM5154.

Module TM5155.
Definition tm := TM_from_str "1LB1LF_0RC---_0RC1RD_1RE0RC_1LA0LC_0LE0LA".
Definition tm' := TM_from_str "1LB1LE_0RB1RC_1RD0RF_1LA0LB_0LD0LA_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5155.

Module TM5156.
Definition tm := TM_from_str "1LB0LA_0RC0RE_---0RD_1LE1RC_1LA1RF_0LF1RD".
Definition tm' := TM_from_str "1LB0LA_0RC0RF_1RF1RD_1LE0RE_---1LA_1RF1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5156.

Module TM5157.
Definition tm := TM_from_str "1LB1RE_0LC0RC_1RD0LA_0RA1RF_0RC0RE_1RB---".
Definition tm' := TM_from_str "1LB1RE_0LC0RC_1RD0LA_0RA1RF_0RC0RE_0RC---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5157.

Module TM5158.
Definition tm := TM_from_str "1LB---_1RC1LF_0RE0LD_0LB1RC_1LD0RD_0LC1LA".
Definition tm' := TM_from_str "1LB---_1RC1LF_0RE0LD_0LB0RD_1LD0RD_0LC1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5158.

Module TM5159.
Definition tm := TM_from_str "1LB---_1LC0RE_1LD1LA_1RB0RF_0RD0RD_1RB0LA".
Definition tm' := TM_from_str "1LB---_1LC0RE_1LD1LA_1RB0RF_0RF0RD_1RB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5159.

Module TM5160.
Definition tm := TM_from_str "1LB0RD_1LC1LC_0RA1LD_1RF1LE_0LB0LA_---1RA".
Definition tm' := TM_from_str "1LB0RD_0LC1LC_0RC1LD_1RE1LF_---1RA_0LB0LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5160.

Module TM5161.
Definition tm := TM_from_str "1LB1RA_0RC0RC_0RA1RD_1LE0RC_1LC0LF_1LE---".
Definition tm' := TM_from_str "1RB1RF_1LC0RE_1LE0LD_1LC---_0RA0LE_1LB1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5161.

Module TM5162.
Definition tm := TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0LB_0RC0LD".
Definition tm' := TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5162.

Module TM5163.
Definition tm := TM_from_str "1LB1LF_1RC1LB_0LE1RD_1RB0RC_1RA1LA_---0LC".
Definition tm' := TM_from_str "1LB1LF_1RC0RE_0LE1RD_1RB0RC_1RA1LA_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5163.

Module TM5164.
Definition tm := TM_from_str "1LB---_1LC0LB_0RD1RC_0LA1RE_0LF1RF_0RA0RC".
Definition tm' := TM_from_str "1LB---_1LC0LB_0RD1LE_0LA0RC_1RE1RF_0RA1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5164.

Module TM5165.
Definition tm := TM_from_str "1LB0LF_1RC0LE_1RA1RD_1RB---_0LA0LA_0RE0RD".
Definition tm' := TM_from_str "1LB0LF_1RC0LE_1RA1RD_1RB---_1LF0LA_0RE0RD".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5165.

Module TM5166.
Definition tm := TM_from_str "1RB1LC_1LC0RD_1RE1RB_0RB1RF_0LA1LE_---0RC".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1RE1RB_0RB1RF_0LA1LE_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5166.

Module TM5167.
Definition tm := TM_from_str "1RB---_1RC0RA_0LD1LE_1RE1LD_1RF0LC_0LE0RA".
Definition tm' := TM_from_str "1RB0LC_1RC0RF_0LD0RC_1LA1LE_1RA1LE_1RB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5167.

Module TM5168.
Definition tm := TM_from_str "1LB0LF_1RC0RF_0LD0RC_1RB1LE_---0LA_0RD1LA".
Definition tm' := TM_from_str "1RB0RF_0LC0RB_1RA1LD_0LC0LE_1LA0LF_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 10 9 4 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5168.

Module TM5169.
Definition tm := TM_from_str "1LB1RC_1LC1RA_1LD1RE_1LE0LB_0RF1LF_---0RA".
Definition tm' := TM_from_str "1LB1RC_1LC0LF_0RD0LD_---0RE_1RA0LB_1LA1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 22 21 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5169.

Module TM5170.
Definition tm := TM_from_str "1RB1LB_1RC0LD_0RD1RF_1RE0LA_0LA0RB_1LB---".
Definition tm' := TM_from_str "1RB0LC_0RC1RF_1RD0LE_0LE0RA_1RA1LA_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 10023%N 9522%N. Qed.
End TM5170.

Module TM5171.
Definition tm := TM_from_str "1RB0LE_1RC0LB_1RD---_1RE0RF_1LA0RD_1RA1RF".
Definition tm' := TM_from_str "1RB0RF_1LC0RA_1RD0LB_1RE0LD_1RA---_1RC1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEABF") 14695%N 17546%N. Qed.
End TM5171.

Module TM5172.
Definition tm := TM_from_str "1RB0LA_1RC0RC_1LD0RA_1LA0LE_---0LF_1LA0LB".
Definition tm' := TM_from_str "1LB0LE_1RC0LB_1RD0RD_1LA0RB_---0LF_1LB0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCDAEF") 32291%N 28487%N. Qed.
End TM5172.

Module TM5173.
Definition tm := TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RB1RE_0RF0RA_---0RC".
Definition tm' := TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC1RE_0RF0RB_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 49184%N 56410%N. Qed.
End TM5173.

Module TM5174.
Definition tm := TM_from_str "1RB0LE_0RC0LC_1LD0RA_1LE---_1LF1LC_0LA0LB".
Definition tm' := TM_from_str "1LB1LE_0LC0LD_1RD0LA_0RE0LE_1LF0RC_1LA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 96643%N 111680%N. Qed.
End TM5174.

Module TM5175.
Definition tm := TM_from_str "1RB0LA_0RC1RE_1LD0RA_0LE1LC_1RF0LC_0RA---".
Definition tm' := TM_from_str "1RB0LE_0RC---_1RD0LC_0RE1RA_1LF0RC_0LA1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "CDEFAB") 145118%N 145334%N. Qed.
End TM5175.

Module TM5176.
Definition tm := TM_from_str "1RB0LA_1RC0RE_0RD1LC_1LD1LA_---0RF_1RA1RF".
Definition tm' := TM_from_str "1RB0RE_0RC1LB_1LC1LD_1RA0LD_---0RF_1RD1RF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DABCEF") 93798%N 210665%N. Qed.
End TM5176.

Module TM5177.
Definition tm := TM_from_str "1RB0RC_1LC1LD_1RD0LC_0LB0RE_0RF1RA_---0RA".
Definition tm' := TM_from_str "1RB0LA_0LC0RD_1LA1LB_0RE1RF_---0RF_1RC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FCABDE") 151047%N 173089%N. Qed.
End TM5177.

Module TM5178.
Definition tm := TM_from_str "1RB1RF_1RC0LC_1LD0RA_1RB1LE_1LB0LB_---0RD".
Definition tm' := TM_from_str "1RB0LB_1LC0RE_1RA1LD_1LA0LA_1RA1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 184651%N 177197%N. Qed.
End TM5178.

Module TM5179.
Definition tm := TM_from_str "1RB0LE_1RC---_1RD0LA_1RE1RB_1LC0LF_1LC0RB".
Definition tm' := TM_from_str "1LB0RD_1RC0LF_1RE1RD_1RB---_1LB0LA_1RD0LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FDBCEA") 193663%N 169490%N. Qed.
End TM5179.

Module TM5180.
Definition tm := TM_from_str "1RB1RF_1RC0LC_1LD0RA_1LA1LE_1LB0LB_---0RD".
Definition tm' := TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0LA_1RA1RF_---0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "EABCDF") 207999%N 199597%N. Qed.
End TM5180.

Module TM5181.
Definition tm := TM_from_str "1RB---_1RC0RA_0RD0LF_1LD1RE_0RB0LF_1LC0LF".
Definition tm' := TM_from_str "1RB0RF_0RC0LE_1LC1RD_0RA0LE_1LB0LE_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "FABCDE") 247326%N 247320%N. Qed.
End TM5181.

Module TM5182.
Definition tm := TM_from_str "1LB0RF_1LC1RF_1LD1RE_1LE0LB_0RC0LA_1RC---".
Definition tm' := TM_from_str "1LB1RC_1LC1RA_1LD1RE_1LE0LB_0RF1LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 3 1 0 0 false). Qed.
End TM5182.

Module TM5183.
Definition tm := TM_from_str "1LB1RA_1LC0LF_1LD1LD_1RE1LD_1RE0RA_---0LE".
Definition tm' := TM_from_str "1LB0LF_0LC1LE_1RC0RD_1LA1RD_1RC1LE_---0LC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 28 25 6 (NG 0 1000 1000 3 0 0 0 false). Qed.
End TM5183.

Module TM5184.
Definition tm := TM_from_str "1LB0RF_1LC1RF_1LD1RE_1LE0LB_0RC0LA_1RC---".
Definition tm' := TM_from_str "1LB1RC_1LC1RA_1LD1RE_1LE0LB_0RC1LF_---0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 3 1 0 0 false). Qed.
End TM5184.

Module TM5185.
Definition tm := TM_from_str "1RB1RA_0LC1RE_1RD1LB_0RA---_1RC0RF_1LF0RC".
Definition tm' := TM_from_str "1RB1RA_0LC1RE_1RD1LB_0RA---_1RE0RF_1LF0RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 3 0 0 0 (NG 0 1000 1000 3 1 0 0 false). Qed.
End TM5185.

Module TM5186.
Definition tm := TM_from_str "1LB1RC_1LC0LF_0RD0LD_---0RE_1RA0LB_1LA1RE".
Definition tm' := TM_from_str "1LB0LF_0RC0LD_1LA1RB_1LE0RE_1RC---_1LC1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 4 2 2 (NG 0 1000 1000 3 1 0 0 false). Qed.
End TM5186.

Module TM5187.
Definition tm := TM_from_str "1RB1LC_0RC0RE_1LD1RC_0LA0RB_0LF0LA_1LE---".
Definition tm' := TM_from_str "1RB1LC_0RC0RE_1LD1RC_0LA0RB_1LF0LA_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5187.

Module TM5188.
Definition tm := TM_from_str "1LB1RA_0LC0RD_1RD1LA_0RA0RE_0LF0LC_1LE---".
Definition tm' := TM_from_str "1LB1RA_0LC0RD_1RD1LA_0RA0RE_1LF0LC_0LE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5188.

Module TM5189.
Definition tm := TM_from_str "1RB0LC_1LC1RF_1RD1LC_1RA0RE_1LA1RE_---0RC".
Definition tm' := TM_from_str "1RB0LE_1LC1RF_1RA0RD_1LA1RD_1RC1LE_---0RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 0 0 0 (NG 0 1000 1000 1 0 0 0 false). Qed.
End TM5189.

Module TM5190.
Definition tm := TM_from_str "1LB1LF_0RC1LE_0RD1RC_1LA1RB_1RA0LA_---0LB".
Definition tm' := TM_from_str "1LB---_0RC1LE_0RD1RC_1LA1RF_0LB0LA_0RC1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 2 2 2 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5190.

Module TM5191.
Definition tm := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0LE_0RC0LF_1LB---".
Definition tm' := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0LE_0RC0LF_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 1 1 1 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5191.

Module TM5192.
Definition tm := TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RE1LF_0LB1LE_0RA---".
Definition tm' := TM_from_str "1RB1LF_0LC0RD_1RD1LA_1LE0RA_0LB1RD_0RD---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5192.

Module TM5193.
Definition tm := TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LE1RF_0RA1RE_0LC---".
Definition tm' := TM_from_str "1LB1RD_1RC0LD_0RE1LB_1LE1RF_0RA0LB_0LB---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 13 12 6 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5193.

Module TM5194.
Definition tm := TM_from_str "1LB0LF_0RC0LD_1LA1RB_1LE0RE_1RC---_1LC1RE".
Definition tm' := TM_from_str "1LB0LF_0RC0LD_1LA1RB_0LE0RE_1RC---_1LC1RE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 57 37 10 (NG 0 1000 1000 3 1 0 0 false). Qed.
End TM5194.

Module TM5195.
Definition tm := TM_from_str "1LB0RD_0LC0RA_1LD1LA_1RE1LF_---0RC_1RB1LF".
Definition tm' := TM_from_str "1LB0RD_0LC0RA_1LD1LA_0RE1LF_---1RC_1RB1LF".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 0 0 0 (NG 0 1000 1000 3 0 0 0 false). Qed.
End TM5195.

Module TM5196.
Definition tm := TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE1LB_1LA0LD_1RE---".
Definition tm' := TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE0RF_1LA0LD_1RE---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 5 0 0 0 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5196.

Module TM5197.
Definition tm := TM_from_str "1LB---_1LC0LF_1RC0RD_1LD0RE_1LD1RB_1LB1LA".
Definition tm' := TM_from_str "1LB---_1LC0LF_1RC0RD_1LE0RE_1LD1RB_1LB1LA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 1 1 1 (NG 0 1000 1000 3 0 0 0 false). Qed.
End TM5197.

Module TM5198.
Definition tm := TM_from_str "1RB0RE_1LB0LC_1RD0LD_1RC1LA_1RA1RF_1RA---".
Definition tm' := TM_from_str "1RB0RE_1LB0LC_1RC0LD_1RC1LA_1RA1RF_1RA---".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 4 0 0 0 (NG 0 1000 1000 3 0 0 0 false). Qed.
End TM5198.

Module TM5199.
Definition tm := TM_from_str "1LB0RC_1RC0LE_1RE1LD_0LB1RA_1LF1RE_---0LC".
Definition tm' := TM_from_str "1RB0LE_0LC1LC_0LA1RD_1RE0RD_1LF1RE_---0LB".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. solve_two 7 28 24 10 (NG 0 1000 1000 1 1 0 0 true). Qed.
End TM5199.

Module TM5200.
Definition tm := TM_from_str "1RB0RE_1RC---_0LD1RA_0LA1LD_1LF0RF_1LC0RE".
Definition tm' := TM_from_str "1LB0RF_0LC1RD_0LD1LC_1RE0RF_1RB---_1LA0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "DEBCFA") 340555%N 335295%N. Qed.
End TM5200.

Module TM5201.
Definition tm := TM_from_str "1RB0LF_1RC1RA_1LD0RD_0LB0LE_0RB1LD_---1LA".
Definition tm' := TM_from_str "1LB0RB_0LC0LD_1RA1RE_0RC1LB_1RC0LF_---1LE".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "ECABDF") 344428%N 289528%N. Qed.
End TM5201.

Module TM5202.
Definition tm := TM_from_str "1RB1LA_1RC0RD_1LA0RF_1LE1RD_1LE0LA_---1RB".
Definition tm' := TM_from_str "1LB0RF_1RC1LB_1RA0RD_1LE1RD_1LE0LB_---1RC".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. Eqv_v2.solve_eqv tm tm' (Eqv_v2.mp_from_str "BCADEF") 334561%N 462955%N. Qed.
End TM5202.
