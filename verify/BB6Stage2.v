From Coq Require Import List String.
From BusyCoq Require Import Individual62 S2Core S2Trees S2Cast Enumerate62Data.
Import ListNotations TNF62Data.
Local Open Scope string_scope.
Local Close Scope sym_scope.
From BusyCoq Require Import BB6Increment BB6Holdouts
  BB6Part00 BB6Part01 BB6Part02 BB6Part03 BB6Part04 BB6Part05 BB6Part06 BB6Part07.
From BusyCoq Require BB6Pair BB6Stream Bell14 Bell22 Bouncer64598 Enumerate62Full.
From BusyCoq Require Eqv_155 Eqv_BEC21 Fast162 M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB SuffixReturn.
From BusyCoq Require FibStackHalt OddReturns.

Local Infix "+++" := (@cover_append _ _) (at level 60, right associativity).

(* Compute the index from the goal, so removing one machine does not
   renumber references to any of the remaining holdouts. *)
Local Fixpoint index_of (s : string) (l : list string) :=
  match l with
  | [] => 0
  | t :: r => if String.eqb s t then 0 else S (index_of s r)
  end.

Local Ltac from_final H :=
  lazymatch goal with
  | |- Known ?m =>
    let n := eval vm_compute in (index_of (TM_to_str m) final_holdouts) in
    exact (pick_final n H eq_refl)
  end.

Theorem bb6_from_stage2 : IncrementDecided -> FinalCorrect.
Proof.
  intros D H. apply Enumerate62Full.TNF62Full.bb6_from_holdouts.
  rewrite <- Forall_map.
  refine (((((((part127 _ +++
    part126 _) +++
    (part125 _ _ +++
    part124 _ _ _ (one (pos FibStackHalt.TM2.halt) eq_refl))) +++
    ((part123 _ _ +++
    part122 _ _ _ _ _ _) +++
    (part121 _ (forever (neg Bell14.TM1.nonhalt)) _ +++
    part120))) +++
    (((part119 _ _ _ _ _ +++
    part118 _ _ _ _) +++
    (part117 +++
    part116 _ _)) +++
    ((part115 _ +++
    part114 _) +++
    (part113 +++
    part112 _ _)))) +++
    ((((part111 +++
    part110 _) +++
    (part109 _ _ +++
    part108 _)) +++
    ((part107 _ +++
    part106 D) +++
    (part105 (forever (neg Bell22.TM1.nonhalt)) _ _ _ +++
    part104 _ _ _))) +++
    (((part103 _ _ _ +++
    part102 (one (pos M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH.halt) eq_refl) _ (one (pass (@iff_sym _ _ Eqv_BEC21.BEC21.eqv) (root _)) eq_refl) _ _) +++
    (part101 _ _ _ _ +++
    part100 _ _)) +++
    ((part099 _ _ _ _ _ _ _ _ _ _ _ _ +++
    part098 _ _ _ _ _) +++
    (part097 +++
    part096 _ _ _ _ _))))) +++
    (((((part095 _ _ D _ +++
    part094 _ _ _ _ D) +++
    (part093 _ _ (forever (neg BB6Pair.M81504.nonhalt)) (one (pos M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.halt) eq_refl) _ _ _ _ _ _ +++
    part092 _ _)) +++
    ((part091 _ _ _ +++
    part090 _ _ _ _) +++
    (part089 _ _ +++
    part088 _ _ _ _))) +++
    (((part087 _ _ _ _ _ _ _ _ _ +++
    part086 _ _ _ _ _) +++
    (part085 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ +++
    part084 _ _ _ _ (one (pos M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.halt) eq_refl) _ _)) +++
    ((part083 _ _ _ _ +++
    part082 _) +++
    (part081 _ _ _ +++
    part080 _ _ _ _ _ _)))) +++
    ((((part079 (one (decided_at 5 D eq_refl) eq_refl) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ +++
    part078 _ _ _ _ _ _ _ (one (pos FibStackHalt.TM1.halt) eq_refl) _ _) +++
    (part077 _ _ _ +++
    part076 _ _ _ _ _ _ _)) +++
    ((part075 _ +++
    part074 _ _ _ _) +++
    (part073 +++
    part072 _ _))) +++
    (((part071 _ _ _ +++
    part070 _ _ _) +++
    (part069 _ +++
    part068 _ _)) +++
    ((part067 _ _ _ +++
    part066 _ _) +++
    (part065 _ _ +++
    part064)))))) +++
    ((((((part063 _ +++
    part062 _ _ _ _ _ _ _) +++
    (part061 _ _ _ _ _ _ _ _ _ +++
    part060 _ _ _ _ _ _ _ _ _ _ _ _)) +++
    ((part059 _ _ _ +++
    part058 _ _ _ _ _ _ _ _) +++
    (part057 _ _ _ _ _ _ _ _ _ +++
    part056 _ _ _ (one (pos M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.halt) eq_refl)))) +++
    (((part055 +++
    part054) +++
    (part053 _ _ +++
    part052 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) +++
    ((part051 _ _ _ _ _ _ _ _ _ +++
    part050 _ _ _ _ _ _ _) +++
    (part049 _ _ _ +++
    part048 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))) +++
    ((((part047 _ _ _ _ _ _ _ _ _ _ _ _ (forever (neg BB6Pair.M92364.nonhalt)) +++
    part046 _ _) +++
    (part045 _ _ +++
    part044 _ _ _ _ _ (forever (neg Bell14.TM2.nonhalt)))) +++
    ((part043 _ _ _ _ (one (pos FibStackHalt.TM2.halt) eq_refl) +++
    part042 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) +++
    (part041 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ +++
    part040 _ _ _ _))) +++
    (((part039 _ _ +++
    part038 _ _ _ _ _ _ _ _ (forever (neg OddReturns.nonhalt)) _ _) +++
    (part037 _ _ _ _ +++
    part036 _ _ (one (decided_at 3 D eq_refl) eq_refl) D _ _ _)) +++
    ((part035 _ _ _ _ _ _ _ _ _ _ _ _ D +++
    part034 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) +++
    (part033 _ +++
    part032 _ _))))) +++
    (((((part031 _ _ _ _ _ +++
    part030 _ _ _ _) +++
    (part029 _ _ _ _ +++
    part028 _ _ _ _ _ _)) +++
    ((part027 _ _ _ +++
    part026 _ _ _ _ _ _ _ (one (pos Fast162.halt) eq_refl) _) +++
    (part025 _ _ _ _ _ _ _ _ _ _ _ _ +++
    part024 _ (one (pass Eqv_155.Padding.eqv (root _)) eq_refl) _ _ _ _ _ _ _ _ _ _ _ _ (forever (neg BB6Stream.M106785.nonhalt)) _ _))) +++
    (((part023 _ _ _ +++
    part022 _) +++
    (part021 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ +++
    part020 _ _ _ _ _ _)) +++
    ((part019 _ _ _ _ _ _ _ _ +++
    part018 _ _ _ _ _ _ _ _) +++
    (part017 _ _ _ _ _ _ +++
    part016 _ _)))) +++
    ((((part015 _ _ +++
    part014 _ _ _ _ _ _) +++
    (part013 _ (one (decided_at 4 D eq_refl) eq_refl) _ _ _ _ _ _ _ _ _ _ +++
    part012 _ _)) +++
    ((part011 _ _ _ (one (pos M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.halt) eq_refl) _ _ _ _ _ +++
    part010 _ _ _ _) +++
    (part009 _ _ +++
    part008))) +++
    (((part007 +++
    part006 _ _ _) +++
    (part005 (forever (neg SuffixReturn.M151599.nonhalt)) _ _ (one (pos FibStackHalt.TM2.halt) eq_refl) _ +++
    part004 _)) +++
    ((part003 _ _ _ _ _ _ _ _ _ _ +++
    part002 _ _ _ (forever (neg Bouncer64598.M64598.nonhalt)) _ _ _ _ _) +++
    (part001 _ _ _ _ _ _ _ +++
    part000 _ _ (forever (neg Bell22.TM2.nonhalt))))))))).
  all: from_final H.
Qed.
