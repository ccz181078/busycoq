(* 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA never halts. *)

From Coq Require Import Bool List Lists.Streams PeanoNat NArith PArith Lia String.
From BusyCoq Require Import Individual62.
Import ListNotations.

Set Default Goal Selector "!".

Definition tm : TM := TM_from_str "1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA".
Arguments tm _ : simpl never.

Module Internal.

Close Scope sym_scope.
Open Scope list_scope.
Open Scope bool_scope.
Open Scope nat_scope.

Local Notation "'0inf'" := (@const Sym S0).

(* ========================================================================== *)
(* Section 1: Tape Helpers, Fast Execution Tactics, & Constructive Safety     *)
(* ========================================================================== *)

Lemma zero_cons_0inf : S0 >> 0inf = 0inf.
Proof.
  symmetry. apply const_unfold.
Qed.

Fixpoint repSym (b : Sym) (k : nat) (s : side) : side :=
  match k with
  | 0 => s
  | S k' => b >> repSym b k' s
  end.

Definition ptrans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->+ c2) (h2 : c2 -[ tm ]->+ c3) : c1 -[ tm ]->+ c3 :=
  progress_trans tm c1 c2 c3 h1 h2.

Definition ps_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->+ c2) (h2 : c2 -[ tm ]->* c3) : c1 -[ tm ]->+ c3 :=
  progress_evstep_trans tm c1 c2 c3 h1 h2.

Definition sp_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->* c2) (h2 : c2 -[ tm ]->+ c3) : c1 -[ tm ]->+ c3 :=
  evstep_progress_trans tm c1 c2 c3 h1 h2.

Definition s_trans {c1 c2 c3 : Q * tape}
    (h1 : c1 -[ tm ]->* c2) (h2 : c2 -[ tm ]->* c3) : c1 -[ tm ]->* c3 :=
  evstep_trans tm c1 c2 c3 h1 h2.

Definition p_to_s {c1 c2 : Q * tape}
    (h : c1 -[ tm ]->+ c2) : c1 -[ tm ]->* c2 :=
  progress_evstep tm c1 c2 h.

Ltac fast_simpl_tape :=
  try rewrite move_left_const;
  try rewrite move_right_const;
  cbn [move_left move_right Streams.hd Streams.tl Str_app].

Ltac fast_step :=
  (eapply evstep_step || eapply progress_step);
  [prove_step | fast_simpl_tape].

Ltac fast_finish :=
  (apply evstep_refl';
   cbn [Streams.hd Streams.tl];
   (reflexivity || (repeat rewrite <- const_unfold; reflexivity)))
  || finish_progress.

Ltac run_steps :=
  cbn [Str_app Streams.hd Streams.tl];
  eapply progress_intro;
  [prove_step | fast_simpl_tape];
  repeat (try solve [fast_finish]; fast_step).

Definition Safe (n : nat) (c : Q * tape) : Prop :=
  forall j, j <= n -> ~ halts_in tm c j.

Arguments Safe _ _ : simpl never.

Lemma Safe_of_stepPlus {n : nat} {c c' : Q * tape}
    (Hstep : c -[ tm ]->+ c')
    (Hnext : forall n', n' < n -> Safe n' c') :
  Safe n c.
Proof.
  intros j Hj Hhalt.
  destruct (progress_multistep tm c c' Hstep) as [k Hms].
  destruct (Nat.leb_spec (S k) j) as [Hle | Hgt].
  - assert (Hlt : j - S k < n) by lia.
    exact (Hnext (j - S k) Hlt (j - S k) (Nat.le_refl _)
      (preceeds_halt tm c c' (S k) j Hhalt Hms Hle)).
  - assert (Hgt' : S k > j) by lia.
    exact (exceeds_halt tm c c' (S k) j Hhalt Hgt' Hms).
Qed.

Lemma nonhalt_of_forall_safe (c_start : Q * tape)
    (Hinit : c0 -[ tm ]->* c_start)
    (Hsafe : forall n, Safe n c_start) :
  ~ halts tm c0.
Proof.
  apply (multistep_nonhalt tm c0 c_start Hinit).
  intros [n Hhalt].
  exact (Hsafe n n (Nat.le_refl n) Hhalt).
Qed.

Fixpoint iter_pos {X : Type} (p : positive) (f : X -> X) (x : X) : X :=
  match p with
  | xH => f x
  | xO q => iter_pos q f (iter_pos q f x)
  | xI q => f (iter_pos q f (iter_pos q f x))
  end.

Lemma iter_pos_none {X : Type} (f : option X -> option X) (Hnone : f None = None)
    (p : positive) :
  iter_pos p f None = None.
Proof.
  induction p as [q ih | q ih |]; cbn; [rewrite ih, ih; exact Hnone | rewrite ih, ih; reflexivity | exact Hnone].
Qed.

(* ========================================================================== *)
(* Section 2: Automaton States, AVL Monoid BTree, & Slim Macro Simulator      *)
(* ========================================================================== *)

Inductive Qs : Type := qs0 | qs1 | qs2 | qs3 | qs4 | qs5 | qs6 | qs7.
Inductive QsOpt : Type := os0 | os1 | os2 | os3 | os4 | os5 | os6 | os7 | odead.

Definition Qs_toOpt (q : Qs) : QsOpt :=
  match q with
  | qs0 => os0 | qs1 => os1 | qs2 => os2 | qs3 => os3
  | qs4 => os4 | qs5 => os5 | qs6 => os6 | qs7 => os7
  end.

Definition QsOpt_toQsOr (q : QsOpt) : Qs :=
  match q with
  | os0 => qs0 | os1 => qs1 | os2 => qs2 | os3 => qs3
  | os4 => qs4 | os5 => qs5 | os6 => qs6 | os7 => qs7 | odead => qs0
  end.

Definition QsOpt_isLive (q : QsOpt) : bool :=
  match q with odead => false | _ => true end.

Definition QsOpt_isS0 (q : QsOpt) : bool :=
  match q with os0 => true | _ => false end.

Inductive Qa : Type := qa0 | qa1 | qa2 | qa3.
Inductive QaOpt : Type := oa0 | oa1 | oa2 | oa3 | oadead.

Definition Qa_toOpt (q : Qa) : QaOpt :=
  match q with qa0 => oa0 | qa1 => oa1 | qa2 => oa2 | qa3 => oa3 end.

Definition QaOpt_toQaOr (q : QaOpt) : Qa :=
  match q with oa0 => qa0 | oa1 => qa1 | oa2 => qa2 | oa3 => qa3 | oadead => qa0 end.

Definition QaOpt_isLive (q : QaOpt) : bool :=
  match q with oadead => false | _ => true end.

Definition QaOpt_isA0 (q : QaOpt) : bool :=
  match q with oa0 => true | _ => false end.

Inductive BTree : Type :=
  | leaf (b : bool)
  | node (h : nat)
         (q0 q1 q2 q3 q4 q5 q6 q7 : QsOpt)
         (p0 p1 p2 p3 : QaOpt)
         (l r : BTree).

Definition BTree_h (t : BTree) : nat :=
  match t with
  | leaf _ => 1
  | node h _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h
  end.

Definition sQAt (t : BTree) (q : QsOpt) : QsOpt :=
  match t with
  | leaf false =>
    match q with
    | os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6
    | os4 => os5 | os5 => odead | os6 => odead | os7 => os0 | odead => odead
    end
  | leaf true =>
    match q with
    | os0 => odead | os1 => os1 | os2 => os1 | os3 => os0
    | os4 => os0 | os5 => os7 | os6 => os7 | os7 => odead | odead => odead
    end
  | node _ q0 q1 q2 q3 q4 q5 q6 q7 _ _ _ _ _ _ =>
    match q with
    | os0 => q0 | os1 => q1 | os2 => q2 | os3 => q3
    | os4 => q4 | os5 => q5 | os6 => q6 | os7 => q7 | odead => odead
    end
  end.

Definition aQAt (t : BTree) (q : QaOpt) : QaOpt :=
  match t with
  | leaf false =>
    match q with
    | oa0 => oa2 | oa1 => oa0 | oa2 => oadead | oa3 => oa1 | oadead => oadead
    end
  | leaf true =>
    match q with
    | oa0 => oa1 | oa1 => oadead | oa2 => oa3 | oa3 => oadead | oadead => oadead
    end
  | node _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 _ _ =>
    match q with
    | oa0 => p0 | oa1 => p1 | oa2 => p2 | oa3 => p3 | oadead => oadead
    end
  end.

Definition checkSQ01 (t : BTree) (q : Qs) : option Qs :=
  match sQAt t (Qs_toOpt q) with
  | os0 => Some qs0
  | os1 => Some qs1
  | _ => None
  end.

Definition isA0At (t : BTree) : bool :=
  QaOpt_isA0 (aQAt t oa0).

Fixpoint nat_gt1 (a b : nat) : bool :=
  match a, b with
  | S (S _), 0 => true
  | S a', S b' => nat_gt1 a' b'
  | _, _ => false
  end.

Fixpoint nat_gt3 (a b : nat) : bool :=
  match a, b with
  | S (S (S (S _))), 0 => true
  | S a', S b' => nat_gt3 a' b'
  | _, _ => false
  end.

Fixpoint nat_ge (a b : nat) : bool :=
  match a, b with
  | _, 0 => true
  | 0, S _ => false
  | S a', S b' => nat_ge a' b'
  end.

Definition BTree_mk (l r : BTree) : BTree :=
  match l with
  | node lh ls0 ls1 ls2 ls3 ls4 ls5 ls6 ls7 la0 la1 la2 la3 _ _ =>
    match r with
    | node rh rs0 rs1 rs2 rs3 rs4 rs5 rs6 rs7 ra0 ra1 ra2 ra3 _ _ =>
      node (S (if nat_ge lh rh then lh else rh))
        (match ls0 with os0 => rs0 | os1 => rs1 | os2 => rs2 | os3 => rs3 | os4 => rs4 | os5 => rs5 | os6 => rs6 | os7 => rs7 | odead => odead end)
        (match ls1 with os0 => rs0 | os1 => rs1 | os2 => rs2 | os3 => rs3 | os4 => rs4 | os5 => rs5 | os6 => rs6 | os7 => rs7 | odead => odead end)
        (match ls2 with os0 => rs0 | os1 => rs1 | os2 => rs2 | os3 => rs3 | os4 => rs4 | os5 => rs5 | os6 => rs6 | os7 => rs7 | odead => odead end)
        (match ls3 with os0 => rs0 | os1 => rs1 | os2 => rs2 | os3 => rs3 | os4 => rs4 | os5 => rs5 | os6 => rs6 | os7 => rs7 | odead => odead end)
        (match ls4 with os0 => rs0 | os1 => rs1 | os2 => rs2 | os3 => rs3 | os4 => rs4 | os5 => rs5 | os6 => rs6 | os7 => rs7 | odead => odead end)
        (match ls5 with os0 => rs0 | os1 => rs1 | os2 => rs2 | os3 => rs3 | os4 => rs4 | os5 => rs5 | os6 => rs6 | os7 => rs7 | odead => odead end)
        (match ls6 with os0 => rs0 | os1 => rs1 | os2 => rs2 | os3 => rs3 | os4 => rs4 | os5 => rs5 | os6 => rs6 | os7 => rs7 | odead => odead end)
        (match ls7 with os0 => rs0 | os1 => rs1 | os2 => rs2 | os3 => rs3 | os4 => rs4 | os5 => rs5 | os6 => rs6 | os7 => rs7 | odead => odead end)
        (match la0 with oa0 => ra0 | oa1 => ra1 | oa2 => ra2 | oa3 => ra3 | oadead => oadead end)
        (match la1 with oa0 => ra0 | oa1 => ra1 | oa2 => ra2 | oa3 => ra3 | oadead => oadead end)
        (match la2 with oa0 => ra0 | oa1 => ra1 | oa2 => ra2 | oa3 => ra3 | oadead => oadead end)
        (match la3 with oa0 => ra0 | oa1 => ra1 | oa2 => ra2 | oa3 => ra3 | oadead => oadead end)
        l r
    | leaf false =>
      node (S (match lh with 0 => 1 | _ => lh end))
        (match ls0 with os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6 | os4 => os5 | os7 => os0 | _ => odead end)
        (match ls1 with os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6 | os4 => os5 | os7 => os0 | _ => odead end)
        (match ls2 with os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6 | os4 => os5 | os7 => os0 | _ => odead end)
        (match ls3 with os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6 | os4 => os5 | os7 => os0 | _ => odead end)
        (match ls4 with os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6 | os4 => os5 | os7 => os0 | _ => odead end)
        (match ls5 with os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6 | os4 => os5 | os7 => os0 | _ => odead end)
        (match ls6 with os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6 | os4 => os5 | os7 => os0 | _ => odead end)
        (match ls7 with os0 => os2 | os1 => os4 | os2 => os3 | os3 => os6 | os4 => os5 | os7 => os0 | _ => odead end)
        (match la0 with oa0 => oa2 | oa1 => oa0 | oa3 => oa1 | _ => oadead end)
        (match la1 with oa0 => oa2 | oa1 => oa0 | oa3 => oa1 | _ => oadead end)
        (match la2 with oa0 => oa2 | oa1 => oa0 | oa3 => oa1 | _ => oadead end)
        (match la3 with oa0 => oa2 | oa1 => oa0 | oa3 => oa1 | _ => oadead end)
        l r
    | leaf true =>
      node (S (match lh with 0 => 1 | _ => lh end))
        (match ls0 with os1 => os1 | os2 => os1 | os3 => os0 | os4 => os0 | os5 => os7 | os6 => os7 | _ => odead end)
        (match ls1 with os1 => os1 | os2 => os1 | os3 => os0 | os4 => os0 | os5 => os7 | os6 => os7 | _ => odead end)
        (match ls2 with os1 => os1 | os2 => os1 | os3 => os0 | os4 => os0 | os5 => os7 | os6 => os7 | _ => odead end)
        (match ls3 with os1 => os1 | os2 => os1 | os3 => os0 | os4 => os0 | os5 => os7 | os6 => os7 | _ => odead end)
        (match ls4 with os1 => os1 | os2 => os1 | os3 => os0 | os4 => os0 | os5 => os7 | os6 => os7 | _ => odead end)
        (match ls5 with os1 => os1 | os2 => os1 | os3 => os0 | os4 => os0 | os5 => os7 | os6 => os7 | _ => odead end)
        (match ls6 with os1 => os1 | os2 => os1 | os3 => os0 | os4 => os0 | os5 => os7 | os6 => os7 | _ => odead end)
        (match ls7 with os1 => os1 | os2 => os1 | os3 => os0 | os4 => os0 | os5 => os7 | os6 => os7 | _ => odead end)
        (match la0 with oa0 => oa1 | oa2 => oa3 | _ => oadead end)
        (match la1 with oa0 => oa1 | oa2 => oa3 | _ => oadead end)
        (match la2 with oa0 => oa1 | oa2 => oa3 | _ => oadead end)
        (match la3 with oa0 => oa1 | oa2 => oa3 | _ => oadead end)
        l r
    end
  | leaf false =>
    match r with
    | node rh rs0 _ rs2 rs3 rs4 rs5 rs6 _ ra0 ra1 ra2 _ _ _ =>
      node (S rh) rs2 rs4 rs3 rs6 rs5 odead odead rs0 ra2 ra0 oadead ra1 l r
    | leaf false => node 2 os3 os5 os6 odead odead odead odead os2 oadead oa2 oadead oa0 l r
    | leaf true  => node 2 os1 os0 os0 os7 os7 odead odead odead oa3 oa1 oadead oadead l r
    end
  | leaf true =>
    match r with
    | node rh rs0 rs1 _ _ _ _ _ rs7 _ ra1 _ ra3 _ _ =>
      node (S rh) odead rs1 rs1 rs0 rs0 rs7 rs7 odead ra1 oadead ra3 oadead l r
    | leaf false => node 2 odead os4 os4 os2 os2 os0 os0 odead oa0 oadead oa1 oadead l r
    | leaf true  => node 2 odead os1 os1 odead odead odead odead odead oadead oadead oadead oadead l r
    end
  end.

Definition tLeafF : BTree := leaf false.
Definition tLeafT : BTree := leaf true.
Definition tree2_00 : BTree := BTree_mk tLeafF tLeafF.
Definition tree2_01 : BTree := BTree_mk tLeafF tLeafT.
Definition tree2_10 : BTree := BTree_mk tLeafT tLeafF.
Definition tree2_11 : BTree := BTree_mk tLeafT tLeafT.
Definition tree4_0000 : BTree := BTree_mk tree2_00 tree2_00.
Definition tree4_0001 : BTree := BTree_mk tree2_00 tree2_01.
Definition tree4_0010 : BTree := BTree_mk tree2_00 tree2_10.
Definition tree4_0011 : BTree := BTree_mk tree2_00 tree2_11.
Definition tree4_0100 : BTree := BTree_mk tree2_01 tree2_00.
Definition tree4_0101 : BTree := BTree_mk tree2_01 tree2_01.
Definition tree4_0110 : BTree := BTree_mk tree2_01 tree2_10.
Definition tree4_0111 : BTree := BTree_mk tree2_01 tree2_11.
Definition tree4_1000 : BTree := BTree_mk tree2_10 tree2_00.
Definition tree4_1001 : BTree := BTree_mk tree2_10 tree2_01.
Definition tree4_1010 : BTree := BTree_mk tree2_10 tree2_10.
Definition tree4_1011 : BTree := BTree_mk tree2_10 tree2_11.
Definition tree4_1100 : BTree := BTree_mk tree2_11 tree2_00.
Definition tree4_1101 : BTree := BTree_mk tree2_11 tree2_01.
Definition tree4_1110 : BTree := BTree_mk tree2_11 tree2_10.
Definition tree4_1111 : BTree := BTree_mk tree2_11 tree2_11.

Definition tree4Of (b0 b1 b2 b3 : bool) : BTree :=
  match b0, b1, b2, b3 with
  | false, false, false, false => tree4_0000 | false, false, false, true  => tree4_0001
  | false, false, true,  false => tree4_0010 | false, false, true,  true  => tree4_0011
  | false, true,  false, false => tree4_0100 | false, true,  false, true  => tree4_0101
  | false, true,  true,  false => tree4_0110 | false, true,  true,  true  => tree4_0111
  | true,  false, false, false => tree4_1000 | true,  false, false, true  => tree4_1001
  | true,  false, true,  false => tree4_1010 | true,  false, true,  true  => tree4_1011
  | true,  true,  false, false => tree4_1100 | true,  true,  false, true  => tree4_1101
  | true,  true,  true,  false => tree4_1110 | true,  true,  true,  true  => tree4_1111
  end.

Fixpoint BTree_firstBit (t : BTree) : bool :=
  match t with
  | leaf b => b
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l _ => BTree_firstBit l
  end.

Fixpoint BTree_lastBit (t : BTree) : bool :=
  match t with
  | leaf b => b
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ r => BTree_lastBit r
  end.

Definition BTree_balance (l r : BTree) : BTree :=
  if nat_gt1 (BTree_h l) (BTree_h r) then
    match l with
    | leaf _ => BTree_mk l r
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ ll lr =>
      if nat_ge (BTree_h ll) (BTree_h lr) then BTree_mk ll (BTree_mk lr r)
      else
        match lr with
        | leaf _ => BTree_mk ll (BTree_mk lr r)
        | node _ _ _ _ _ _ _ _ _ _ _ _ _ lrl lrr => BTree_mk (BTree_mk ll lrl) (BTree_mk lrr r)
        end
    end
  else if nat_gt1 (BTree_h r) (BTree_h l) then
    match r with
    | leaf _ => BTree_mk l r
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ rl rr =>
      if nat_ge (BTree_h rr) (BTree_h rl) then BTree_mk (BTree_mk l rl) rr
      else
        match rl with
        | leaf _ => BTree_mk (BTree_mk l rl) rr
        | node _ _ _ _ _ _ _ _ _ _ _ _ _ rll rlr => BTree_mk (BTree_mk l rll) (BTree_mk rlr rr)
        end
    end
  else BTree_mk l r.

Fixpoint BTree_joinRight (l r : BTree) : BTree :=
  match l with
  | leaf b => BTree_mk (leaf b) r
  | node h _ _ _ _ _ _ _ _ _ _ _ _ ll lr =>
    if nat_gt1 h (BTree_h r) then BTree_balance ll (BTree_joinRight lr r)
    else BTree_mk l r
  end.

Fixpoint BTree_joinLeft (l r : BTree) : BTree :=
  match r with
  | leaf b => BTree_mk l (leaf b)
  | node h _ _ _ _ _ _ _ _ _ _ _ _ rl rr =>
    if nat_gt1 h (BTree_h l) then BTree_balance (BTree_joinLeft l rl) rr
    else BTree_mk l r
  end.

Definition BTree_join (l r : BTree) : BTree :=
  if nat_gt3 (BTree_h l) (BTree_h r) then BTree_joinRight l r
  else if nat_gt3 (BTree_h r) (BTree_h l) then BTree_joinLeft l r
  else BTree_mk l r.

Definition BTree_joinOpt (l r : option BTree) : option BTree :=
  match l, r with
  | None, r => r
  | l, None => l
  | Some l, Some r => Some (BTree_join l r)
  end.

Fixpoint BTree_popFront (t : BTree) : bool * option BTree :=
  match t with
  | leaf b => (b, None)
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    match BTree_popFront l with
    | (b, None) => (b, Some r)
    | (b, Some l') => (b, Some (BTree_balance l' r))
    end
  end.

Fixpoint BTree_popBack (t : BTree) : option BTree * bool :=
  match t with
  | leaf b => (None, b)
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    match BTree_popBack r with
    | (None, b) => (Some l, b)
    | (Some r', b) => (Some (BTree_balance l r'), b)
    end
  end.

Fixpoint BTree_splitValidS (q : Qs) (t : BTree) : option BTree * option BTree :=
  match t with
  | leaf b =>
    if QsOpt_isLive (sQAt (leaf b) (Qs_toOpt q)) then (Some (leaf b), None)
    else (None, Some (leaf b))
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    if QsOpt_isLive (sQAt t (Qs_toOpt q)) then (Some t, None)
    else
      let qL := sQAt l (Qs_toOpt q) in
      if QsOpt_isLive qL then
        let '(p2, s2) := BTree_splitValidS (QsOpt_toQsOr qL) r in
        (BTree_joinOpt (Some l) p2, s2)
      else
        let '(p1, s1) := BTree_splitValidS q l in
        (p1, BTree_joinOpt s1 (Some r))
  end.

Fixpoint BTree_splitValidA (q : Qa) (t : BTree) : option BTree * option BTree :=
  match t with
  | leaf b =>
    if QaOpt_isLive (aQAt (leaf b) (Qa_toOpt q)) then (Some (leaf b), None)
    else (None, Some (leaf b))
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    if QaOpt_isLive (aQAt t (Qa_toOpt q)) then (Some t, None)
    else
      let qL := aQAt l (Qa_toOpt q) in
      if QaOpt_isLive qL then
        let '(p2, s2) := BTree_splitValidA (QaOpt_toQaOr qL) r in
        (BTree_joinOpt (Some l) p2, s2)
      else
        let '(p1, s1) := BTree_splitValidA q l in
        (p1, BTree_joinOpt s1 (Some r))
  end.

Definition bitNat (b : bool) : nat := if b then 1 else 0.

Definition stepSNext (q : Qs) (b : bool) : option Qs :=
  match q, b with
  | qs0, false => Some qs2 | qs1, false => Some qs4 | qs2, false => Some qs3 | qs3, false => Some qs6
  | qs4, false => Some qs5 | qs7, false => Some qs0
  | qs1, true  => Some qs1 | qs2, true  => Some qs1 | qs3, true  => Some qs0 | qs4, true  => Some qs0
  | qs5, true  => Some qs7 | qs6, true  => Some qs7
  | _, _ => None
  end.

Definition emitSBit (q : Qs) (b : bool) : option nat :=
  match q, b with
  | qs1, true => Some 1 | qs2, true => Some 3 | qs3, true => Some 5
  | qs4, true => Some 3 | qs5, true => Some 3 | qs6, true => Some 5
  | qs7, false => Some 2 | _, _ => None
  end.

Fixpoint emitSList (q : Qs) (xs : list bool) : list nat :=
  match xs with
  | [] => []
  | b :: xs =>
    match stepSNext q b with
    | None => []
    | Some q' => emitSList q' xs ++ match emitSBit q b with None => [] | Some d => [d] end
    end
  end.

Definition stepANext (q : Qa) (b : bool) : option Qa :=
  match q, b with
  | qa0, false => Some qa2 | qa1, false => Some qa0 | qa3, false => Some qa1
  | qa0, true  => Some qa1 | qa2, true  => Some qa3
  | _, _ => None
  end.

Definition emitABit (q : Qa) (b : bool) : option nat :=
  match q, b with
  | qa0, false => Some 2 | qa0, true => Some 3 | qa2, true => Some 3 | _, _ => None
  end.

Fixpoint emitAList (q : Qa) (xs : list bool) : list nat :=
  match xs with
  | [] => []
  | b :: xs =>
    match stepANext q b with
    | None => []
    | Some q' => emitAList q' xs ++ match emitABit q b with None => [] | Some d => [d] end
    end
  end.

Definition qsOfBool (b : bool) : Qs := if b then qs1 else qs0.

Inductive SegL : Type :=
  | ld (v : nat)
  | midL (t : BTree).

Inductive SegR : Type :=
  | rd (v : nat)
  | midR (q : bool) (t : BTree)
  | midRA0 (t : BTree)
  | rep4 (k : nat).

Definition LStack := list SegL.
Definition RStack := list SegR.

Inductive RawState : Type :=
  | BR (Lstk : LStack) (Rstk : RStack)
  | DL (Lstk : LStack) (Rstk : RStack)
  | ER (Lstk : LStack) (Rstk : RStack)
  | HaltF (Lstk : LStack).

Definition pushLBit (b : bool) (Lstk : LStack) : LStack := ld (bitNat b) :: Lstk.

Definition peelRawTail (acc : BTree) (Lstk : LStack) : BTree * LStack :=
  match Lstk with
  | ld a :: ld b :: Ls =>
    if (a <=? 1) && (b <=? 1) then
      let t2 := if a =? 0 then (if b =? 0 then tree2_00 else tree2_01)
                else (if b =? 0 then tree2_10 else tree2_11) in
      match Ls with
      | ld 0 :: Ls2 => (BTree_join (BTree_join acc t2) tLeafF, Ls2)
      | ld 1 :: Ls2 => (BTree_join (BTree_join acc t2) tLeafT, Ls2)
      | _ => (BTree_join acc t2, Ls)
      end
    else if a <=? 1 then (BTree_join acc (if a =? 0 then tLeafF else tLeafT), ld b :: Ls)
    else (acc, ld a :: ld b :: Ls)
  | ld 0 :: Ls => (BTree_join acc tLeafF, Ls)
  | ld 1 :: Ls => (BTree_join acc tLeafT, Ls)
  | Ls => (acc, Ls)
  end.

Inductive PeelBuf : Type :=
  | pb0 | pb4 (t4 : BTree) | pb8 (t8 : BTree) | pb12 (t8 t4 : BTree).

Definition flushBufOpt (acc : option BTree) (buf : PeelBuf) : option BTree :=
  match buf with
  | pb0 => acc
  | pb4 t4 => BTree_joinOpt acc (Some t4)
  | pb8 t8 => BTree_joinOpt acc (Some t8)
  | pb12 t8 t4 => BTree_joinOpt (BTree_joinOpt acc (Some t8)) (Some t4)
  end.

Definition peelRawHead21 (Lstk : LStack) : option BTree * LStack :=
  match Lstk with
  | ld a :: ld b :: Ls =>
    if (a <=? 1) && (b <=? 1) then
      let t2 := if a =? 0 then (if b =? 0 then tree2_00 else tree2_01)
                else (if b =? 0 then tree2_10 else tree2_11) in
      let '(t, r) := peelRawTail t2 Ls in
      (Some t, r)
    else if a <=? 1 then (Some (if a =? 0 then tLeafF else tLeafT), ld b :: Ls)
    else (None, Lstk)
  | ld 0 :: Ls => (Some tLeafF, Ls)
  | ld 1 :: Ls => (Some tLeafT, Ls)
  | Ls => (None, Ls)
  end.

Fixpoint peelRawBitsBufOpt (acc : option BTree) (buf : PeelBuf) (Lstk : LStack) : option BTree * LStack :=
  match Lstk with
  | ld a0 :: ld a1 :: ld a2 :: ld a3 :: L1 =>
    if (a0 <=? 1) && (a1 <=? 1) && (a2 <=? 1) && (a3 <=? 1) then
      let t4 := tree4Of (a0 =? 1) (a1 =? 1) (a2 =? 1) (a3 =? 1) in
      match buf with
      | pb0 => peelRawBitsBufOpt acc (pb4 t4) L1
      | pb4 p4 => peelRawBitsBufOpt acc (pb8 (BTree_mk p4 t4)) L1
      | pb8 p8 => peelRawBitsBufOpt acc (pb12 p8 t4) L1
      | pb12 p8 p4 => peelRawBitsBufOpt (BTree_joinOpt acc (Some (BTree_mk p8 (BTree_mk p4 t4)))) pb0 L1
      end
    else
      match flushBufOpt acc buf with
      | None => peelRawHead21 Lstk
      | Some t => let '(t', r) := peelRawTail t Lstk in (Some t', r)
      end
  | _ =>
    match flushBufOpt acc buf with
    | None => peelRawHead21 Lstk
    | Some t => let '(t', r) := peelRawTail t Lstk in (Some t', r)
    end
  end.

Definition peelRawBitsL (Lstk : LStack) : option BTree * LStack :=
  peelRawBitsBufOpt None pb0 Lstk.

Definition pushLTree (t : BTree) (Lstk : LStack) : LStack :=
  match peelRawBitsL Lstk with
  | (None, midL t2 :: Ls) => midL (BTree_join t t2) :: Ls
  | (None, Ls) => midL t :: Ls
  | (Some tb, midL t2 :: Ls) =>
    if nat_ge (BTree_h t2) (BTree_h t) then midL (BTree_join (BTree_join t tb) t2) :: Ls
    else midL (BTree_join t (BTree_join tb t2)) :: Ls
  | (Some tb, Ls) => midL (BTree_join t tb) :: Ls
  end.

Definition pushLTreeOpt (ot : option BTree) (Ls : LStack) : LStack :=
  match ot with None => Ls | Some t => pushLTree t Ls end.

Fixpoint packFrontBuf (small : option BTree) (buf : PeelBuf) (Lstk : LStack) : option BTree * LStack :=
  match Lstk with
  | ld a0 :: ((ld a1 :: ((ld a2 :: ld a3 :: L1) as L2)) as L1') =>
    if (a0 <=? 1) && (a1 <=? 1) && (a2 <=? 1) && (a3 <=? 1) then
      let t4 := tree4Of (a0 =? 1) (a1 =? 1) (a2 =? 1) (a3 =? 1) in
      match buf with
      | pb0 => packFrontBuf small (pb4 t4) L1
      | pb4 p4 => packFrontBuf small (pb8 (BTree_mk p4 t4)) L1
      | pb8 p8 => packFrontBuf small (pb12 p8 t4) L1
      | pb12 p8 p4 => packFrontBuf (BTree_joinOpt small (Some (BTree_mk p8 (BTree_mk p4 t4)))) pb0 L1
      end
    else if (a0 <=? 1) && (a1 <=? 1) then
      let s' := flushBufOpt small buf in
      let t2 := if a0 =? 0 then (if a1 =? 0 then tree2_00 else tree2_01) else (if a1 =? 0 then tree2_10 else tree2_11) in
      packFrontBuf (BTree_joinOpt s' (Some t2)) pb0 L2
    else if a0 <=? 1 then
      let s' := flushBufOpt small buf in
      packFrontBuf (BTree_joinOpt s' (Some (if a0 =? 0 then tLeafF else tLeafT))) pb0 L1'
    else (flushBufOpt small buf, Lstk)
  | ld a :: ((ld b :: Ls) as L1') =>
    let s' := flushBufOpt small buf in
    if (a <=? 1) && (b <=? 1) then
      let t2 := if a =? 0 then (if b =? 0 then tree2_00 else tree2_01) else (if b =? 0 then tree2_10 else tree2_11) in
      packFrontBuf (BTree_joinOpt s' (Some t2)) pb0 Ls
    else if a <=? 1 then packFrontBuf (BTree_joinOpt s' (Some (if a =? 0 then tLeafF else tLeafT))) pb0 L1'
    else (s', Lstk)
  | ld 0 :: Ls => packFrontBuf (BTree_joinOpt (flushBufOpt small buf) (Some tLeafF)) pb0 Ls
  | ld 1 :: Ls => packFrontBuf (BTree_joinOpt (flushBufOpt small buf) (Some tLeafT)) pb0 Ls
  | midL t :: Ls =>
    let s' := flushBufOpt small buf in
    let '(rest, tail) := packFrontBuf None pb0 Ls in
    (BTree_joinOpt s' (BTree_joinOpt (Some t) rest), tail)
  | Ls => (flushBufOpt small buf, Ls)
  end.

Definition packFrontL (Lstk : LStack) : LStack :=
  match Lstk with
  | [] => []
  | [midL t] => [midL t]
  | midL t :: ld (S (S v)) :: Ls => midL t :: ld (S (S v)) :: Ls
  | _ =>
    match packFrontBuf None pb0 Lstk with
    | (None, tail) => tail
    | (Some t, tail) => midL t :: tail
    end
  end.

Fixpoint prependBitsL (t : BTree) (acc : LStack) : LStack :=
  match t with
  | leaf b => ld (bitNat b) :: acc
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r => prependBitsL l (prependBitsL r acc)
  end.

Definition unconsL (Lstk : LStack) : option (nat * LStack) :=
  match Lstk with
  | [] => None
  | ld v :: Ls => Some (v, Ls)
  | midL t :: Ls =>
    if BTree_h t <=? 4 then
      match prependBitsL t Ls with ld v :: rest => Some (v, rest) | _ => None end
    else
      match BTree_popFront t with
      | (b, None) => Some (bitNat b, Ls)
      | (b, Some t') => Some (bitNat b, midL t' :: Ls)
      end
  end.

Fixpoint prependDigitsR (ds : list nat) (Rstk : RStack) : RStack :=
  match ds with
  | [] => Rstk
  | d :: ds => rd d :: prependDigitsR ds Rstk
  end.

Definition popLastAtomSBase (q0 : Qs) (M : BTree) : list nat * option BTree :=
  match BTree_popBack M with
  | (None, b1) => (emitSList q0 [b1], None)
  | (Some m1, b1) =>
    match checkSQ01 m1 q0 with
    | Some q1 => (emitSList q1 [b1], Some m1)
    | None =>
      match BTree_popBack m1 with
      | (None, b2) => (emitSList q0 [b2; b1], None)
      | (Some m2, b2) =>
        match checkSQ01 m2 q0 with
        | Some q2 => (emitSList q2 [b2; b1], Some m2)
        | None =>
          match BTree_popBack m2 with
          | (None, b3) => (emitSList q0 [b3; b2; b1], None)
          | (Some m3, b3) =>
            match checkSQ01 m3 q0 with
            | Some q3 => (emitSList q3 [b3; b2; b1], Some m3)
            | None =>
              match BTree_popBack m3 with
              | (None, b4) => (emitSList q0 [b4; b3; b2; b1], None)
              | (Some m4, b4) =>
                match checkSQ01 m4 q0 with
                | Some q4 => (emitSList q4 [b4; b3; b2; b1], Some m4)
                | None =>
                  match BTree_popBack m4 with
                  | (None, b5) => (emitSList q0 [b5; b4; b3; b2; b1], None)
                  | (Some m5, b5) => (emitSList (QsOpt_toQsOr (sQAt m5 (Qs_toOpt q0))) [b5; b4; b3; b2; b1], Some m5)
                  end
                end
              end
            end
          end
        end
      end
    end
  end.

Definition popLastAtomS (q : bool) (M : BTree) : list nat * option BTree :=
  popLastAtomSBase (qsOfBool q) M.

Definition popLastAtomABase (M : BTree) : list nat * option BTree :=
  match BTree_popBack M with
  | (None, b1) => (emitAList qa0 [b1] ++ [3], None)
  | (Some m1, b1) =>
    if isA0At m1 then (emitAList qa0 [b1], Some m1)
    else
      match BTree_popBack m1 with
      | (None, b2) => (emitAList qa0 [b2; b1] ++ [3], None)
      | (Some m2, b2) =>
        if isA0At m2 then (emitAList qa0 [b2; b1], Some m2)
        else
          match BTree_popBack m2 with
          | (None, b3) => (emitAList qa0 [b3; b2; b1] ++ [3], None)
          | (Some m3, b3) =>
            if isA0At m3 then (emitAList qa0 [b3; b2; b1], Some m3)
            else
              match BTree_popBack m3 with
              | (None, b4) => (emitAList qa0 [b4; b3; b2; b1] ++ [3], None)
              | (Some m4, b4) => (emitAList qa0 [b4; b3; b2; b1], Some m4)
              end
          end
      end
  end.

Fixpoint unconsR (Rstk : RStack) : option (nat * RStack) :=
  match Rstk with
  | [] => None
  | rd v :: Rs => Some (v, Rs)
  | midR q M :: Rs =>
    let '(em, M') := popLastAtomS q M in
    match em with
    | [] => unconsR Rs
    | d :: ds => Some (d, prependDigitsR ds (match M' with None => Rs | Some t => midR q t :: Rs end))
    end
  | midRA0 M :: Rs =>
    let '(em, M') := popLastAtomABase M in
    match em with
    | [] => unconsR Rs
    | d :: ds => Some (d, prependDigitsR ds (match M' with None => Rs | Some t => midRA0 t :: Rs end))
    end
  | rep4 k :: Rs =>
    match k with
    | 0 => Some (4, Rs)
    | S k' => Some (4, rep4 k' :: Rs)
    end
  end.

Definition bumpL (Lstk : LStack) : LStack :=
  match unconsL Lstk with None => [ld 0] | Some (a, Ltl) => ld (S a) :: Ltl end.
Definition bumpR (Rstk : RStack) : RStack :=
  match unconsR Rstk with None => [rd 0] | Some (d, Rt) => rd (S d) :: Rt end.
Definition bumpR3 (Rstk : RStack) : RStack :=
  match Rstk with rd v :: Rt => rd (v + 3) :: Rt | _ => bumpR (bumpR (bumpR Rstk)) end.
Definition bumpR6 (Rstk : RStack) : RStack :=
  match Rstk with rd v :: Rt => rd (v + 6) :: Rt | _ => bumpR (bumpR (bumpR (bumpR (bumpR (bumpR Rstk))))) end.

Definition trimS (q : bool) (P Suf : option BTree) (Lrest : LStack) : option (BTree * Qs * LStack) :=
  let q0 := qsOfBool q in
  let tail0 := pushLTreeOpt Suf Lrest in
  let '(P0, tail1) :=
    match tail0, P with
    | [], Some t => let '(t', b) := BTree_popBack t in (t', pushLBit b [])
    | _, _ => (P, tail0)
    end in
  match P0 with
  | None => None
  | Some t0 =>
    match checkSQ01 t0 q0 with
    | Some q0' => Some (t0, q0', tail1)
    | None =>
      let '(o1, b1) := BTree_popBack t0 in let tail2 := pushLBit b1 tail1 in
      match o1 with
      | None => None
      | Some t1 =>
        match checkSQ01 t1 q0 with
        | Some q1' => Some (t1, q1', tail2)
        | None =>
          let '(o2, b2) := BTree_popBack t1 in let tail3 := pushLBit b2 tail2 in
          match o2 with
          | None => None
          | Some t2 =>
            match checkSQ01 t2 q0 with
            | Some q2' => Some (t2, q2', tail3)
            | None =>
              let '(o3, b3) := BTree_popBack t2 in let tail4 := pushLBit b3 tail3 in
              match o3 with
              | None => None
              | Some t3 =>
                match checkSQ01 t3 q0 with
                | Some q3' => Some (t3, q3', tail4)
                | None =>
                  let '(o4, b4) := BTree_popBack t3 in let tail5 := pushLBit b4 tail4 in
                  match o4 with
                  | None => None
                  | Some t4 =>
                    match checkSQ01 t4 q0 with
                    | Some q4' => Some (t4, q4', tail5)
                    | None => None
                    end
                  end
                end
              end
            end
          end
        end
      end
    end
  end.

Definition trimA (P Suf : option BTree) (Lrest : LStack) : option (BTree * LStack) :=
  let tail0 := pushLTreeOpt Suf Lrest in
  let '(P0, tail1) :=
    match tail0, P with
    | [], Some t => let '(t', b) := BTree_popBack t in (t', pushLBit b [])
    | _, _ => (P, tail0)
    end in
  match P0 with
  | None => None
  | Some t0 =>
    if isA0At t0 then Some (t0, tail1) else
    let '(o1, b1) := BTree_popBack t0 in let tail2 := pushLBit b1 tail1 in
    match o1 with
    | None => None
    | Some t1 =>
      if isA0At t1 then Some (t1, tail2) else
      let '(o2, b2) := BTree_popBack t1 in let tail3 := pushLBit b2 tail2 in
      match o2 with
      | None => None
      | Some t2 =>
        if isA0At t2 then Some (t2, tail3) else
        let '(o3, b3) := BTree_popBack t2 in let tail4 := pushLBit b3 tail3 in
        match o3 with
        | None => None
        | Some t3 =>
          if isA0At t3 then Some (t3, tail4) else None
        end
      end
    end
  end.

Definition inlineER (Lstk : LStack) (Rstk : RStack) : RawState :=
  match unconsR Rstk with
  | None => match Lstk with [] => BR [ld 0] [rd 1] | _ :: _ => DL Lstk [rd 0] end
  | Some (0, Rt) => BR (ld 0 :: Lstk) Rt
  | Some (1, Rt) => DL (ld 0 :: Lstk) (bumpR Rt)
  | Some (2, Rt) => BR (ld 0 :: ld 0 :: Lstk) Rt
  | Some (3, Rt) => DL (ld 0 :: ld 0 :: Lstk) (bumpR Rt)
  | Some (4, Rt) => BR (ld 0 :: ld 0 :: ld 0 :: Lstk) Rt
  | Some (5, Rt) => DL (ld 0 :: ld 0 :: ld 0 :: Lstk) (bumpR Rt)
  | Some (S (S (S (S (S (S r))))), Rt) => ER (ld 0 :: Lstk) (rd (r + 4) :: Rt)
  end.

Definition inlineBL (Lstk : LStack) (Rstk : RStack) : RawState :=
  match Lstk with
  | [] =>
    match unconsR Rstk with
    | None => BR [ld 1] []
    | Some (0, Rt) => BR [ld 0] (bumpR (bumpR Rt))
    | Some (S r, Rt) => inlineER [ld 1] (rd r :: Rt)
    end
  | _ :: _ => match Rstk with [] => HaltF Lstk | _ :: _ => DL Lstk Rstk end
  end.

Definition mayStartWith2R (Rstk : RStack) : bool :=
  match Rstk with
  | rd 2 :: _ => true
  | midR q M :: _ => QsOpt_isS0 (sQAt M (Qs_toOpt (qsOfBool q))) && negb (BTree_lastBit M)
  | _ => false
  end.

Definition tryDLA0 (M : BTree) (Lrest : LStack) (Rt : RStack) : option RawState :=
  let oRest : option RStack :=
    match Rt with
    | rd 2 :: rd 3 :: R3 => Some R3
    | _ =>
      if BTree_firstBit M && mayStartWith2R Rt then
        match unconsR Rt with
        | Some (2, R1) => match unconsR R1 with Some (3, R2) => Some R2 | _ => None end
        | _ => None
        end
      else None
    end in
  match oRest with
  | None => None
  | Some R3 =>
    let '(P, Suf) := BTree_splitValidA qa0 M in
    match trimA P Suf Lrest with
    | None => None
    | Some (P', tail) => Some (DL tail (rd 3 :: rd 2 :: midRA0 P' :: R3))
    end
  end.

Definition skip4RawBits (Lstk : LStack) : option LStack :=
  match Lstk with
  | ld a0 :: ld a1 :: ld a2 :: ld a3 :: rest =>
    if (a0 <=? 1) && (a1 <=? 1) && (a2 <=? 1) && (a3 <=? 1) then Some rest else None
  | _ => None
  end.

Definition has16RawBits (Lstk : LStack) : bool :=
  match skip4RawBits Lstk with
  | None => false
  | Some L1 =>
    match skip4RawBits L1 with
    | None => false
    | Some L2 =>
      match skip4RawBits L2 with
      | None => false
      | Some L3 => match skip4RawBits L3 with Some _ => true | None => false end
      end
    end
  end.

Definition maybePackL (Lstk : LStack) : LStack :=
  if has16RawBits Lstk then packFrontL Lstk else Lstk.

Definition stepDLBig (Lstk : LStack) (Rstk : RStack) : option RawState :=
  match Rstk with
  | rd 3 :: Rt =>
    let Lp := match Lstk with midL _ :: _ => Lstk | _ => maybePackL Lstk end in
    match Lp with
    | midL M :: Lrest =>
      if BTree_firstBit M then
        match Rt with
        | [] => None
        | rd v :: _ => if negb (v =? 2) then None else tryDLA0 M Lrest Rt
        | _ => tryDLA0 M Lrest Rt
        end
      else
        match tryDLA0 M Lrest Rt with
        | Some r => Some r
        | None =>
          let '(P, Suf) := BTree_splitValidS qs0 M in
          match trimS false P Suf Lrest with
          | None => None
          | Some (P', qo, tail) =>
            match qo with
            | qs0 => Some (DL tail (rd 3 :: midR false P' :: Rt))
            | _ => Some (DL (ld 0 :: tail) (rd 1 :: midR false P' :: Rt))
            end
          end
        end
    | _ => None
    end
  | rd 1 :: Rt =>
    let Lp := match Lstk with midL _ :: _ => Lstk | ld 0 :: midL _ :: _ => Lstk | _ => maybePackL Lstk end in
    match Lp with
    | ld 0 :: midL M :: Lrest =>
      let '(P, Suf) := BTree_splitValidS qs1 M in
      match trimS true P Suf Lrest with
      | None => None
      | Some (P', qo, tail) =>
        match qo with
        | qs0 => Some (DL tail (rd 3 :: midR true P' :: Rt))
        | _ => Some (DL (ld 0 :: tail) (rd 1 :: midR true P' :: Rt))
        end
      end
    | midL M :: Lrest =>
      if BTree_firstBit M then None
      else
        match BTree_popFront M with
        | (false, Some Mt) =>
          let '(P, Suf) := BTree_splitValidS qs1 Mt in
          match trimS true P Suf Lrest with
          | None => None
          | Some (P', qo, tail) =>
            match qo with
            | qs0 => Some (DL tail (rd 3 :: midR true P' :: Rt))
            | _ => Some (DL (ld 0 :: tail) (rd 1 :: midR true P' :: Rt))
            end
          end
        | _ => None
        end
    | _ => None
    end
  | _ => None
  end.

Definition sweepBREmpty (Lstk : LStack) : RawState :=
  match unconsL Lstk with
  | None => BR [ld 1] []
  | Some (0, Ltl) =>
    match unconsL Ltl with
    | None => DL [] [rd 1]
    | Some (0, Ltt) => inlineBL Ltt [rd 3; rd 0]
    | Some (S b, Ltt) => inlineER (ld b :: Ltt) [rd 3]
    end
  | Some (S a, Ltl) => DL (ld a :: Ltl) [rd 1]
  end.

Fixpoint sweepBR (Rstk : RStack) (carry2 : bool) (Lstk : LStack) (moved : bool) : RawState :=
  match Rstk with
  | [] =>
    match carry2, Lstk with
    | true, [] => DL [ld 0] [rd 0]
    | true, _ :: _ => sweepBREmpty (ld 1 :: Lstk)
    | false, _ => sweepBREmpty Lstk
    end
  | s :: Rt =>
    match Lstk with
    | [] =>
      if moved then BR [] (if carry2 then bumpR (bumpR Rstk) else Rstk)
      else
        match unconsR Rstk with
        | None => BR [ld 1] []
        | Some (0, Rt') =>
          match unconsR Rt' with
          | None => HaltF [ld 0]
          | Some (0, Rtt) => BR [ld 1; ld 0] Rtt
          | Some (1, Rtt) => BR [ld 0; ld 0] (bumpR (bumpR Rtt))
          | Some (S (S r), Rtt) => inlineER [ld 1; ld 0] (rd r :: Rtt)
          end
        | Some (S r, Rt') => DL [ld 0] (rd r :: Rt')
        end
    | _ :: _ =>
      match s, carry2 with
      | midR _q M, false => sweepBR Rt false (pushLTree M Lstk) true
      | midRA0 M, false => sweepBR Rt false (ld 0 :: pushLTree M (ld 1 :: Lstk)) true
      | midR _ _, true => BR Lstk (bumpR (bumpR Rstk))
      | midRA0 _, true => BR Lstk (bumpR (bumpR Rstk))
      | rep4 k, false => DL (ld 0 :: ld 1 :: Lstk) (bumpR (match k with 0 => Rt | S k' => rep4 k' :: Rt end))
      | rep4 k, true => DL (ld 0 :: ld 0 :: ld 1 :: Lstk) (bumpR (match k with 0 => Rt | S k' => rep4 k' :: Rt end))
      | rd v, true =>
        match v with
        | 0 => sweepBR Rt true (ld 0 :: Lstk) true
        | 1 => sweepBR Rt false (ld 0 :: ld 1 :: Lstk) true
        | 2 => DL (ld 0 :: ld 1 :: Lstk) (bumpR Rt)
        | 3 => sweepBR Rt false (ld 0 :: ld 0 :: ld 1 :: Lstk) true
        | 4 => DL (ld 0 :: ld 0 :: ld 1 :: Lstk) (bumpR Rt)
        | 5 => sweepBR Rt false (ld 0 :: ld 0 :: ld 0 :: ld 1 :: Lstk) true
        | _ => DL (bumpL Lstk) (rd (S v) :: Rt)
        end
      | rd v, false =>
        match v with
        | 0 =>
          if moved then BR Lstk (rd 0 :: Rt)
          else
            match unconsR Rt with
            | None => HaltF (bumpL Lstk)
            | Some (0, Rtt) => BR (ld 1 :: bumpL Lstk) Rtt
            | Some (1, Rtt) => BR (ld 0 :: bumpL Lstk) (bumpR (bumpR Rtt))
            | Some (S (S r), Rtt) => inlineER (ld 1 :: bumpL Lstk) (rd r :: Rtt)
            end
        | 1 => sweepBR Rt false (ld 1 :: Lstk) true
        | 2 => sweepBR Rt true (ld 0 :: Lstk) true
        | 3 => sweepBR Rt false (ld 0 :: ld 1 :: Lstk) true
        | 4 => DL (ld 0 :: ld 1 :: Lstk) (bumpR Rt)
        | 5 => sweepBR Rt false (ld 0 :: ld 0 :: ld 1 :: Lstk) true
        | 6 => DL (ld 0 :: ld 0 :: ld 1 :: Lstk) (bumpR Rt)
        | 7 => sweepBR Rt false (ld 0 :: ld 0 :: ld 0 :: ld 1 :: Lstk) true
        | S v' => DL (bumpL Lstk) (rd v' :: Rt)
        end
      end
    end
  end.

Definition stepDLElem (Lstk : LStack) (Rstk : RStack) : RawState :=
  match unconsL Lstk with
  | None => inlineBL [] (bumpR (bumpR Rstk))
  | Some (0, Ltl) =>
    match unconsL Ltl with
    | None => BR [ld 1] Rstk
    | Some (0, Ltt) =>
      match unconsL Ltt with
      | None => DL [] (rd 1 :: Rstk)
      | Some (0, Lttt) => inlineBL Lttt (rd 3 :: bumpR Rstk)
      | Some (S c, Lttt) => inlineER (ld c :: Lttt) (rd 3 :: Rstk)
      end
    | Some (S b, Ltt) => DL (ld b :: Ltt) (rd 1 :: Rstk)
    end
  | Some (S a, Ltl) =>
    match unconsR Rstk with
    | None => HaltF (ld a :: Ltl)
    | Some (0, Rt) => BR (ld 1 :: ld a :: Ltl) Rt
    | Some (1, Rt) => BR (ld 0 :: ld a :: Ltl) (bumpR (bumpR Rt))
    | Some (S (S r), Rt) => inlineER (ld 1 :: ld a :: Ltl) (rd r :: Rt)
    end
  end.

Definition finishTailDL (s : RawState) : RawState :=
  match s with
  | DL Lstk Rstk =>
    let s1 := match stepDLBig Lstk Rstk with Some s' => s' | None => DL Lstk Rstk end in
    match s1 with
    | DL [ld 0; ld 1] R1 => BR [ld 1] (rd 1 :: R1)
    | DL [ld 0; ld 0; ld 1] R1 => inlineBL [] (rd 3 :: bumpR (bumpR R1))
    | _ => s1
    end
  | _ => s
  end.

Definition stepDLOne (Lstk : LStack) (Rstk : RStack) : RawState :=
  match stepDLBig Lstk Rstk with
  | Some s => finishTailDL s
  | None =>
    match stepDLElem Lstk Rstk with
    | DL L1 R1 =>
      match stepDLBig L1 R1 with
      | Some s2 => finishTailDL s2
      | None => finishTailDL (stepDLElem L1 R1)
      end
    | s1 => s1
    end
  end.

Inductive DLCarry : Type := z0 | z1 | z2.

Definition isEmptyL (Lstk : LStack) : bool := match Lstk with [] => true | _ => false end.

Fixpoint sweepDL (Lstk : LStack) (c : DLCarry) (Rstk : RStack) : RawState :=
  match Lstk, c with
  | [], z0 => inlineBL [] (bumpR (bumpR Rstk))
  | [], z1 => BR [ld 1] Rstk
  | [], z2 => inlineBL [] (bumpR (bumpR (rd 1 :: Rstk)))
  | s :: Ls, z0 =>
    match s with
    | ld 0 => sweepDL Ls z1 Rstk
    | ld (S a) =>
      match unconsR Rstk with
      | None => HaltF (ld a :: Ls)
      | Some (0, Rt) => BR (ld 1 :: ld a :: Ls) Rt
      | Some (1, Rt) => BR (ld 0 :: ld a :: Ls) (bumpR (bumpR Rt))
      | Some (S (S r), Rt) => inlineER (ld 1 :: ld a :: Ls) (rd r :: Rt)
      end
    | midL M =>
      if isEmptyL Ls then stepDLOne (midL M :: Ls) Rstk
      else
        match Rstk with
        | rd 3 :: Rt =>
          match checkSQ01 M qs0 with
          | Some qs0 => sweepDL Ls z0 (rd 3 :: midR false M :: Rt)
          | Some _   => sweepDL Ls z1 (rd 1 :: midR false M :: Rt)
          | None => stepDLOne (midL M :: Ls) (rd 3 :: Rt)
          end
        | _ => stepDLOne (midL M :: Ls) Rstk
        end
    end
  | s :: Ls, z1 =>
    match s with
    | ld 0 => sweepDL Ls z2 Rstk
    | ld 1 => sweepDL Ls z1 (rd 1 :: Rstk)
    | ld (S (S b)) => DL (ld (S b) :: Ls) (rd 1 :: Rstk)
    | midL M =>
      if isEmptyL Ls then stepDLOne (ld 0 :: midL M :: Ls) Rstk
      else
        match Rstk with
        | rd 1 :: Rt =>
          match checkSQ01 M qs1 with
          | Some qs0 => sweepDL Ls z0 (rd 3 :: midR true M :: Rt)
          | Some _   => sweepDL Ls z1 (rd 1 :: midR true M :: Rt)
          | None => stepDLOne (ld 0 :: midL M :: Ls) (rd 1 :: Rt)
          end
        | _ => stepDLOne (ld 0 :: midL M :: Ls) Rstk
        end
    end
  | s :: Ls, z2 =>
    match s with
    | ld 0 => if isEmptyL Ls then inlineBL [] (rd 3 :: bumpR Rstk) else sweepDL Ls z0 (rd 3 :: bumpR Rstk)
    | ld 1 => if isEmptyL Ls then inlineBL [] (rd 3 :: bumpR (bumpR Rstk)) else sweepDL Ls z0 (rd 3 :: bumpR (bumpR Rstk))
    | ld (S (S c)) => DL (ld 0 :: ld 0 :: ld (S c) :: Ls) (bumpR Rstk)
    | midL M => stepDLOne (ld 0 :: ld 0 :: midL M :: Ls) Rstk
    end
  end.

Fixpoint treeLe7 (t : BTree) (n : nat) : nat :=
  match t with
  | leaf _ => S n
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    let n1 := treeLe7 l n in
    if 8 <=? n1 then 8 else treeLe7 r n1
  end.

Fixpoint treeCodeR (t : BTree) (acc : N) : N :=
  match t with
  | leaf false => (2 * acc)%N
  | leaf true => (2 * acc + 1)%N
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r => treeCodeR l (treeCodeR r acc)
  end.

Fixpoint wallCodeLAux (Lstk : LStack) : N :=
  match Lstk with
  | [] => 1%N
  | ld a :: Ls =>
    if a <=? 1 then
      let sub := wallCodeLAux Ls in
      if N.eqb sub 0%N || N.leb 128%N sub then 0%N
      else (2 * sub + N.of_nat a)%N
    else 0%N
  | [midL t] => if treeLe7 t 0 <=? 7 then treeCodeR t 1%N else 0%N
  | midL _ :: _ :: _ => 0%N
  end.

Definition wallCodeL (Lstk : LStack) : N :=
  match Lstk with [] => 0%N | _ => wallCodeLAux Lstk end.

Definition finishWallDL (Lstk : LStack) (Rstk : RStack) : RawState :=
  let c := wallCodeL Lstk in
  if N.eqb c 10%N then match Rstk with rd 3 :: Rt => BR [ld 0; ld 0; ld 1] (rd 1 :: rd 3 :: Rt) | _ => DL Lstk Rstk end
  else if N.eqb c 24%N then match Rstk with rd 1 :: Rt => BR [ld 0; ld 0; ld 1] (rd 1 :: rd 3 :: Rt) | _ => DL Lstk Rstk end
  else if N.eqb c 3%N then match Rstk with rd 3 :: rd 3 :: Rt => BR [ld 0; ld 0; ld 1] (rd 1 :: rd 4 :: Rt) | _ => DL Lstk Rstk end
  else if N.eqb c 7%N then match Rstk with rd 3 :: Rt => BR [ld 0; ld 0; ld 1] (rd 3 :: bumpR Rt) | _ => DL Lstk Rstk end
  else if N.eqb c 25%N then match Rstk with rd 3 :: Rt => BR [ld 1] (rd 1 :: rd 3 :: rd 2 :: bumpR Rt) | _ => DL Lstk Rstk end
  else if N.eqb c 15%N then match Rstk with rd 3 :: rd 2 :: Rt => BR [ld 0; ld 0; ld 1] (rd 1 :: rd 4 :: rd 3 :: Rt) | _ => DL Lstk Rstk end
  else if N.eqb c 205%N then match Rstk with rd 3 :: Rt => BR [ld 0; ld 0; ld 1] (rd 5 :: rd 3 :: rd 3 :: bumpR Rt) | _ => DL Lstk Rstk end
  else DL Lstk Rstk.

Fixpoint BTree_splitOnes (t : BTree) : nat * option BTree :=
  match t with
  | leaf false => (0, Some (leaf false))
  | leaf true => (1, None)
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    let '(k1, l') := BTree_splitOnes l in
    match l' with
    | Some _ => (k1, BTree_joinOpt l' (Some r))
    | None =>
      let '(k2, r') := BTree_splitOnes r in
      (k1 + k2, r')
    end
  end.

Definition tryDLOnesCore (k : nat) (Ltail : LStack) (Rt : RStack) : option RawState :=
  match Ltail with
  | [] =>
    if 3 <=? k then
      let m := Nat.div2 (k - 1) in
      let Lnew : LStack := if Nat.odd k then [ld 1] else [ld 1; ld 1] in
      let Rtail := bumpR Rt in
      let R4 := if m <=? 1 then Rtail else rep4 (m - 2) :: Rtail in
      Some (DL Lnew (rd 3 :: rd 3 :: R4))
    else None
  | _ :: _ =>
    if 2 <=? k then
      let m := Nat.div2 k in
      let Lnew : LStack := if Nat.odd k then ld 1 :: Ltail else Ltail in
      let Rtail := bumpR Rt in
      let R4 := if m <=? 1 then Rtail else rep4 (m - 2) :: Rtail in
      Some (DL Lnew (rd 3 :: rd 3 :: R4))
    else None
  end.

Definition tryDLOnesPacked (Lp : LStack) (Rstk : RStack) : option RawState :=
  match Rstk with
  | rd 3 :: Rt =>
    match Lp with
    | midL M :: Lrest =>
      if BTree_firstBit M then
        let '(k, restOpt) := BTree_splitOnes M in
        let Ltail := match restOpt with None => Lrest | Some t => midL t :: Lrest end in
        tryDLOnesCore k Ltail Rt
      else None
    | ld 1 :: midL M :: Lrest =>
      if BTree_firstBit M then
        let '(k, restOpt) := BTree_splitOnes M in
        let Ltail := match restOpt with None => Lrest | Some t => midL t :: Lrest end in
        tryDLOnesCore (S k) Ltail Rt
      else None
    | _ => None
    end
  | _ => None
  end.

Definition tryDLOnes (Lstk : LStack) (Rstk : RStack) : option RawState :=
  tryDLOnesPacked (maybePackL Lstk) Rstk.

Definition finishTailDedup0 (Lstk : LStack) (Rstk : RStack) : RawState :=
  match stepDLBig Lstk Rstk with
  | Some (DL [ld 0; ld 1] R1) => BR [ld 1] (rd 1 :: R1)
  | Some (DL [ld 0; ld 0; ld 1] R1) => inlineBL [] (rd 3 :: bumpR (bumpR R1))
  | Some (DL L1 R1) => finishWallDL L1 R1
  | Some s1 => s1
  | None =>
    match Lstk with
    | [ld 0; ld 1] => BR [ld 1] (rd 1 :: Rstk)
    | [ld 0; ld 0; ld 1] => inlineBL [] (rd 3 :: bumpR (bumpR Rstk))
    | _ => finishWallDL Lstk Rstk
    end
  end.

Definition finishTailDedup (s : RawState) : RawState :=
  let s0 := match s with
    | DL Lstk Rstk => match tryDLOnes Lstk Rstk with Some s' => s' | None => s end
    | _ => s
    end in
  match s0 with
  | DL L1 R1 => finishTailDedup0 L1 R1
  | _ => s0
  end.

Definition doDLOnceDedup (Lstk : LStack) (Rstk : RStack) : RawState :=
  let Lp := maybePackL Lstk in
  match tryDLOnesPacked Lp Rstk with
  | Some s1 => finishTailDedup s1
  | None => finishTailDedup (sweepDL Lp z0 Rstk)
  end.

Definition doDLDedup (Lstk : LStack) (Rstk : RStack) : RawState :=
  match doDLOnceDedup Lstk Rstk with
  | DL L1 R1 => doDLOnceDedup L1 R1
  | s1 => s1
  end.

Definition brWallPrefix (Lstk : LStack) (Rstk : RStack) : LStack * RStack :=
  match Lstk with
  | [ld 0; ld 0; ld 1] =>
    match Rstk with
    | rd 1 :: rd 4 :: Rt => ([ld 1; ld 0; ld 1; ld 1; ld 0; ld 0; ld 1], bumpR Rt)
    | rd 3 :: rd 6 :: Rt => ([ld 0; ld 1; ld 0; ld 1; ld 1; ld 0; ld 0; ld 1], bumpR3 Rt)
    | _ => (Lstk, Rstk)
    end
  | [ld 1] =>
    match Rstk with
    | rd 1 :: rd 3 :: rd 2 :: rd 4 :: Rt => ([ld 0; ld 1; ld 0; ld 1; ld 1; ld 0; ld 0; ld 1], bumpR6 Rt)
    | _ => (Lstk, Rstk)
    end
  | _ => (Lstk, Rstk)
  end.

Definition runBRDedup (Lstk : LStack) (Rstk : RStack) : RawState :=
  let '(L0, R0) := brWallPrefix Lstk Rstk in
  match sweepBR R0 false L0 false with
  | DL L1 R1 => doDLDedup L1 R1
  | s1 => s1
  end.

Definition stepSlim (s : RawState) : option RawState :=
  match s with
  | HaltF _ => None
  | ER Lstk Rstk =>
    match inlineER Lstk Rstk with
    | DL L1 R1 =>
      match doDLDedup L1 R1 with
      | BR L2 R2 => Some (runBRDedup L2 R2)
      | s2 => Some s2
      end
    | BR L1 R1 => Some (runBRDedup L1 R1)
    | s1 => Some s1
    end
  | DL Lstk Rstk =>
    match doDLDedup Lstk Rstk with
    | BR L2 R2 => Some (runBRDedup L2 R2)
    | s1 => Some s1
    end
  | BR Lstk Rstk =>
    match runBRDedup Lstk Rstk with
    | BR L2 R2 => Some (runBRDedup L2 R2)
    | s1 => Some s1
    end
  end.

Definition stepSlimOpt (os : option RawState) : option RawState :=
  match os with None => None | Some s => stepSlim s end.

Definition ck_0 : RawState := BR [ld 0] [].

(* ========================================================================== *)
(* Section 3: BTree Well-Formedness & Automaton Homomorphisms                 *)
(* ========================================================================== *)

Lemma Qs_toOpt_toQsOr (q : Qs) : QsOpt_toQsOr (Qs_toOpt q) = q.
Proof. destruct q; reflexivity. Qed.

Fixpoint BTree_toBools (t : BTree) : list bool :=
  match t with
  | leaf b => [b]
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r => BTree_toBools l ++ BTree_toBools r
  end.

Definition BTree_toDigits (t : BTree) : list nat :=
  List.map bitNat (BTree_toBools t).

Fixpoint WFTree (t : BTree) : Prop :=
  match t with
  | leaf _ => True
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ l r =>
    WFTree l /\ WFTree r /\
    (forall q : QsOpt, sQAt t q = sQAt r (sQAt l q)) /\
    (forall q : QaOpt, aQAt t q = aQAt r (aQAt l q))
  end.

Definition WFOptTree (ot : option BTree) : Prop :=
  match ot with None => True | Some t => WFTree t end.

Definition optToBools (ot : option BTree) : list bool :=
  match ot with None => [] | Some t => BTree_toBools t end.

Lemma sQAt_dead (t : BTree) : sQAt t odead = odead.
Proof. destruct t as [[|] |]; reflexivity. Qed.

Lemma aQAt_dead (t : BTree) : aQAt t oadead = oadead.
Proof. destruct t as [[|] |]; reflexivity. Qed.

Lemma mk_sQAt (l r : BTree) (q : QsOpt) :
  sQAt (BTree_mk l r) q = sQAt r (sQAt l q).
Proof.
  destruct l as [[|] | lh ls0 ls1 ls2 ls3 ls4 ls5 ls6 ls7 la0 la1 la2 la3 ll lr].
  - destruct r as [[|] | rh rs0 rs1 rs2 rs3 rs4 rs5 rs6 rs7 ra0 ra1 ra2 ra3 rl rr];
      destruct q; reflexivity.
  - destruct r as [[|] | rh rs0 rs1 rs2 rs3 rs4 rs5 rs6 rs7 ra0 ra1 ra2 ra3 rl rr];
      destruct q; reflexivity.
  - destruct r as [[|] | rh rs0 rs1 rs2 rs3 rs4 rs5 rs6 rs7 ra0 ra1 ra2 ra3 rl rr].
    + destruct q; cbn [BTree_mk sQAt];
        first [destruct ls0 | destruct ls1 | destruct ls2 | destruct ls3
              | destruct ls4 | destruct ls5 | destruct ls6 | destruct ls7 | idtac];
        reflexivity.
    + destruct q; cbn [BTree_mk sQAt];
        first [destruct ls0 | destruct ls1 | destruct ls2 | destruct ls3
              | destruct ls4 | destruct ls5 | destruct ls6 | destruct ls7 | idtac];
        reflexivity.
    + destruct q; reflexivity.
Qed.

Lemma mk_aQAt (l r : BTree) (q : QaOpt) :
  aQAt (BTree_mk l r) q = aQAt r (aQAt l q).
Proof.
  destruct l as [[|] | lh ls0 ls1 ls2 ls3 ls4 ls5 ls6 ls7 la0 la1 la2 la3 ll lr].
  - destruct r as [[|] | rh rs0 rs1 rs2 rs3 rs4 rs5 rs6 rs7 ra0 ra1 ra2 ra3 rl rr];
      destruct q; reflexivity.
  - destruct r as [[|] | rh rs0 rs1 rs2 rs3 rs4 rs5 rs6 rs7 ra0 ra1 ra2 ra3 rl rr];
      destruct q; reflexivity.
  - destruct r as [[|] | rh rs0 rs1 rs2 rs3 rs4 rs5 rs6 rs7 ra0 ra1 ra2 ra3 rl rr].
    + destruct q; cbn [BTree_mk aQAt];
        first [destruct la0 | destruct la1 | destruct la2 | destruct la3 | idtac];
        reflexivity.
    + destruct q; cbn [BTree_mk aQAt];
        first [destruct la0 | destruct la1 | destruct la2 | destruct la3 | idtac];
        reflexivity.
    + destruct q; reflexivity.
Qed.

Lemma toBools_mk (l r : BTree) :
  BTree_toBools (BTree_mk l r) = BTree_toBools l ++ BTree_toBools r.
Proof.
  destruct l as [[|] |]; destruct r as [[|] |]; reflexivity.
Qed.

Lemma wf_mk {l r : BTree} (hl : WFTree l) (hr : WFTree r) :
  WFTree (BTree_mk l r).
Proof.
  pose proof (mk_sQAt l r) as hs.
  pose proof (mk_aQAt l r) as ha.
  destruct l as [[|] |]; destruct r as [[|] |];
    exact (conj hl (conj hr (conj hs ha))).
Qed.

Lemma wf_balance {l r : BTree} (hl : WFTree l) (hr : WFTree r) :
  WFTree (BTree_balance l r).
Proof.
  unfold BTree_balance.
  destruct (nat_gt1 (BTree_h l) (BTree_h r)).
  - destruct l as [| lh ? ? ? ? ? ? ? ? ? ? ? ? ll lr].
    + exact (wf_mk hl hr).
    + destruct hl as [hll [hlr _]].
      destruct (nat_ge (BTree_h ll) (BTree_h lr)).
      * exact (wf_mk hll (wf_mk hlr hr)).
      * destruct lr as [| ? ? ? ? ? ? ? ? ? ? ? ? ? lrl lrr].
        -- exact (wf_mk hll (wf_mk hlr hr)).
        -- destruct hlr as [hlrl [hlrr _]].
           exact (wf_mk (wf_mk hll hlrl) (wf_mk hlrr hr)).
  - destruct (nat_gt1 (BTree_h r) (BTree_h l)).
    + destruct r as [| rh ? ? ? ? ? ? ? ? ? ? ? ? rl rr].
      * exact (wf_mk hl hr).
      * destruct hr as [hrl [hrr _]].
        destruct (nat_ge (BTree_h rr) (BTree_h rl)).
        -- exact (wf_mk (wf_mk hl hrl) hrr).
        -- destruct rl as [| ? ? ? ? ? ? ? ? ? ? ? ? ? rll rlr].
           ++ exact (wf_mk (wf_mk hl hrl) hrr).
           ++ destruct hrl as [hrll [hrlr _]].
              exact (wf_mk (wf_mk hl hrll) (wf_mk hrlr hrr)).
    + exact (wf_mk hl hr).
Qed.

Lemma toBools_balance (l r : BTree) :
  BTree_toBools (BTree_balance l r) = BTree_toBools l ++ BTree_toBools r.
Proof.
  unfold BTree_balance.
  destruct (nat_gt1 (BTree_h l) (BTree_h r)).
  - destruct l as [| ? ? ? ? ? ? ? ? ? ? ? ? ? ll lr]; [apply toBools_mk |].
    destruct (nat_ge (BTree_h ll) (BTree_h lr)).
    + rewrite !toBools_mk. cbn [BTree_toBools]. rewrite app_assoc. reflexivity.
    + destruct lr as [| ? ? ? ? ? ? ? ? ? ? ? ? ? lrl lrr];
        rewrite !toBools_mk; cbn [BTree_toBools]; rewrite !app_assoc; reflexivity.
  - destruct (nat_gt1 (BTree_h r) (BTree_h l)).
    + destruct r as [| ? ? ? ? ? ? ? ? ? ? ? ? ? rl rr]; [apply toBools_mk |].
      destruct (nat_ge (BTree_h rr) (BTree_h rl)).
      * rewrite !toBools_mk. cbn [BTree_toBools]. rewrite app_assoc. reflexivity.
      * destruct rl as [| ? ? ? ? ? ? ? ? ? ? ? ? ? rll rlr];
          rewrite !toBools_mk; cbn [BTree_toBools]; rewrite !app_assoc; reflexivity.
    + apply toBools_mk.
Qed.

Lemma toBools_joinRight (l r : BTree) :
  BTree_toBools (BTree_joinRight l r) = BTree_toBools l ++ BTree_toBools r.
Proof.
  induction l as [b | h ? ? ? ? ? ? ? ? ? ? ? ? ll _ lr ihr]; cbn [BTree_joinRight].
  - apply toBools_mk.
  - destruct (nat_gt1 h (BTree_h r)).
    + rewrite toBools_balance, ihr. cbn [BTree_toBools]. rewrite app_assoc. reflexivity.
    + apply toBools_mk.
Qed.

Lemma toBools_joinLeft (l r : BTree) :
  BTree_toBools (BTree_joinLeft l r) = BTree_toBools l ++ BTree_toBools r.
Proof.
  induction r as [b | h ? ? ? ? ? ? ? ? ? ? ? ? rl ihrl rr _]; cbn [BTree_joinLeft].
  - apply toBools_mk.
  - destruct (nat_gt1 h (BTree_h l)).
    + rewrite toBools_balance, ihrl. cbn [BTree_toBools]. rewrite app_assoc. reflexivity.
    + apply toBools_mk.
Qed.

Lemma toBools_join (l r : BTree) :
  BTree_toBools (BTree_join l r) = BTree_toBools l ++ BTree_toBools r.
Proof.
  unfold BTree_join.
  destruct (nat_gt3 (BTree_h l) (BTree_h r)); [apply toBools_joinRight |].
  destruct (nat_gt3 (BTree_h r) (BTree_h l)); [apply toBools_joinLeft | apply toBools_mk].
Qed.

Lemma wf_joinRight {l r : BTree} (hl : WFTree l) (hr : WFTree r) :
  WFTree (BTree_joinRight l r).
Proof.
  induction l as [b | h ? ? ? ? ? ? ? ? ? ? ? ? ll _ lr ihr]; cbn [BTree_joinRight].
  - exact (wf_mk hl hr).
  - destruct (nat_gt1 h (BTree_h r)).
    + destruct hl as [hll [hlr _]]. exact (wf_balance hll (ihr hlr)).
    + exact (wf_mk hl hr).
Qed.

Lemma wf_joinLeft {l r : BTree} (hl : WFTree l) (hr : WFTree r) :
  WFTree (BTree_joinLeft l r).
Proof.
  induction r as [b | h ? ? ? ? ? ? ? ? ? ? ? ? rl ihrl rr _]; cbn [BTree_joinLeft].
  - exact (wf_mk hl hr).
  - destruct (nat_gt1 h (BTree_h l)).
    + destruct hr as [hrl [hrr _]]. exact (wf_balance (ihrl hrl) hrr).
    + exact (wf_mk hl hr).
Qed.

Lemma wf_join {l r : BTree} (hl : WFTree l) (hr : WFTree r) :
  WFTree (BTree_join l r).
Proof.
  unfold BTree_join.
  destruct (nat_gt3 (BTree_h l) (BTree_h r)); [exact (wf_joinRight hl hr) |].
  destruct (nat_gt3 (BTree_h r) (BTree_h l)); [exact (wf_joinLeft hl hr) | exact (wf_mk hl hr)].
Qed.

Lemma wf_joinOpt {l r : option BTree} (hl : WFOptTree l) (hr : WFOptTree r) :
  WFOptTree (BTree_joinOpt l r).
Proof.
  destruct l as [tl |]; [| exact hr].
  destruct r as [tr |]; [exact (wf_join hl hr) | exact hl].
Qed.

Lemma toBools_joinOpt (l r : option BTree) :
  optToBools (BTree_joinOpt l r) = optToBools l ++ optToBools r.
Proof.
  destruct l as [tl |]; destruct r as [tr |]; cbn [BTree_joinOpt optToBools].
  - apply toBools_join.
  - rewrite app_nil_r. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma popFront_spec {t : BTree} (ht : WFTree t) :
  let res := BTree_popFront t in
  WFOptTree (snd res) /\ BTree_toBools t = fst res :: optToBools (snd res).
Proof.
  induction t as [b | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r _]; cbn [BTree_popFront].
  - split; [exact I | reflexivity].
  - destruct ht as [hl [hr _]].
    specialize (ihl hl).
    destruct (BTree_popFront l) as [b [l' |]]; cbn [fst snd optToBools] in *.
    + split; [exact (wf_balance (proj1 ihl) hr) |].
      cbn [BTree_toBools]. rewrite toBools_balance, (proj2 ihl). reflexivity.
    + split; [exact hr | cbn [BTree_toBools]; rewrite (proj2 ihl); reflexivity].
Qed.

Lemma popBack_spec {t : BTree} (ht : WFTree t) :
  let res := BTree_popBack t in
  WFOptTree (fst res) /\ BTree_toBools t = optToBools (fst res) ++ [snd res].
Proof.
  induction t as [b | ? ? ? ? ? ? ? ? ? ? ? ? ? l _ r ihr]; cbn [BTree_popBack].
  - split; [exact I | reflexivity].
  - destruct ht as [hl [hr _]].
    specialize (ihr hr).
    destruct (BTree_popBack r) as [[r' |] b]; cbn [fst snd optToBools] in *.
    + split; [exact (wf_balance hl (proj1 ihr)) |].
      cbn [BTree_toBools]. rewrite toBools_balance, (proj2 ihr), app_assoc. reflexivity.
    + split; [exact hl | cbn [BTree_toBools]; rewrite (proj2 ihr); reflexivity].
Qed.

Lemma splitValidS_spec (q : Qs) {t : BTree} (ht : WFTree t) :
  let res := BTree_splitValidS q t in
  WFOptTree (fst res) /\ WFOptTree (snd res) /\
  BTree_toBools t = optToBools (fst res) ++ optToBools (snd res).
Proof.
  revert q.
  induction t as [b | h q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 l ihl r ihr]; intro q;
    cbn [BTree_splitValidS].
  - destruct (QsOpt_isLive (sQAt (leaf b) (Qs_toOpt q)));
      cbn [fst snd optToBools]; repeat split; try rewrite app_nil_r; reflexivity.
  - destruct (QsOpt_isLive (sQAt (node h q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 l r) (Qs_toOpt q))).
    + cbn [fst snd optToBools]. refine (conj ht (conj I _)). rewrite app_nil_r. reflexivity.
    + destruct ht as [hl [hr _]].
      destruct (QsOpt_isLive (sQAt l (Qs_toOpt q))).
      * specialize (ihr hr (QsOpt_toQsOr (sQAt l (Qs_toOpt q)))).
        destruct (BTree_splitValidS (QsOpt_toQsOr (sQAt l (Qs_toOpt q))) r) as [pr2 sr2].
        destruct ihr as [hp2 [hs2 hbits]]. cbn [fst snd] in *.
        refine (conj (wf_joinOpt (l := Some l) hl hp2) (conj hs2 _)).
        rewrite toBools_joinOpt, <- app_assoc. cbn [BTree_toBools optToBools].
        rewrite hbits. reflexivity.
      * specialize (ihl hl q).
        destruct (BTree_splitValidS q l) as [pr1 sr1].
        destruct ihl as [hp1 [hs1 hbits]]. cbn [fst snd] in *.
        refine (conj hp1 (conj (wf_joinOpt (r := Some r) hs1 hr) _)).
        rewrite toBools_joinOpt, app_assoc. cbn [BTree_toBools optToBools].
        rewrite hbits. reflexivity.
Qed.

Lemma splitValidA_spec (q : Qa) {t : BTree} (ht : WFTree t) :
  let res := BTree_splitValidA q t in
  WFOptTree (fst res) /\ WFOptTree (snd res) /\
  BTree_toBools t = optToBools (fst res) ++ optToBools (snd res).
Proof.
  revert q.
  induction t as [b | h q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 l ihl r ihr]; intro q;
    cbn [BTree_splitValidA].
  - destruct (QaOpt_isLive (aQAt (leaf b) (Qa_toOpt q)));
      cbn [fst snd optToBools]; repeat split; try rewrite app_nil_r; reflexivity.
  - destruct (QaOpt_isLive (aQAt (node h q0 q1 q2 q3 q4 q5 q6 q7 p0 p1 p2 p3 l r) (Qa_toOpt q))).
    + cbn [fst snd optToBools]. refine (conj ht (conj I _)). rewrite app_nil_r. reflexivity.
    + destruct ht as [hl [hr _]].
      destruct (QaOpt_isLive (aQAt l (Qa_toOpt q))).
      * specialize (ihr hr (QaOpt_toQaOr (aQAt l (Qa_toOpt q)))).
        destruct (BTree_splitValidA (QaOpt_toQaOr (aQAt l (Qa_toOpt q))) r) as [pr2 sr2].
        destruct ihr as [hp2 [hs2 hbits]]. cbn [fst snd] in *.
        refine (conj (wf_joinOpt (l := Some l) hl hp2) (conj hs2 _)).
        rewrite toBools_joinOpt, <- app_assoc. cbn [BTree_toBools optToBools].
        rewrite hbits. reflexivity.
      * specialize (ihl hl q).
        destruct (BTree_splitValidA q l) as [pr1 sr1].
        destruct ihl as [hp1 [hs1 hbits]]. cbn [fst snd] in *.
        refine (conj hp1 (conj (wf_joinOpt (r := Some r) hs1 hr) _)).
        rewrite toBools_joinOpt, app_assoc. cbn [BTree_toBools optToBools].
        rewrite hbits. reflexivity.
Qed.

Lemma splitOnes_spec {t : BTree} (ht : WFTree t) :
  let res := BTree_splitOnes t in
  WFOptTree (snd res) /\
  BTree_toBools t = repeat true (fst res) ++ optToBools (snd res).
Proof.
  induction t as [[|] | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r ihr]; cbn [BTree_splitOnes].
  - split; [exact I | reflexivity].
  - split; [exact I | reflexivity].
  - destruct ht as [hl [hr _]].
    specialize (ihl hl).
    destruct (BTree_splitOnes l) as [k1 [tl |]]; cbn [fst snd] in *.
    + destruct ihl as [htl hbl].
      split; [exact (wf_joinOpt (l := Some tl) (r := Some r) htl hr) |].
      cbn [BTree_toBools BTree_joinOpt optToBools] in *.
      rewrite toBools_join, hbl, app_assoc. reflexivity.
    + specialize (ihr hr).
      destruct (BTree_splitOnes r) as [k2 r']; cbn [fst snd] in *.
      destruct ihl as [_ hbl]. destruct ihr as [hr' hbr].
      cbn [optToBools] in hbl. rewrite app_nil_r in hbl.
      split; [exact hr' |].
      cbn [BTree_toBools]. rewrite hbl, hbr, repeat_app, app_assoc. reflexivity.
Qed.

Lemma toBools_nonempty (t : BTree) : BTree_toBools t <> [].
Proof.
  induction t as [b | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r _]; cbn [BTree_toBools].
  - discriminate.
  - intro hnil. apply app_eq_nil in hnil. exact (ihl (proj1 hnil)).
Qed.

Fixpoint runS (q : Qs) (xs : list bool) : option Qs :=
  match xs with
  | [] => Some q
  | b :: xs =>
    match stepSNext q b with
    | None => None
    | Some q' => runS q' xs
    end
  end.

Fixpoint runA (q : Qa) (xs : list bool) : option Qa :=
  match xs with
  | [] => Some q
  | b :: xs =>
    match stepANext q b with
    | None => None
    | Some q' => runA q' xs
    end
  end.

Lemma runS_append (q : Qs) (xs ys : list bool) :
  runS q (xs ++ ys) =
    match runS q xs with
    | None => None
    | Some q1 => runS q1 ys
    end.
Proof.
  revert q. induction xs as [| b xs ih]; intro q; cbn [app runS].
  - reflexivity.
  - destruct (stepSNext q b) as [q' |]; [exact (ih q') | reflexivity].
Qed.

Lemma runA_append (q : Qa) (xs ys : list bool) :
  runA q (xs ++ ys) =
    match runA q xs with
    | None => None
    | Some q1 => runA q1 ys
    end.
Proof.
  revert q. induction xs as [| b xs ih]; intro q; cbn [app runA].
  - reflexivity.
  - destruct (stepANext q b) as [q' |]; [exact (ih q') | reflexivity].
Qed.

Lemma tree_sQAt_eq {t : BTree} (ht : WFTree t) (q : Qs) :
  sQAt t (Qs_toOpt q) = match runS q (BTree_toBools t) with None => odead | Some q' => Qs_toOpt q' end.
Proof.
  revert q. induction t as [[|] | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r ihr]; intro q.
  - destruct q; reflexivity.
  - destruct q; reflexivity.
  - destruct ht as [hl [hr [hs _]]].
    rewrite hs, (ihl hl q). cbn [BTree_toBools]. rewrite runS_append.
    destruct (runS q (BTree_toBools l)) as [q1 |].
    + exact (ihr hr q1).
    + exact (sQAt_dead r).
Qed.

Lemma tree_aQAt_eq {t : BTree} (ht : WFTree t) (q : Qa) :
  aQAt t (Qa_toOpt q) = match runA q (BTree_toBools t) with None => oadead | Some q' => Qa_toOpt q' end.
Proof.
  revert q. induction t as [[|] | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r ihr]; intro q.
  - destruct q; reflexivity.
  - destruct q; reflexivity.
  - destruct ht as [hl [hr [_ ha]]].
    rewrite ha, (ihl hl q). cbn [BTree_toBools]. rewrite runA_append.
    destruct (runA q (BTree_toBools l)) as [q1 |].
    + exact (ihr hr q1).
    + exact (aQAt_dead r).
Qed.

Lemma emitSList_append (q : Qs) (xs ys : list bool) {q1 : Qs}
    (h1 : runS q xs = Some q1) :
  emitSList q (xs ++ ys) = emitSList q1 ys ++ emitSList q xs.
Proof.
  revert q h1. induction xs as [| b xs ih]; intros q h1; cbn [runS] in h1.
  - injection h1 as <-. cbn [app emitSList]. rewrite app_nil_r. reflexivity.
  - destruct (stepSNext q b) as [qb |] eqn:hb; [| discriminate].
    cbn [app emitSList]. rewrite hb, (ih qb h1), app_assoc. reflexivity.
Qed.

Lemma emitAList_append (q : Qa) (xs ys : list bool) {q1 : Qa}
    (h1 : runA q xs = Some q1) :
  emitAList q (xs ++ ys) = emitAList q1 ys ++ emitAList q xs.
Proof.
  revert q h1. induction xs as [| b xs ih]; intros q h1; cbn [runA] in h1.
  - injection h1 as <-. cbn [app emitAList]. rewrite app_nil_r. reflexivity.
  - destruct (stepANext q b) as [qb |] eqn:hb; [| discriminate].
    cbn [app emitAList]. rewrite hb, (ih qb h1), app_assoc. reflexivity.
Qed.

Lemma runS_s01_nonempty (q0 : Qs) (ys : list bool) (qf : Qs)
    (hne : ys <> []) (hr : runS q0 ys = Some qf) (hqf : qf = qs0 \/ qf = qs1) :
  emitSList q0 ys <> [].
Proof.
  revert q0 hne hr. induction ys as [| b ys ih]; intros q0 hne hr.
  - contradiction.
  - cbn [runS] in hr. destruct (stepSNext q0 b) as [qb |] eqn:hb; [| discriminate].
    cbn [emitSList]. rewrite hb.
    destruct ys as [| b' ys'].
    + cbn [runS] in hr. injection hr as <-.
      destruct q0, b; cbn [stepSNext] in hb; try discriminate;
        injection hb as <-; cbn [emitSBit app];
        destruct hqf as [h | h]; discriminate.
    + intro heq. apply app_eq_nil in heq.
      exact (ih qb ltac:(discriminate) hr (proj1 heq)).
Qed.

Definition isS01 (q : Qs) : bool :=
  match q with qs0 | qs1 => true | _ => false end.

Lemma isS01_iff (q : Qs) : isS01 q = true <-> (q = qs0 \/ q = qs1).
Proof.
  destruct q; cbn; split; intro h;
    try reflexivity; try (left; reflexivity); try (right; reflexivity);
    try discriminate; destruct h; discriminate.
Qed.

Definition isS01Opt (oq : option Qs) : bool :=
  match oq with Some q => isS01 q | None => false end.

Definition check_s_return_le5_one (q0 : Qs) (b1 b2 b3 b4 b5 : bool) : bool :=
  match runS q0 [b1; b2; b3; b4; b5] with
  | None => true
  | Some q5 =>
    if isS01 q5 then
      isS01 q0 || isS01Opt (stepSNext q0 b1) || isS01Opt (runS q0 [b1; b2])
      || isS01Opt (runS q0 [b1; b2; b3]) || isS01Opt (runS q0 [b1; b2; b3; b4])
    else true
  end.

Lemma s_return_le5_bool (q0 : Qs) (b1 b2 b3 b4 b5 : bool) :
  check_s_return_le5_one q0 b1 b2 b3 b4 b5 = true.
Proof.
  destruct q0, b1, b2, b3, b4, b5; reflexivity.
Qed.

Definition isA0 (q : Qa) : bool :=
  match q with qa0 => true | _ => false end.

Definition isA0Opt (oq : option Qa) : bool :=
  match oq with Some q => isA0 q | None => false end.

Definition check_a_return_le4_one (q0 : Qa) (b1 b2 b3 b4 : bool) : bool :=
  match runA q0 [b1; b2; b3; b4] with
  | None => true
  | Some q4 =>
    if isA0 q4 then
      isA0 q0 || isA0Opt (stepANext q0 b1) || isA0Opt (runA q0 [b1; b2])
      || isA0Opt (runA q0 [b1; b2; b3])
    else true
  end.

Lemma a_return_le4_bool (q0 : Qa) (b1 b2 b3 b4 : bool) :
  check_a_return_le4_one q0 b1 b2 b3 b4 = true.
Proof.
  destruct q0, b1, b2, b3, b4; reflexivity.
Qed.

(* ========================================================================== *)
(* Section 4: Stack Encodings & Elementary Raw TM Rules                       *)
(* ========================================================================== *)

Definition expandSegL (s : SegL) : list nat :=
  match s with
  | ld v => [v]
  | midL t => BTree_toDigits t
  end.

Fixpoint expandL (Lstk : LStack) : list nat :=
  match Lstk with
  | [] => []
  | s :: ss => expandSegL s ++ expandL ss
  end.

Definition expandSegR (s : SegR) : list nat :=
  match s with
  | rd v => [v]
  | midR q t => emitSList (qsOfBool q) (BTree_toBools t)
  | midRA0 t => emitAList qa0 (BTree_toBools t) ++ [3]
  | rep4 k => repeat 4 (S k)
  end.

Fixpoint expandR (Rstk : RStack) : list nat :=
  match Rstk with
  | [] => []
  | s :: ss => expandSegR s ++ expandR ss
  end.

Definition WFSegL (s : SegL) : Prop :=
  match s with ld _ => True | midL t => WFTree t end.

Fixpoint WFL (Lstk : LStack) : Prop :=
  match Lstk with [] => True | s :: ss => WFSegL s /\ WFL ss end.

Definition WFSegR (s : SegR) : Prop :=
  match s with
  | rd _ => True
  | midR q t => WFTree t /\ exists qf, runS (qsOfBool q) (BTree_toBools t) = Some qf /\ (qf = qs0 \/ qf = qs1)
  | midRA0 t => WFTree t /\ runA qa0 (BTree_toBools t) = Some qa0
  | rep4 _ => True
  end.

Fixpoint WFR (Rstk : RStack) : Prop :=
  match Rstk with [] => True | s :: ss => WFSegR s /\ WFR ss end.

Definition WFRaw (s : RawState) : Prop :=
  match s with
  | BR Lstk Rstk | DL Lstk Rstk | ER Lstk Rstk => WFL Lstk /\ WFR Rstk
  | HaltF Lstk => WFL Lstk
  end.

Fixpoint encWord (xs : list nat) : side :=
  match xs with
  | [] => 0inf
  | a :: xr => repSym S1 (S a) (S0 >> encWord xr)
  end.

Definition rawBump (xs : list nat) : list nat :=
  match xs with [] => [0] | a :: xr => S a :: xr end.

Lemma encWord_rawBump (xs : list nat) :
  encWord (rawBump xs) = S1 >> encWord xs.
Proof.
  destruct xs as [| a xr].
  - cbn [rawBump encWord repSym]. rewrite zero_cons_0inf. reflexivity.
  - reflexivity.
Qed.

Inductive RawMode : Type := rmBR | rmDL | rmBL | rmER | rmHaltF.

Definition encodeRawMode (m : RawMode) (Ls Rs : list nat) : Q * tape :=
  match m with
  | rmBR => encWord Ls {{B}}> encWord Rs
  | rmDL => encWord Ls <{{D}} encWord Rs
  | rmBL => encWord Ls <{{B}} encWord Rs
  | rmER => encWord Ls {{E}}> encWord Rs
  | rmHaltF => (S0 >> encWord Ls) {{F}}> 0inf
  end.

Definition encodeRaw (s : RawState) : Q * tape :=
  match s with
  | BR Lstk Rstk => encodeRawMode rmBR (expandL Lstk) (expandR Rstk)
  | DL Lstk Rstk => encodeRawMode rmDL (expandL Lstk) (expandR Rstk)
  | ER Lstk Rstk => encodeRawMode rmER (expandL Lstk) (expandR Rstk)
  | HaltF Lstk => encodeRawMode rmHaltF (expandL Lstk) []
  end.

Ltac prep_raw :=
  unfold encodeRawMode;
  repeat (cbn [encWord repSym]; try rewrite encWord_rawBump);
  repeat rewrite zero_cons_0inf.

Lemma init_to_cfg_BR : c0 -[ tm ]->+ encodeRawMode rmBR [0] [].
Proof.
  unfold c0, tape0. prep_raw. run_steps.
Qed.

Lemma rule_BR_nil_nil : encodeRawMode rmBR [] [] -[ tm ]->* encodeRawMode rmBR [1] [].
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BR_0_nil : encodeRawMode rmBR [0] [] -[ tm ]->* encodeRawMode rmDL [] [1].
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BR_00_nil (Ls : list nat) :
  encodeRawMode rmBR (0 :: 0 :: Ls) [] -[ tm ]->* encodeRawMode rmBL Ls [3; 0].
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BR_0s_nil (b : nat) (Ls : list nat) :
  encodeRawMode rmBR (0 :: S b :: Ls) [] -[ tm ]->* encodeRawMode rmER (b :: Ls) [3].
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BR_s_nil (a : nat) (Ls : list nat) :
  encodeRawMode rmBR (S a :: Ls) [] -[ tm ]->* encodeRawMode rmDL (a :: Ls) [1].
Proof. apply p_to_s. destruct a; prep_raw; run_steps. Qed.

Lemma rule_BR_0_halt (Ls : list nat) :
  encodeRawMode rmBR Ls [0] -[ tm ]->* encodeRawMode rmHaltF (rawBump Ls) [].
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BR_00_R (Ls Rs : list nat) :
  encodeRawMode rmBR Ls (0 :: 0 :: Rs) -[ tm ]->* encodeRawMode rmBR (1 :: rawBump Ls) Rs.
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BR_01_R (Ls Rs : list nat) :
  encodeRawMode rmBR Ls (0 :: 1 :: Rs) -[ tm ]->*
  encodeRawMode rmBR (0 :: rawBump Ls) (rawBump (rawBump Rs)).
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BR_0g2_R (Ls Rs : list nat) (d : nat) :
  encodeRawMode rmBR Ls (0 :: S (S d) :: Rs) -[ tm ]->*
  encodeRawMode rmER (1 :: rawBump Ls) (d :: Rs).
Proof. apply p_to_s. destruct d; prep_raw; run_steps. Qed.

Lemma rule_BR_sR (Ls Rs : list nat) (d : nat) :
  encodeRawMode rmBR Ls (S d :: Rs) -[ tm ]->* encodeRawMode rmDL (rawBump Ls) (d :: Rs).
Proof. apply p_to_s. destruct d; prep_raw; run_steps. Qed.

Lemma rule_DL_nil (Rs : list nat) :
  encodeRawMode rmDL [] Rs -[ tm ]->* encodeRawMode rmBL [] (rawBump (rawBump Rs)).
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_DL_0_nil (Rs : list nat) :
  encodeRawMode rmDL [0] Rs -[ tm ]->* encodeRawMode rmBR [1] Rs.
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_DL_00_nil (Rs : list nat) :
  encodeRawMode rmDL [0; 0] Rs -[ tm ]->* encodeRawMode rmDL [] (1 :: Rs).
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_DL_000 (Ls Rs : list nat) :
  encodeRawMode rmDL (0 :: 0 :: 0 :: Ls) Rs -[ tm ]->* encodeRawMode rmBL Ls (3 :: rawBump Rs).
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_DL_00s (c : nat) (Ls Rs : list nat) :
  encodeRawMode rmDL (0 :: 0 :: S c :: Ls) Rs -[ tm ]->* encodeRawMode rmER (c :: Ls) (3 :: Rs).
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_DL_0s (b : nat) (Ls Rs : list nat) :
  encodeRawMode rmDL (0 :: S b :: Ls) Rs -[ tm ]->* encodeRawMode rmDL (b :: Ls) (1 :: Rs).
Proof. apply p_to_s. destruct b; prep_raw; run_steps. Qed.

Lemma rule_DL_s_nil (a : nat) (Ls : list nat) :
  encodeRawMode rmDL (S a :: Ls) [] -[ tm ]->* encodeRawMode rmBL (a :: Ls) [].
Proof. apply p_to_s. destruct a; prep_raw; run_steps. Qed.

Lemma rule_DL_s_0 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmDL (S a :: Ls) (0 :: Rs) -[ tm ]->* encodeRawMode rmBR (1 :: a :: Ls) Rs.
Proof. apply p_to_s. destruct a; prep_raw; run_steps. Qed.

Lemma rule_DL_s_1 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmDL (S a :: Ls) (1 :: Rs) -[ tm ]->*
  encodeRawMode rmBR (0 :: a :: Ls) (rawBump (rawBump Rs)).
Proof. apply p_to_s. destruct a; prep_raw; run_steps. Qed.

Lemma rule_DL_s_g2 (a d : nat) (Ls Rs : list nat) :
  encodeRawMode rmDL (S a :: Ls) (S (S d) :: Rs) -[ tm ]->*
  encodeRawMode rmER (1 :: a :: Ls) (d :: Rs).
Proof. apply p_to_s. destruct a, d; prep_raw; run_steps. Qed.

Lemma rule_BL_nil_nil : encodeRawMode rmBL [] [] -[ tm ]->* encodeRawMode rmBR [1] [].
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BL_nil_0 (Rs : list nat) :
  encodeRawMode rmBL [] (0 :: Rs) -[ tm ]->* encodeRawMode rmBR [0] (rawBump (rawBump Rs)).
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_BL_nil_s (d : nat) (Rs : list nat) :
  encodeRawMode rmBL [] (S d :: Rs) -[ tm ]->* encodeRawMode rmER [1] (d :: Rs).
Proof. apply p_to_s. destruct d; prep_raw; run_steps. Qed.

Lemma rule_BL_cons_nil_halt (a : nat) (Ls : list nat) :
  encodeRawMode rmBL (a :: Ls) [] -[ tm ]->* encodeRawMode rmHaltF (a :: Ls) [].
Proof. apply p_to_s. destruct a; prep_raw; run_steps. Qed.

Lemma rule_BL_cons_cons (a d : nat) (Ls Rs : list nat) :
  encodeRawMode rmBL (a :: Ls) (d :: Rs) -[ tm ]->* encodeRawMode rmDL (a :: Ls) (d :: Rs).
Proof. apply p_to_s. destruct a, d; prep_raw; run_steps. Qed.

Lemma rule_ER_nil (Ls : list nat) :
  encodeRawMode rmER Ls [] -[ tm ]->* encodeRawMode rmBL Ls [0].
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_ER_0 (Ls Rs : list nat) :
  encodeRawMode rmER Ls (0 :: Rs) -[ tm ]->* encodeRawMode rmBR (0 :: Ls) Rs.
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_ER_1 (Ls Rs : list nat) :
  encodeRawMode rmER Ls (1 :: Rs) -[ tm ]->* encodeRawMode rmBL (0 :: Ls) (rawBump Rs).
Proof. apply p_to_s. prep_raw. run_steps. Qed.

Lemma rule_ER_g2 (d : nat) (Ls Rs : list nat) :
  encodeRawMode rmER Ls (S (S d) :: Rs) -[ tm ]->* encodeRawMode rmER (0 :: Ls) (d :: Rs).
Proof. apply p_to_s. destruct d; prep_raw; run_steps. Qed.

(* ========================================================================== *)
(* Section 5: Stack Primitives Soundness                                      *)
(* ========================================================================== *)

Lemma wf_pushLBit (b : bool) {Lstk : LStack} (h : WFL Lstk) : WFL (pushLBit b Lstk).
Proof. exact (conj I h). Qed.

Lemma expandL_pushLBit (b : bool) (Lstk : LStack) :
  expandL (pushLBit b Lstk) = bitNat b :: expandL Lstk.
Proof. reflexivity. Qed.

Lemma wf_leafF : WFTree tLeafF. Proof. exact I. Qed.
Lemma wf_leafT : WFTree tLeafT. Proof. exact I. Qed.
Lemma wf_tree2_00 : WFTree tree2_00. Proof. exact (wf_mk wf_leafF wf_leafF). Qed.
Lemma wf_tree2_01 : WFTree tree2_01. Proof. exact (wf_mk wf_leafF wf_leafT). Qed.
Lemma wf_tree2_10 : WFTree tree2_10. Proof. exact (wf_mk wf_leafT wf_leafF). Qed.
Lemma wf_tree2_11 : WFTree tree2_11. Proof. exact (wf_mk wf_leafT wf_leafT). Qed.

Lemma tree4Of_spec (a b c d : bool) :
  WFTree (tree4Of a b c d) /\ BTree_toBools (tree4Of a b c d) = [a; b; c; d].
Proof.
  destruct a, b, c, d; split;
    first [exact (wf_mk wf_tree2_00 wf_tree2_00) | exact (wf_mk wf_tree2_00 wf_tree2_01)
          | exact (wf_mk wf_tree2_00 wf_tree2_10) | exact (wf_mk wf_tree2_00 wf_tree2_11)
          | exact (wf_mk wf_tree2_01 wf_tree2_00) | exact (wf_mk wf_tree2_01 wf_tree2_01)
          | exact (wf_mk wf_tree2_01 wf_tree2_10) | exact (wf_mk wf_tree2_01 wf_tree2_11)
          | exact (wf_mk wf_tree2_10 wf_tree2_00) | exact (wf_mk wf_tree2_10 wf_tree2_01)
          | exact (wf_mk wf_tree2_10 wf_tree2_10) | exact (wf_mk wf_tree2_10 wf_tree2_11)
          | exact (wf_mk wf_tree2_11 wf_tree2_00) | exact (wf_mk wf_tree2_11 wf_tree2_01)
          | exact (wf_mk wf_tree2_11 wf_tree2_10) | exact (wf_mk wf_tree2_11 wf_tree2_11)
          | reflexivity].
Qed.

Lemma tree2Of_spec {a b : nat} (ha : a <= 1) (hb : b <= 1) :
  let t2 := if a =? 0 then (if b =? 0 then tree2_00 else tree2_01)
            else (if b =? 0 then tree2_10 else tree2_11) in
  WFTree t2 /\ BTree_toDigits t2 = [a; b].
Proof.
  assert (ha' : a = 0 \/ a = 1) by lia.
  assert (hb' : b = 0 \/ b = 1) by lia.
  destruct ha' as [-> | ->]; destruct hb' as [-> | ->]; cbn.
  - exact (conj wf_tree2_00 eq_refl).
  - exact (conj wf_tree2_01 eq_refl).
  - exact (conj wf_tree2_10 eq_refl).
  - exact (conj wf_tree2_11 eq_refl).
Qed.

Lemma tree1Of_spec {a : nat} (ha : a <= 1) :
  let t1 := if a =? 0 then tLeafF else tLeafT in
  WFTree t1 /\ BTree_toDigits t1 = [a].
Proof.
  assert (ha' : a = 0 \/ a = 1) by lia.
  destruct ha' as [-> | ->]; split; (exact I || reflexivity).
Qed.

Lemma bitNat_eqb_one {a : nat} (ha : a <= 1) : bitNat (a =? 1) = a.
Proof.
  assert (ha' : a = 0 \/ a = 1) by lia.
  destruct ha' as [-> | ->]; reflexivity.
Qed.

Lemma toDigits_join (l r : BTree) :
  BTree_toDigits (BTree_join l r) = BTree_toDigits l ++ BTree_toDigits r.
Proof.
  unfold BTree_toDigits. rewrite toBools_join, map_app. reflexivity.
Qed.

Lemma peelRawTail_spec {Lstk : LStack} (acc : BTree) (hacc : WFTree acc) (hL : WFL Lstk) :
  let res := peelRawTail acc Lstk in
  WFTree (fst res) /\ WFL (snd res) /\
  BTree_toDigits acc ++ expandL Lstk = BTree_toDigits (fst res) ++ expandL (snd res).
Proof.
  destruct Lstk as [| [a | t] Ls]; cbn [peelRawTail fst snd].
  - exact (conj hacc (conj hL eq_refl)).
  - destruct Ls as [| [b | t2] Ls2].
    + destruct a as [| [| a']]; cbn [fst snd].
      * refine (conj (wf_join hacc wf_leafF) (conj (proj2 hL) _)).
        rewrite toDigits_join, <- app_assoc. reflexivity.
      * refine (conj (wf_join hacc wf_leafT) (conj (proj2 hL) _)).
        rewrite toDigits_join, <- app_assoc. reflexivity.
      * exact (conj hacc (conj hL eq_refl)).
    + assert (hpair : forall t2, WFTree t2 -> BTree_toDigits t2 = [a; b] ->
        let r := match Ls2 with
                 | ld 0 :: Ls3 => (BTree_join (BTree_join acc t2) tLeafF, Ls3)
                 | ld 1 :: Ls3 => (BTree_join (BTree_join acc t2) tLeafT, Ls3)
                 | _ => (BTree_join acc t2, Ls2)
                 end in
        WFTree (fst r) /\ WFL (snd r) /\
        BTree_toDigits acc ++ a :: b :: expandL Ls2 = BTree_toDigits (fst r) ++ expandL (snd r)).
      { intros t2 ht2wf ht2d.
        assert (hj2 : WFTree (BTree_join acc t2)) by exact (wf_join hacc ht2wf).
        assert (hexp2 : BTree_toDigits acc ++ a :: b :: expandL Ls2 =
                        BTree_toDigits (BTree_join acc t2) ++ expandL Ls2)
          by (rewrite toDigits_join, ht2d, <- app_assoc; reflexivity).
        destruct Ls2 as [| [[| [| v']] | t3] Ls3]; cbn [fst snd];
          try exact (conj hj2 (conj (proj2 (proj2 hL)) hexp2)).
        - refine (conj (wf_join hj2 wf_leafF) (conj (proj2 (proj2 (proj2 hL))) _)).
          cbn [expandL expandSegL app] in hexp2 |- *.
          rewrite hexp2, !toDigits_join, <- !app_assoc. reflexivity.
        - refine (conj (wf_join hj2 wf_leafT) (conj (proj2 (proj2 (proj2 hL))) _)).
          cbn [expandL expandSegL app] in hexp2 |- *.
          rewrite hexp2, !toDigits_join, <- !app_assoc. reflexivity. }
      destruct a as [| [| a']], b as [| [| b']]; cbn [Nat.leb Nat.eqb andb fst snd].
      * exact (hpair tree2_00 wf_tree2_00 eq_refl).
      * exact (hpair tree2_01 wf_tree2_01 eq_refl).
      * refine (conj (wf_join hacc wf_leafF) (conj (proj2 hL) _)).
        rewrite toDigits_join, <- app_assoc. reflexivity.
      * exact (hpair tree2_10 wf_tree2_10 eq_refl).
      * exact (hpair tree2_11 wf_tree2_11 eq_refl).
      * refine (conj (wf_join hacc wf_leafT) (conj (proj2 hL) _)).
        rewrite toDigits_join, <- app_assoc. reflexivity.
      * exact (conj hacc (conj hL eq_refl)).
      * exact (conj hacc (conj hL eq_refl)).
      * exact (conj hacc (conj hL eq_refl)).
    + destruct a as [| [| a']]; cbn [fst snd].
      * refine (conj (wf_join hacc wf_leafF) (conj (proj2 hL) _)).
        rewrite toDigits_join, <- app_assoc. reflexivity.
      * refine (conj (wf_join hacc wf_leafT) (conj (proj2 hL) _)).
        rewrite toDigits_join, <- app_assoc. reflexivity.
      * exact (conj hacc (conj hL eq_refl)).
  - exact (conj hacc (conj hL eq_refl)).
Qed.

Definition peelBufToBools (buf : PeelBuf) : list bool :=
  match buf with
  | pb0 => []
  | pb4 t4 => BTree_toBools t4
  | pb8 t8 => BTree_toBools t8
  | pb12 t8 t4 => BTree_toBools t8 ++ BTree_toBools t4
  end.

Definition WFPeelBuf (buf : PeelBuf) : Prop :=
  match buf with
  | pb0 => True
  | pb4 t4 => WFTree t4
  | pb8 t8 => WFTree t8
  | pb12 t8 t4 => WFTree t8 /\ WFTree t4
  end.

Lemma toBools_flushBufOpt (acc : option BTree) (buf : PeelBuf) :
  optToBools (flushBufOpt acc buf) = optToBools acc ++ peelBufToBools buf.
Proof.
  destruct buf as [| t4 | t8 | t8 t4]; cbn [flushBufOpt peelBufToBools].
  - rewrite app_nil_r. reflexivity.
  - rewrite toBools_joinOpt. reflexivity.
  - rewrite toBools_joinOpt. reflexivity.
  - rewrite !toBools_joinOpt, <- app_assoc. reflexivity.
Qed.

Lemma wf_flushBufOpt {acc : option BTree} {buf : PeelBuf}
    (hacc : WFOptTree acc) (hb : WFPeelBuf buf) :
  WFOptTree (flushBufOpt acc buf).
Proof.
  destruct buf as [| t4 | t8 | t8 t4]; cbn [flushBufOpt].
  - exact hacc.
  - exact (wf_joinOpt hacc (r := Some t4) hb).
  - exact (wf_joinOpt hacc (r := Some t8) hb).
  - exact (wf_joinOpt (wf_joinOpt hacc (r := Some t8) (proj1 hb)) (r := Some t4) (proj2 hb)).
Qed.

Lemma peelRawHead21_spec {Lstk : LStack} (hL : WFL Lstk) :
  let res := peelRawHead21 Lstk in
  WFOptTree (fst res) /\ WFL (snd res) /\
  expandL Lstk = List.map bitNat (optToBools (fst res)) ++ expandL (snd res).
Proof.
  destruct Lstk as [| [a | t] Ls]; cbn [peelRawHead21 fst snd].
  - exact (conj I (conj I eq_refl)).
  - destruct Ls as [| [b | t2] Ls2].
    + destruct a as [| [| a']]; cbn [fst snd];
        first [exact (conj I (conj (proj2 hL) eq_refl)) | exact (conj I (conj hL eq_refl))].
    + assert (hpair : forall t2, WFTree t2 -> BTree_toDigits t2 = [a; b] ->
        let '(tr, rr) := peelRawTail t2 Ls2 in
        WFTree tr /\ WFL rr /\
        a :: b :: expandL Ls2 = BTree_toDigits tr ++ expandL rr).
      { intros t2 ht2wf ht2d.
        pose proof (peelRawTail_spec t2 ht2wf (proj2 (proj2 hL))) as htail.
        destruct (peelRawTail t2 Ls2) as [tr rr]. cbn [fst snd] in htail.
        destruct htail as [htrwf [hrrwf hexp]].
        refine (conj htrwf (conj hrrwf _)). rewrite <- hexp, ht2d. reflexivity. }
      destruct a as [| [| a']], b as [| [| b']]; cbn [Nat.leb Nat.eqb andb fst snd];
        try exact (conj I (conj (proj2 hL) eq_refl));
        try exact (conj I (conj hL eq_refl)).
      * pose proof (hpair tree2_00 wf_tree2_00 eq_refl) as hp.
        destruct (peelRawTail tree2_00 Ls2) as [tr rr]; exact hp.
      * pose proof (hpair tree2_01 wf_tree2_01 eq_refl) as hp.
        destruct (peelRawTail tree2_01 Ls2) as [tr rr]; exact hp.
      * pose proof (hpair tree2_10 wf_tree2_10 eq_refl) as hp.
        destruct (peelRawTail tree2_10 Ls2) as [tr rr]; exact hp.
      * pose proof (hpair tree2_11 wf_tree2_11 eq_refl) as hp.
        destruct (peelRawTail tree2_11 Ls2) as [tr rr]; exact hp.
    + destruct a as [| [| a']]; cbn [fst snd];
        first [exact (conj I (conj (proj2 hL) eq_refl)) | exact (conj I (conj hL eq_refl))].
  - exact (conj I (conj hL eq_refl)).
Qed.

Lemma peelRawBitsBufOpt_spec {Lstk : LStack} (acc : option BTree) (buf : PeelBuf)
    (hacc : WFOptTree acc) (hb : WFPeelBuf buf) (hL : WFL Lstk) :
  let res := peelRawBitsBufOpt acc buf Lstk in
  WFOptTree (fst res) /\ WFL (snd res) /\
  List.map bitNat (optToBools acc ++ peelBufToBools buf) ++ expandL Lstk =
  List.map bitNat (optToBools (fst res)) ++ expandL (snd res).
Proof.
  assert (hstrong : forall n (Ls : LStack) (a0 : option BTree) (bf : PeelBuf),
    List.length Ls <= n -> WFOptTree a0 -> WFPeelBuf bf -> WFL Ls ->
    let res := peelRawBitsBufOpt a0 bf Ls in
    WFOptTree (fst res) /\ WFL (snd res) /\
    List.map bitNat (optToBools a0 ++ peelBufToBools bf) ++ expandL Ls =
    List.map bitNat (optToBools (fst res)) ++ expandL (snd res)).
  { intro n. induction n as [| n ih]; intros Ls a0 bf hlen ha0 hbf hLs.
    - destruct Ls as [| s Ls']; [| cbn [List.length] in hlen; lia].
      cbn [peelRawBitsBufOpt].
      pose proof (wf_flushBufOpt ha0 hbf) as hfl.
      pose proof (toBools_flushBufOpt a0 bf) as hexp.
      destruct (flushBufOpt a0 bf) as [t |].
      + pose proof (peelRawTail_spec (Lstk := []) t hfl I) as ht.
        destruct (peelRawTail t []) as [t' r]. cbn [fst snd] in ht |- *.
        refine (conj (proj1 ht) (conj (proj1 (proj2 ht)) _)).
        rewrite <- hexp. exact (proj2 (proj2 ht)).
      + cbn [optToBools] in hexp. rewrite <- hexp. repeat split.
    - assert (hfb :
        let res := match flushBufOpt a0 bf with
                   | None => peelRawHead21 Ls
                   | Some t => let '(t', r) := peelRawTail t Ls in (Some t', r)
                   end in
        WFOptTree (fst res) /\ WFL (snd res) /\
        List.map bitNat (optToBools a0 ++ peelBufToBools bf) ++ expandL Ls =
        List.map bitNat (optToBools (fst res)) ++ expandL (snd res)).
      { pose proof (wf_flushBufOpt ha0 hbf) as hfl.
        pose proof (toBools_flushBufOpt a0 bf) as hexp.
        destruct (flushBufOpt a0 bf) as [t |].
        - pose proof (peelRawTail_spec t hfl hLs) as ht.
          destruct (peelRawTail t Ls) as [t' r]. cbn [fst snd] in ht |- *.
          refine (conj (proj1 ht) (conj (proj1 (proj2 ht)) _)).
          rewrite <- hexp. exact (proj2 (proj2 ht)).
        - cbn [optToBools] in hexp. rewrite <- hexp. exact (peelRawHead21_spec hLs). }
      destruct Ls as [| [x0 |] [| [x1 |] [| [x2 |] [| [x3 |] L1]]]];
        cbn [peelRawBitsBufOpt]; try exact hfb.
      destruct (((x0 <=? 1) && (x1 <=? 1) && (x2 <=? 1)) && (x3 <=? 1)) eqn:h4; [| exact hfb].
      repeat rewrite andb_true_iff in h4.
      destruct h4 as [[[hx0 hx1] hx2] hx3].
      apply Nat.leb_le in hx0. apply Nat.leb_le in hx1.
      apply Nat.leb_le in hx2. apply Nat.leb_le in hx3.
      destruct (tree4Of_spec (x0 =? 1) (x1 =? 1) (x2 =? 1) (x3 =? 1)) as [ht4wf ht4b].
      set (t4 := tree4Of (x0 =? 1) (x1 =? 1) (x2 =? 1) (x3 =? 1)) in *.
      assert (ht4d : List.map bitNat (BTree_toBools t4) = [x0; x1; x2; x3]).
      { rewrite ht4b. cbn [List.map].
        rewrite (bitNat_eqb_one hx0), (bitNat_eqb_one hx1),
                (bitNat_eqb_one hx2), (bitNat_eqb_one hx3). reflexivity. }
      assert (hL1len : List.length L1 <= n) by (cbn [List.length] in hlen; lia).
      destruct hLs as [_ [_ [_ [_ hL1wf]]]].
      destruct bf as [| p4 | p8 | p8 p4].
      + specialize (ih L1 a0 (pb4 t4) hL1len ha0 ht4wf hL1wf).
        refine (conj (proj1 ih) (conj (proj1 (proj2 ih)) _)).
        rewrite <- (proj2 (proj2 ih)).
        cbn [peelBufToBools]. rewrite app_nil_r, map_app, ht4d, <- app_assoc. reflexivity.
      + specialize (ih L1 a0 (pb8 (BTree_mk p4 t4)) hL1len ha0 (wf_mk hbf ht4wf) hL1wf).
        refine (conj (proj1 ih) (conj (proj1 (proj2 ih)) _)).
        rewrite <- (proj2 (proj2 ih)).
        cbn [peelBufToBools]. rewrite toBools_mk, !map_app, ht4d, <- !app_assoc. reflexivity.
      + specialize (ih L1 a0 (pb12 p8 t4) hL1len ha0 (conj hbf ht4wf) hL1wf).
        refine (conj (proj1 ih) (conj (proj1 (proj2 ih)) _)).
        rewrite <- (proj2 (proj2 ih)).
        cbn [peelBufToBools]. rewrite !map_app, ht4d, <- !app_assoc. reflexivity.
      + assert (ha0' : WFOptTree (BTree_joinOpt a0 (Some (BTree_mk p8 (BTree_mk p4 t4)))))
          by exact (wf_joinOpt ha0 (r := Some _) (wf_mk (proj1 hbf) (wf_mk (proj2 hbf) ht4wf))).
        specialize (ih L1 _ pb0 hL1len ha0' I hL1wf).
        refine (conj (proj1 ih) (conj (proj1 (proj2 ih)) _)).
        rewrite <- (proj2 (proj2 ih)).
        cbn [peelBufToBools]. rewrite app_nil_r, toBools_joinOpt.
        cbn [optToBools]. rewrite !toBools_mk, !map_app, ht4d, <- !app_assoc. reflexivity. }
  exact (hstrong (List.length Lstk) Lstk acc buf (Nat.le_refl _) hacc hb hL).
Qed.

Lemma peelRawBitsL_spec {Lstk : LStack} (hL : WFL Lstk) :
  let res := peelRawBitsL Lstk in
  WFOptTree (fst res) /\ WFL (snd res) /\
  expandL Lstk = List.map bitNat (optToBools (fst res)) ++ expandL (snd res).
Proof.
  exact (peelRawBitsBufOpt_spec None pb0 I I hL).
Qed.

Lemma pushLTree_spec {t : BTree} (ht : WFTree t) {Lstk : LStack} (hL : WFL Lstk) :
  WFL (pushLTree t Lstk) /\ expandL (pushLTree t Lstk) = BTree_toDigits t ++ expandL Lstk.
Proof.
  pose proof (peelRawBitsL_spec hL) as hp.
  unfold pushLTree.
  destruct (peelRawBitsL Lstk) as [[tb |] rest]; cbn [fst snd] in hp |- *.
  - destruct hp as [htb [hrest hexp]]. cbn [optToBools] in hexp.
    change (List.map bitNat (BTree_toBools tb)) with (BTree_toDigits tb) in hexp.
    destruct rest as [| [v | t2] Ls].
    + split; [exact (conj (wf_join ht htb) I) |].
      cbn [expandL expandSegL]. rewrite toDigits_join, hexp. cbn [expandL].
      rewrite !app_nil_r. reflexivity.
    + split; [exact (conj (wf_join ht htb) hrest) |].
      cbn [expandL expandSegL]. rewrite toDigits_join, hexp, <- !app_assoc. reflexivity.
    + destruct hrest as [ht2 hLs].
      destruct (nat_ge (BTree_h t2) (BTree_h t)).
      * split; [exact (conj (wf_join (wf_join ht htb) ht2) hLs) |].
        cbn [expandL expandSegL] in hexp |- *.
        rewrite !toDigits_join, hexp, <- !app_assoc. reflexivity.
      * split; [exact (conj (wf_join ht (wf_join htb ht2)) hLs) |].
        cbn [expandL expandSegL] in hexp |- *.
        rewrite !toDigits_join, hexp, <- !app_assoc. reflexivity.
  - destruct hp as [_ [hrest hexp]]. cbn [optToBools List.map app] in hexp.
    destruct rest as [| [v | t2] Ls].
    + split; [exact (conj ht I) |].
      cbn [expandL expandSegL]. rewrite hexp. reflexivity.
    + split; [exact (conj ht hrest) |].
      cbn [expandL expandSegL]. rewrite hexp. reflexivity.
    + destruct hrest as [ht2 hLs].
      split; [exact (conj (wf_join ht ht2) hLs) |].
      cbn [expandL expandSegL] in hexp |- *.
      rewrite toDigits_join, hexp, <- !app_assoc. reflexivity.
Qed.

Lemma pushLTreeOpt_spec {ot : option BTree} (ht : WFOptTree ot) {Lstk : LStack} (hL : WFL Lstk) :
  WFL (pushLTreeOpt ot Lstk) /\
  expandL (pushLTreeOpt ot Lstk) = List.map bitNat (optToBools ot) ++ expandL Lstk.
Proof.
  destruct ot as [t |].
  - exact (pushLTree_spec ht hL).
  - split; [exact hL | reflexivity].
Qed.

Lemma packFrontBuf_spec {Lstk : LStack} (small : option BTree) (buf : PeelBuf)
    (hsmall : WFOptTree small) (hb : WFPeelBuf buf) (hL : WFL Lstk) :
  let res := packFrontBuf small buf Lstk in
  WFOptTree (fst res) /\ WFL (snd res) /\
  List.map bitNat (optToBools small ++ peelBufToBools buf) ++ expandL Lstk =
  List.map bitNat (optToBools (fst res)) ++ expandL (snd res).
Proof.
  assert (hstrong : forall n (Ls : LStack) (sm : option BTree) (bf : PeelBuf),
    List.length Ls <= n -> WFOptTree sm -> WFPeelBuf bf -> WFL Ls ->
    let res := packFrontBuf sm bf Ls in
    WFOptTree (fst res) /\ WFL (snd res) /\
    List.map bitNat (optToBools sm ++ peelBufToBools bf) ++ expandL Ls =
    List.map bitNat (optToBools (fst res)) ++ expandL (snd res)).
  { intro n. induction n as [| n ih]; intros Ls sm bf hlen hsm hbf hLs.
    - destruct Ls as [| s Ls']; [| cbn [List.length] in hlen; lia].
      cbn [packFrontBuf fst snd].
      refine (conj (wf_flushBufOpt hsm hbf) (conj I _)).
      rewrite toBools_flushBufOpt. reflexivity.
    - pose proof (wf_flushBufOpt hsm hbf) as hfl.
      pose proof (toBools_flushBufOpt sm bf) as hfl_exp.
      assert (h21 : forall (x0 x1 : nat) (Lr : LStack),
        List.length Lr + 1 <= n -> WFL (ld x0 :: ld x1 :: Lr) ->
        let s' := flushBufOpt sm bf in
        let res :=
          if (x0 <=? 1) && (x1 <=? 1) then
            let t2 := if x0 =? 0 then (if x1 =? 0 then tree2_00 else tree2_01)
                      else (if x1 =? 0 then tree2_10 else tree2_11) in
            packFrontBuf (BTree_joinOpt s' (Some t2)) pb0 Lr
          else if x0 <=? 1 then
            packFrontBuf (BTree_joinOpt s' (Some (if x0 =? 0 then tLeafF else tLeafT))) pb0 (ld x1 :: Lr)
          else (s', ld x0 :: ld x1 :: Lr) in
        WFOptTree (fst res) /\ WFL (snd res) /\
        List.map bitNat (optToBools sm ++ peelBufToBools bf) ++ expandL (ld x0 :: ld x1 :: Lr) =
        List.map bitNat (optToBools (fst res)) ++ expandL (snd res)).
      { intros x0 x1 Lr hLrlen hL2. cbn zeta.
        destruct ((x0 <=? 1) && (x1 <=? 1)) eqn:h2.
        - apply andb_true_iff in h2. destruct h2 as [hx0 hx1].
          apply Nat.leb_le in hx0. apply Nat.leb_le in hx1.
          destruct (tree2Of_spec hx0 hx1) as [ht2wf ht2d].
          set (t2 := if x0 =? 0 then (if x1 =? 0 then tree2_00 else tree2_01)
                     else (if x1 =? 0 then tree2_10 else tree2_11)) in *.
          pose proof (ih Lr (BTree_joinOpt (flushBufOpt sm bf) (Some t2)) pb0 ltac:(lia) (wf_joinOpt hfl (r := Some t2) ht2wf) I (proj2 (proj2 hL2))) as hrec.
          refine (conj (proj1 hrec) (conj (proj1 (proj2 hrec)) _)).
          rewrite <- (proj2 (proj2 hrec)).
          cbn [peelBufToBools]. rewrite app_nil_r, toBools_joinOpt, hfl_exp.
          cbn [optToBools]. rewrite !map_app.
          unfold BTree_toDigits in ht2d. rewrite ht2d, <- !app_assoc. reflexivity.
        - destruct (x0 <=? 1) eqn:hx0.
          + apply Nat.leb_le in hx0.
            destruct (tree1Of_spec hx0) as [ht1wf ht1d].
            set (t1 := if x0 =? 0 then tLeafF else tLeafT) in *.
            pose proof (ih (ld x1 :: Lr) (BTree_joinOpt (flushBufOpt sm bf) (Some t1)) pb0 ltac:(cbn [List.length]; lia)
                          (wf_joinOpt hfl (r := Some t1) ht1wf) I (proj2 hL2)) as hrec.
            refine (conj (proj1 hrec) (conj (proj1 (proj2 hrec)) _)).
            rewrite <- (proj2 (proj2 hrec)).
            cbn [peelBufToBools]. rewrite app_nil_r, toBools_joinOpt, hfl_exp.
            cbn [optToBools]. rewrite !map_app.
            unfold BTree_toDigits in ht1d. rewrite ht1d, <- !app_assoc. reflexivity.
          + cbn [fst snd]. refine (conj hfl (conj hL2 _)). rewrite hfl_exp. reflexivity. }
      assert (h1bit : forall (b : bool) (Lr : LStack),
        List.length Lr <= n -> WFL Lr ->
        let res := packFrontBuf (BTree_joinOpt (flushBufOpt sm bf) (Some (leaf b))) pb0 Lr in
        WFOptTree (fst res) /\ WFL (snd res) /\
        List.map bitNat (optToBools sm ++ peelBufToBools bf) ++ bitNat b :: expandL Lr =
        List.map bitNat (optToBools (fst res)) ++ expandL (snd res)).
      { intros b Lr hLrlen hLrwf.
        pose proof (ih Lr _ pb0 hLrlen (wf_joinOpt hfl (r := Some (leaf b)) I) I hLrwf) as hrec.
        refine (conj (proj1 hrec) (conj (proj1 (proj2 hrec)) _)).
        rewrite <- (proj2 (proj2 hrec)).
        cbn [peelBufToBools]. rewrite app_nil_r, toBools_joinOpt, hfl_exp.
        cbn [optToBools BTree_toBools]. rewrite !map_app, <- !app_assoc. reflexivity. }
      destruct Ls as [| [x0 | t] Ls1].
      + cbn [packFrontBuf fst snd]. refine (conj hfl (conj I _)). rewrite hfl_exp. reflexivity.
      + destruct Ls1 as [| [x1 | t1] Ls2].
        * destruct x0 as [| [| x0']]; cbn [packFrontBuf].
          -- exact (h1bit false [] ltac:(cbn; lia) I).
          -- exact (h1bit true [] ltac:(cbn; lia) I).
          -- cbn [fst snd]. refine (conj hfl (conj hLs _)). rewrite hfl_exp. reflexivity.
        * destruct Ls2 as [| [x2 | t2] [| [x3 | t3] L1]].
          -- destruct x0 as [| [| x0']]; exact (h21 _ x1 [] ltac:(cbn [List.length] in hlen |- *; lia) hLs).
          -- destruct x0 as [| [| x0']]; exact (h21 _ x1 [ld x2] ltac:(cbn [List.length] in hlen |- *; lia) hLs).
          -- replace (packFrontBuf sm bf (ld x0 :: ld x1 :: ld x2 :: ld x3 :: L1)) with
               (if (x0 <=? 1) && (x1 <=? 1) && (x2 <=? 1) && (x3 <=? 1) then
                  let t4 := tree4Of (x0 =? 1) (x1 =? 1) (x2 =? 1) (x3 =? 1) in
                  match bf with
                  | pb0 => packFrontBuf sm (pb4 t4) L1
                  | pb4 p4 => packFrontBuf sm (pb8 (BTree_mk p4 t4)) L1
                  | pb8 p8 => packFrontBuf sm (pb12 p8 t4) L1
                  | pb12 p8 p4 => packFrontBuf (BTree_joinOpt sm (Some (BTree_mk p8 (BTree_mk p4 t4)))) pb0 L1
                  end
                else if (x0 <=? 1) && (x1 <=? 1) then
                  let s' := flushBufOpt sm bf in
                  let t2 := if x0 =? 0 then (if x1 =? 0 then tree2_00 else tree2_01) else (if x1 =? 0 then tree2_10 else tree2_11) in
                  packFrontBuf (BTree_joinOpt s' (Some t2)) pb0 (ld x2 :: ld x3 :: L1)
                else if x0 <=? 1 then
                  let s' := flushBufOpt sm bf in
                  packFrontBuf (BTree_joinOpt s' (Some (if x0 =? 0 then tLeafF else tLeafT))) pb0 (ld x1 :: ld x2 :: ld x3 :: L1)
                else (flushBufOpt sm bf, ld x0 :: ld x1 :: ld x2 :: ld x3 :: L1))
               by (destruct x0 as [| [| x0']]; reflexivity).
             destruct (((x0 <=? 1) && (x1 <=? 1) && (x2 <=? 1)) && (x3 <=? 1)) eqn:h4.
             ++ repeat rewrite andb_true_iff in h4.
                destruct h4 as [[[hx0 hx1] hx2] hx3].
                apply Nat.leb_le in hx0. apply Nat.leb_le in hx1.
                apply Nat.leb_le in hx2. apply Nat.leb_le in hx3.
                destruct (tree4Of_spec (x0 =? 1) (x1 =? 1) (x2 =? 1) (x3 =? 1)) as [ht4wf ht4b].
                cbn zeta.
                set (t4 := tree4Of (x0 =? 1) (x1 =? 1) (x2 =? 1) (x3 =? 1)) in *.
                assert (ht4d : List.map bitNat (BTree_toBools t4) = [x0; x1; x2; x3]).
                { rewrite ht4b. cbn [List.map].
                  rewrite (bitNat_eqb_one hx0), (bitNat_eqb_one hx1),
                          (bitNat_eqb_one hx2), (bitNat_eqb_one hx3). reflexivity. }
                assert (hL1len : List.length L1 <= n) by (cbn [List.length] in hlen; lia).
                destruct hLs as [_ [_ [_ [_ hL1wf]]]].
                destruct bf as [| p4 | p8 | p8 p4].
                ** specialize (ih L1 sm (pb4 t4) hL1len hsm ht4wf hL1wf).
                   refine (conj (proj1 ih) (conj (proj1 (proj2 ih)) _)).
                   rewrite <- (proj2 (proj2 ih)).
                   cbn [peelBufToBools]. rewrite app_nil_r, map_app, ht4d, <- app_assoc. reflexivity.
                ** specialize (ih L1 sm (pb8 (BTree_mk p4 t4)) hL1len hsm (wf_mk hbf ht4wf) hL1wf).
                   refine (conj (proj1 ih) (conj (proj1 (proj2 ih)) _)).
                   rewrite <- (proj2 (proj2 ih)).
                   cbn [peelBufToBools]. rewrite toBools_mk, !map_app, ht4d, <- !app_assoc. reflexivity.
                ** specialize (ih L1 sm (pb12 p8 t4) hL1len hsm (conj hbf ht4wf) hL1wf).
                   refine (conj (proj1 ih) (conj (proj1 (proj2 ih)) _)).
                   rewrite <- (proj2 (proj2 ih)).
                   cbn [peelBufToBools]. rewrite !map_app, ht4d, <- !app_assoc. reflexivity.
                ** assert (hsm' : WFOptTree (BTree_joinOpt sm (Some (BTree_mk p8 (BTree_mk p4 t4)))))
                     by exact (wf_joinOpt hsm (r := Some _) (wf_mk (proj1 hbf) (wf_mk (proj2 hbf) ht4wf))).
                   specialize (ih L1 _ pb0 hL1len hsm' I hL1wf).
                   refine (conj (proj1 ih) (conj (proj1 (proj2 ih)) _)).
                   rewrite <- (proj2 (proj2 ih)).
                   cbn [peelBufToBools]. rewrite app_nil_r, toBools_joinOpt.
                   cbn [optToBools]. rewrite !toBools_mk, !map_app, ht4d, <- !app_assoc. reflexivity.
             ++ exact (h21 x0 x1 (ld x2 :: ld x3 :: L1) ltac:(cbn [List.length] in hlen |- *; lia) hLs).
          -- destruct x0 as [| [| x0']]; exact (h21 _ x1 (ld x2 :: midL t3 :: L1) ltac:(cbn [List.length] in hlen |- *; lia) hLs).
          -- destruct x0 as [| [| x0']]; exact (h21 _ x1 [midL t2] ltac:(cbn [List.length] in hlen |- *; lia) hLs).
          -- destruct x0 as [| [| x0']]; exact (h21 _ x1 (midL t2 :: ld x3 :: L1) ltac:(cbn [List.length] in hlen |- *; lia) hLs).
          -- destruct x0 as [| [| x0']]; exact (h21 _ x1 (midL t2 :: midL t3 :: L1) ltac:(cbn [List.length] in hlen |- *; lia) hLs).
        * destruct x0 as [| [| x0']]; cbn [packFrontBuf].
          -- exact (h1bit false (midL t1 :: Ls2) ltac:(cbn [List.length] in hlen |- *; lia) (proj2 hLs)).
          -- exact (h1bit true (midL t1 :: Ls2) ltac:(cbn [List.length] in hlen |- *; lia) (proj2 hLs)).
          -- cbn [fst snd]. refine (conj hfl (conj hLs _)). rewrite hfl_exp. reflexivity.
      + cbn [packFrontBuf].
        pose proof (ih Ls1 None pb0 ltac:(cbn [List.length] in hlen; lia) I I (proj2 hLs)) as hrec.
        destruct (packFrontBuf None pb0 Ls1) as [rest tail]. cbn [fst snd] in hrec |- *.
        destruct hrec as [hrest [htail hexp]].
        cbn [optToBools peelBufToBools List.map app] in hexp.
        refine (conj (wf_joinOpt hfl (wf_joinOpt (l := Some t) (proj1 hLs) hrest)) (conj htail _)).
        rewrite !toBools_joinOpt, hfl_exp. cbn [optToBools expandL expandSegL].
        rewrite !map_app, <- !app_assoc. f_equal.
        change (List.map bitNat (BTree_toBools t)) with (BTree_toDigits t).
        rewrite hexp. reflexivity. }
  exact (hstrong (List.length Lstk) Lstk small buf (Nat.le_refl _) hsmall hb hL).
Qed.

Lemma packFrontL_spec {Lstk : LStack} (hL : WFL Lstk) :
  WFL (packFrontL Lstk) /\ expandL (packFrontL Lstk) = expandL Lstk.
Proof.
  assert (haux :
    let r := match packFrontBuf None pb0 Lstk with
             | (None, tail) => tail
             | (Some t, tail) => midL t :: tail
             end in
    WFL r /\ expandL r = expandL Lstk).
  { pose proof (packFrontBuf_spec None pb0 I I hL) as hsp.
    destruct (packFrontBuf None pb0 Lstk) as [[t |] tail]; cbn [fst snd] in hsp |- *.
    - split; [exact (conj (proj1 hsp) (proj1 (proj2 hsp))) |].
      symmetry. exact (proj2 (proj2 hsp)).
    - split; [exact (proj1 (proj2 hsp)) |].
      symmetry. exact (proj2 (proj2 hsp)). }
  destruct Lstk as [| [v | t] [| [[| [| v2]] | t2] Ls2]];
    try exact haux; split; (exact hL || reflexivity).
Qed.

Lemma prependBitsL_cons (t : BTree) (acc : LStack) :
  exists v rest, prependBitsL t acc = ld v :: rest.
Proof.
  revert acc. induction t as [b | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r _]; intro acc;
    cbn [prependBitsL].
  - exists (bitNat b), acc. reflexivity.
  - exact (ihl (prependBitsL r acc)).
Qed.

Lemma wf_prependBitsL (t : BTree) {acc : LStack} (hacc : WFL acc) :
  WFL (prependBitsL t acc).
Proof.
  revert acc hacc. induction t as [b | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r ihr];
    intros acc hacc; cbn [prependBitsL].
  - exact (conj I hacc).
  - exact (ihl _ (ihr _ hacc)).
Qed.

Lemma expandL_prependBitsL (t : BTree) (acc : LStack) :
  expandL (prependBitsL t acc) = BTree_toDigits t ++ expandL acc.
Proof.
  revert acc. induction t as [b | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r ihr];
    intro acc; cbn [prependBitsL].
  - reflexivity.
  - rewrite ihl, ihr. unfold BTree_toDigits. cbn [BTree_toBools].
    rewrite map_app, app_assoc. reflexivity.
Qed.

Lemma unconsL_none {Lstk : LStack} (h : unconsL Lstk = None) : expandL Lstk = [].
Proof.
  destruct Lstk as [| [v | t] Ls]; cbn [unconsL] in h.
  - reflexivity.
  - discriminate.
  - destruct (BTree_h t <=? 4).
    + destruct (prependBitsL_cons t Ls) as [v [rest hpb]]. rewrite hpb in h. discriminate.
    + destruct (BTree_popFront t) as [b [t' |]]; discriminate.
Qed.

Lemma unconsL_some {Lstk : LStack} (hL : WFL Lstk) {a : nat} {Ltl : LStack}
    (h : unconsL Lstk = Some (a, Ltl)) :
  WFL Ltl /\ expandL Lstk = a :: expandL Ltl.
Proof.
  destruct Lstk as [| [v | t] Ls]; cbn [unconsL] in h.
  - discriminate.
  - injection h as <- <-. exact (conj (proj2 hL) eq_refl).
  - destruct (BTree_h t <=? 4).
    + destruct (prependBitsL_cons t Ls) as [v [rest hpb]].
      rewrite hpb in h. injection h as <- <-.
      pose proof (wf_prependBitsL t (proj2 hL)) as hwf.
      pose proof (expandL_prependBitsL t Ls) as hexp.
      rewrite hpb in hwf, hexp.
      exact (conj (proj2 hwf) (eq_sym hexp)).
    + pose proof (popFront_spec (proj1 hL)) as hpf.
      destruct (BTree_popFront t) as [b [t' |]]; cbn [fst snd optToBools] in hpf;
        injection h as <- <-.
      * split; [exact (conj (proj1 hpf) (proj2 hL)) |].
        cbn [expandL expandSegL]. unfold BTree_toDigits. rewrite (proj2 hpf). reflexivity.
      * split; [exact (proj2 hL) |].
        cbn [expandL expandSegL]. unfold BTree_toDigits. rewrite (proj2 hpf). reflexivity.
Qed.

Lemma wf_prependDigitsR (ds : list nat) {Rstk : RStack} (hR : WFR Rstk) :
  WFR (prependDigitsR ds Rstk).
Proof.
  induction ds as [| d ds ih]; cbn [prependDigitsR]; [exact hR | exact (conj I ih)].
Qed.

Lemma expandR_prependDigitsR (ds : list nat) (Rstk : RStack) :
  expandR (prependDigitsR ds Rstk) = ds ++ expandR Rstk.
Proof.
  induction ds as [| d ds ih]; cbn [prependDigitsR expandR expandSegR];
    [reflexivity | cbn [app]; f_equal; exact ih].
Qed.

Lemma runS_prefix_some {q : Qs} {xs ys : list bool} {qf : Qs}
    (h : runS q (xs ++ ys) = Some qf) :
  exists q1, runS q xs = Some q1 /\ runS q1 ys = Some qf.
Proof.
  rewrite runS_append in h.
  destruct (runS q xs) as [q1 |] eqn:h1; [| discriminate].
  exists q1. exact (conj eq_refl h).
Qed.

Lemma runA_prefix_some {q : Qa} {xs ys : list bool} {qf : Qa}
    (h : runA q (xs ++ ys) = Some qf) :
  exists q1, runA q xs = Some q1 /\ runA q1 ys = Some qf.
Proof.
  rewrite runA_append in h.
  destruct (runA q xs) as [q1 |] eqn:h1; [| discriminate].
  exists q1. exact (conj eq_refl h).
Qed.

Lemma checkSQ01_of_runS {t : BTree} (ht : WFTree t) {q q1 : Qs}
    (h : runS q (BTree_toBools t) = Some q1) :
  checkSQ01 t q = if isS01 q1 then Some q1 else None.
Proof.
  unfold checkSQ01. rewrite (tree_sQAt_eq ht q), h. destruct q1; reflexivity.
Qed.

Lemma checkSQ01_some_iff {t : BTree} (ht : WFTree t) {q q1 : Qs}
    (h : checkSQ01 t q = Some q1) :
  runS q (BTree_toBools t) = Some q1 /\ (q1 = qs0 \/ q1 = qs1).
Proof.
  unfold checkSQ01 in h. rewrite (tree_sQAt_eq ht q) in h.
  destruct (runS q (BTree_toBools t)) as [q' |] eqn:hr; [| discriminate].
  destruct q'; cbn [Qs_toOpt] in h; try discriminate;
    injection h as <-; split; try reflexivity; [left | right]; reflexivity.
Qed.

Lemma isA0At_of_runA {t : BTree} (ht : WFTree t) {q1 : Qa}
    (h : runA qa0 (BTree_toBools t) = Some q1) :
  isA0At t = isA0 q1.
Proof.
  unfold isA0At. change oa0 with (Qa_toOpt qa0).
  rewrite (tree_aQAt_eq ht qa0), h. destruct q1; reflexivity.
Qed.

Lemma isA0At_true_iff {t : BTree} (ht : WFTree t) (h : isA0At t = true) :
  runA qa0 (BTree_toBools t) = Some qa0.
Proof.
  unfold isA0At in h. change oa0 with (Qa_toOpt qa0) in h.
  rewrite (tree_aQAt_eq ht qa0) in h.
  destruct (runA qa0 (BTree_toBools t)) as [q' |] eqn:hr; [| discriminate].
  destruct q'; cbn in h; try discriminate. reflexivity.
Qed.

Lemma cons_ne_nil {X : Type} (x : X) (xs : list X) : x :: xs <> [].
Proof. discriminate. Qed.

Lemma popLastAtomSBase_spec (q : bool) {M : BTree} (hWF : WFSegR (midR q M)) :
  let res := popLastAtomS q M in
  fst res <> [] /\
  (match snd res with None => True | Some M' => WFSegR (midR q M') end) /\
  emitSList (qsOfBool q) (BTree_toBools M) =
    fst res ++ match snd res with None => [] | Some M' => emitSList (qsOfBool q) (BTree_toBools M') end.
Proof.
  destruct hWF as [hM [qf [hrM hqf]]].
  unfold popLastAtomS, popLastAtomSBase.
  pose proof (popBack_spec hM) as hpb1.
  destruct (BTree_popBack M) as [[m1 |] b1]; cbn [fst snd optToBools] in hpb1.
  - destruct hpb1 as [hwf1 hbits1].
    assert (hrM1 : runS (qsOfBool q) (BTree_toBools m1 ++ [b1]) = Some qf) by (rewrite <- hbits1; exact hrM).
    destruct (runS_prefix_some hrM1) as [q1 [hr1 hrr1]].
    rewrite (checkSQ01_of_runS hwf1 hr1).
    destruct (isS01 q1) eqn:hs1.
    + cbn [fst snd].
      refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrr1 hqf)
                   (conj (conj hwf1 (ex_intro _ q1 (conj hr1 (proj1 (isS01_iff q1) hs1)))) _)).
      rewrite hbits1, (emitSList_append _ _ _ hr1). reflexivity.
    + pose proof (popBack_spec hwf1) as hpb2.
      destruct (BTree_popBack m1) as [[m2 |] b2]; cbn [fst snd optToBools] in hpb2.
      * destruct hpb2 as [hwf2 hbits2].
        assert (hM2 : BTree_toBools M = BTree_toBools m2 ++ [b2; b1])
          by (rewrite hbits1, hbits2, <- app_assoc; reflexivity).
        assert (hrM2 : runS (qsOfBool q) (BTree_toBools m2 ++ [b2; b1]) = Some qf)
          by (rewrite <- hM2; exact hrM).
        destruct (runS_prefix_some hrM2) as [q2 [hr2 hrr2]].
        rewrite (checkSQ01_of_runS hwf2 hr2).
        destruct (isS01 q2) eqn:hs2.
        -- cbn [fst snd].
           refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrr2 hqf)
                        (conj (conj hwf2 (ex_intro _ q2 (conj hr2 (proj1 (isS01_iff q2) hs2)))) _)).
           rewrite hM2, (emitSList_append _ _ _ hr2). reflexivity.
        -- pose proof (popBack_spec hwf2) as hpb3.
           destruct (BTree_popBack m2) as [[m3 |] b3]; cbn [fst snd optToBools] in hpb3.
           ++ destruct hpb3 as [hwf3 hbits3].
              assert (hM3 : BTree_toBools M = BTree_toBools m3 ++ [b3; b2; b1])
                by (rewrite hM2, hbits3, <- app_assoc; reflexivity).
              assert (hrM3 : runS (qsOfBool q) (BTree_toBools m3 ++ [b3; b2; b1]) = Some qf)
                by (rewrite <- hM3; exact hrM).
              destruct (runS_prefix_some hrM3) as [q3 [hr3 hrr3]].
              rewrite (checkSQ01_of_runS hwf3 hr3).
              destruct (isS01 q3) eqn:hs3.
              ** cbn [fst snd].
                 refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrr3 hqf)
                              (conj (conj hwf3 (ex_intro _ q3 (conj hr3 (proj1 (isS01_iff q3) hs3)))) _)).
                 rewrite hM3, (emitSList_append _ _ _ hr3). reflexivity.
              ** pose proof (popBack_spec hwf3) as hpb4.
                 destruct (BTree_popBack m3) as [[m4 |] b4]; cbn [fst snd optToBools] in hpb4.
                 --- destruct hpb4 as [hwf4 hbits4].
                     assert (hM4 : BTree_toBools M = BTree_toBools m4 ++ [b4; b3; b2; b1])
                       by (rewrite hM3, hbits4, <- app_assoc; reflexivity).
                     assert (hrM4 : runS (qsOfBool q) (BTree_toBools m4 ++ [b4; b3; b2; b1]) = Some qf)
                       by (rewrite <- hM4; exact hrM).
                     destruct (runS_prefix_some hrM4) as [q4 [hr4 hrr4]].
                     rewrite (checkSQ01_of_runS hwf4 hr4).
                     destruct (isS01 q4) eqn:hs4.
                     +++ cbn [fst snd].
                         refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrr4 hqf)
                                      (conj (conj hwf4 (ex_intro _ q4 (conj hr4 (proj1 (isS01_iff q4) hs4)))) _)).
                         rewrite hM4, (emitSList_append _ _ _ hr4). reflexivity.
                     +++ pose proof (popBack_spec hwf4) as hpb5.
                         destruct (BTree_popBack m4) as [[m5 |] b5]; cbn [fst snd optToBools] in hpb5.
                         *** destruct hpb5 as [hwf5 hbits5].
                             assert (hM5 : BTree_toBools M = BTree_toBools m5 ++ [b5; b4; b3; b2; b1])
                               by (rewrite hM4, hbits5, <- app_assoc; reflexivity).
                             assert (hrM5 : runS (qsOfBool q) (BTree_toBools m5 ++ [b5; b4; b3; b2; b1]) = Some qf)
                               by (rewrite <- hM5; exact hrM).
                             destruct (runS_prefix_some hrM5) as [q5 [hr5 hrr5]].
                             assert (hq5_at : QsOpt_toQsOr (sQAt m5 (Qs_toOpt (qsOfBool q))) = q5)
                               by (rewrite (tree_sQAt_eq hwf5), hr5, Qs_toOpt_toQsOr; reflexivity).
                             rewrite hq5_at.
                             assert (hq4_eq : stepSNext q5 b5 = Some q4).
                             { rewrite hbits5, runS_append, hr5 in hr4. cbn [runS] in hr4.
                               destruct (stepSNext q5 b5); exact hr4. }
                             assert (hq3_eq : runS q5 [b5; b4] = Some q3).
                             { assert (hsub : BTree_toBools m3 = BTree_toBools m5 ++ [b5; b4])
                                 by (rewrite hbits4, hbits5, <- app_assoc; reflexivity).
                               rewrite hsub, runS_append, hr5 in hr3. exact hr3. }
                             assert (hq2_eq : runS q5 [b5; b4; b3] = Some q2).
                             { assert (hsub : BTree_toBools m2 = BTree_toBools m5 ++ [b5; b4; b3])
                                 by (rewrite hbits3, hbits4, hbits5, <- !app_assoc; reflexivity).
                               rewrite hsub, runS_append, hr5 in hr2. exact hr2. }
                             assert (hq1_eq : runS q5 [b5; b4; b3; b2] = Some q1).
                             { assert (hsub : BTree_toBools m1 = BTree_toBools m5 ++ [b5; b4; b3; b2])
                                 by (rewrite hbits2, hbits3, hbits4, hbits5, <- !app_assoc; reflexivity).
                               rewrite hsub, runS_append, hr5 in hr1. exact hr1. }
                             assert (h501 : q5 = qs0 \/ q5 = qs1).
                             { pose proof (s_return_le5_bool q5 b5 b4 b3 b2 b1) as hret.
                               unfold check_s_return_le5_one in hret.
                               rewrite hrr5, (proj2 (isS01_iff qf) hqf),
                                       hq4_eq, hq3_eq, hq2_eq, hq1_eq in hret.
                               cbn [isS01Opt] in hret.
                               rewrite hs4, hs3, hs2, hs1, !orb_false_r in hret.
                               exact (proj1 (isS01_iff q5) hret). }
                             cbn [fst snd].
                             refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrr5 hqf)
                                          (conj (conj hwf5 (ex_intro _ q5 (conj hr5 h501))) _)).
                             rewrite hM5, (emitSList_append _ _ _ hr5). reflexivity.
                         *** destruct hpb5 as [_ hbits5]. cbn [app] in hbits5.
                             assert (hM5 : BTree_toBools M = [b5; b4; b3; b2; b1]) by (rewrite hM4, hbits5; reflexivity).
                             cbn [fst snd]. rewrite hM5 in hrM |- *.
                             refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrM hqf) (conj I _)).
                             rewrite app_nil_r. reflexivity.
                 --- destruct hpb4 as [_ hbits4]. cbn [app] in hbits4.
                     assert (hM4 : BTree_toBools M = [b4; b3; b2; b1]) by (rewrite hM3, hbits4; reflexivity).
                     cbn [fst snd]. rewrite hM4 in hrM |- *.
                     refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrM hqf) (conj I _)).
                     rewrite app_nil_r. reflexivity.
           ++ destruct hpb3 as [_ hbits3]. cbn [app] in hbits3.
              assert (hM3 : BTree_toBools M = [b3; b2; b1]) by (rewrite hM2, hbits3; reflexivity).
              cbn [fst snd]. rewrite hM3 in hrM |- *.
              refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrM hqf) (conj I _)).
              rewrite app_nil_r. reflexivity.
      * destruct hpb2 as [_ hbits2]. cbn [app] in hbits2.
        assert (hM2 : BTree_toBools M = [b2; b1]) by (rewrite hbits1, hbits2; reflexivity).
        cbn [fst snd]. rewrite hM2 in hrM |- *.
        refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrM hqf) (conj I _)).
        rewrite app_nil_r. reflexivity.
  - destruct hpb1 as [_ hbits1]. cbn [app] in hbits1.
    cbn [fst snd]. rewrite hbits1 in hrM |- *.
    refine (conj (runS_s01_nonempty _ _ _ (cons_ne_nil _ _) hrM hqf) (conj I _)).
    rewrite app_nil_r. reflexivity.
Qed.

Lemma popLastAtomABase_spec {M : BTree} (hWF : WFSegR (midRA0 M)) :
  let res := popLastAtomABase M in
  fst res <> [] /\
  (match snd res with None => True | Some M' => WFSegR (midRA0 M') end) /\
  emitAList qa0 (BTree_toBools M) ++ [3] =
    fst res ++ match snd res with None => [] | Some M' => emitAList qa0 (BTree_toBools M') ++ [3] end.
Proof.
  destruct hWF as [hM hrM].
  assert (hne_a0 : forall (xs : list bool), xs <> [] -> runA qa0 xs = Some qa0 -> emitAList qa0 xs <> []).
  { intros [| b xs'] hne hr; [contradiction |].
    cbn [runA] in hr. destruct (stepANext qa0 b) as [qb |] eqn:hb; [| discriminate].
    cbn [emitAList]. rewrite hb. intro heq. apply app_eq_nil in heq.
    destruct b; cbn [emitABit] in heq; destruct heq as [_ hnil]; discriminate. }
  assert (hsnoc_ne : forall (xs : list nat), xs ++ [3] <> []).
  { intros xs h. apply app_eq_nil in h. destruct h as [_ h3]. discriminate. }
  unfold popLastAtomABase.
  pose proof (popBack_spec hM) as hpb1.
  destruct (BTree_popBack M) as [[m1 |] b1]; cbn [fst snd optToBools] in hpb1.
  - destruct hpb1 as [hwf1 hbits1].
    assert (hrM1 : runA qa0 (BTree_toBools m1 ++ [b1]) = Some qa0) by (rewrite <- hbits1; exact hrM).
    destruct (runA_prefix_some hrM1) as [q1 [hr1 hrr1]].
    rewrite (isA0At_of_runA hwf1 hr1).
    destruct (isA0 q1) eqn:hs1.
    + destruct q1; try discriminate. cbn [fst snd].
      refine (conj (hne_a0 [b1] (cons_ne_nil _ _) hrr1) (conj (conj hwf1 hr1) _)).
      rewrite hbits1, (emitAList_append _ _ _ hr1), <- app_assoc. reflexivity.
    + pose proof (popBack_spec hwf1) as hpb2.
      destruct (BTree_popBack m1) as [[m2 |] b2]; cbn [fst snd optToBools] in hpb2.
      * destruct hpb2 as [hwf2 hbits2].
        assert (hM2 : BTree_toBools M = BTree_toBools m2 ++ [b2; b1])
          by (rewrite hbits1, hbits2, <- app_assoc; reflexivity).
        assert (hrM2 : runA qa0 (BTree_toBools m2 ++ [b2; b1]) = Some qa0)
          by (rewrite <- hM2; exact hrM).
        destruct (runA_prefix_some hrM2) as [q2 [hr2 hrr2]].
        rewrite (isA0At_of_runA hwf2 hr2).
        destruct (isA0 q2) eqn:hs2.
        -- destruct q2; try discriminate. cbn [fst snd].
           refine (conj (hne_a0 [b2; b1] (cons_ne_nil _ _) hrr2) (conj (conj hwf2 hr2) _)).
           rewrite hM2, (emitAList_append _ _ _ hr2), <- app_assoc. reflexivity.
        -- pose proof (popBack_spec hwf2) as hpb3.
           destruct (BTree_popBack m2) as [[m3 |] b3]; cbn [fst snd optToBools] in hpb3.
           ++ destruct hpb3 as [hwf3 hbits3].
              assert (hM3 : BTree_toBools M = BTree_toBools m3 ++ [b3; b2; b1])
                by (rewrite hM2, hbits3, <- app_assoc; reflexivity).
              assert (hrM3 : runA qa0 (BTree_toBools m3 ++ [b3; b2; b1]) = Some qa0)
                by (rewrite <- hM3; exact hrM).
              destruct (runA_prefix_some hrM3) as [q3 [hr3 hrr3]].
              rewrite (isA0At_of_runA hwf3 hr3).
              destruct (isA0 q3) eqn:hs3.
              ** destruct q3; try discriminate. cbn [fst snd].
                 refine (conj (hne_a0 [b3; b2; b1] (cons_ne_nil _ _) hrr3) (conj (conj hwf3 hr3) _)).
                 rewrite hM3, (emitAList_append _ _ _ hr3), <- app_assoc. reflexivity.
              ** pose proof (popBack_spec hwf3) as hpb4.
                 destruct (BTree_popBack m3) as [[m4 |] b4]; cbn [fst snd optToBools] in hpb4.
                 --- destruct hpb4 as [hwf4 hbits4].
                     assert (hM4 : BTree_toBools M = BTree_toBools m4 ++ [b4; b3; b2; b1])
                       by (rewrite hM3, hbits4, <- app_assoc; reflexivity).
                     assert (hrM4 : runA qa0 (BTree_toBools m4 ++ [b4; b3; b2; b1]) = Some qa0)
                       by (rewrite <- hM4; exact hrM).
                     destruct (runA_prefix_some hrM4) as [q4 [hr4 hrr4]].
                     assert (hq3_eq : stepANext q4 b4 = Some q3).
                     { rewrite hbits4, runA_append, hr4 in hr3. cbn [runA] in hr3.
                       destruct (stepANext q4 b4); exact hr3. }
                     assert (hq2_eq : runA q4 [b4; b3] = Some q2).
                     { assert (hsub : BTree_toBools m2 = BTree_toBools m4 ++ [b4; b3])
                         by (rewrite hbits3, hbits4, <- app_assoc; reflexivity).
                       rewrite hsub, runA_append, hr4 in hr2. exact hr2. }
                     assert (hq1_eq : runA q4 [b4; b3; b2] = Some q1).
                     { assert (hsub : BTree_toBools m1 = BTree_toBools m4 ++ [b4; b3; b2])
                         by (rewrite hbits2, hbits3, hbits4, <- !app_assoc; reflexivity).
                       rewrite hsub, runA_append, hr4 in hr1. exact hr1. }
                     assert (h40 : q4 = qa0).
                     { pose proof (a_return_le4_bool q4 b4 b3 b2 b1) as hret.
                       unfold check_a_return_le4_one in hret.
                       rewrite hrr4, hq3_eq, hq2_eq, hq1_eq in hret.
                       cbn [isA0 isA0Opt] in hret.
                       rewrite hs3, hs2, hs1, !orb_false_r in hret.
                       destruct q4; cbn in hret; try discriminate; reflexivity. }
                     subst q4. cbn [fst snd].
                     refine (conj (hne_a0 [b4; b3; b2; b1] (cons_ne_nil _ _) hrr4) (conj (conj hwf4 hr4) _)).
                     rewrite hM4, (emitAList_append _ _ _ hr4), <- app_assoc. reflexivity.
                 --- destruct hpb4 as [_ hbits4]. cbn [app] in hbits4.
                     assert (hM4 : BTree_toBools M = [b4; b3; b2; b1]) by (rewrite hM3, hbits4; reflexivity).
                     cbn [fst snd]. rewrite hM4, app_nil_r. exact (conj (hsnoc_ne _) (conj I eq_refl)).
           ++ destruct hpb3 as [_ hbits3]. cbn [app] in hbits3.
              assert (hM3 : BTree_toBools M = [b3; b2; b1]) by (rewrite hM2, hbits3; reflexivity).
              cbn [fst snd]. rewrite hM3, app_nil_r. exact (conj (hsnoc_ne _) (conj I eq_refl)).
      * destruct hpb2 as [_ hbits2]. cbn [app] in hbits2.
        assert (hM2 : BTree_toBools M = [b2; b1]) by (rewrite hbits1, hbits2; reflexivity).
        cbn [fst snd]. rewrite hM2, app_nil_r. exact (conj (hsnoc_ne _) (conj I eq_refl)).
  - destruct hpb1 as [_ hbits1]. cbn [app] in hbits1.
    cbn [fst snd]. rewrite hbits1, app_nil_r. exact (conj (hsnoc_ne _) (conj I eq_refl)).
Qed.

Lemma unconsR_none {Rstk : RStack} (hR : WFR Rstk) (h : unconsR Rstk = None) :
  expandR Rstk = [].
Proof.
  destruct Rstk as [| [v | q M | M | [| k']] Rs]; cbn [unconsR] in h.
  - reflexivity.
  - discriminate.
  - pose proof (popLastAtomSBase_spec q (proj1 hR)) as hsp.
    destruct (popLastAtomS q M) as [[| d ds] M']; cbn [fst] in hsp.
    + exfalso. exact (proj1 hsp eq_refl).
    + discriminate.
  - pose proof (popLastAtomABase_spec (proj1 hR)) as hsp.
    destruct (popLastAtomABase M) as [[| d ds] M']; cbn [fst] in hsp.
    + exfalso. exact (proj1 hsp eq_refl).
    + discriminate.
  - discriminate.
  - discriminate.
Qed.

Lemma unconsR_some {Rstk : RStack} (hR : WFR Rstk) {d : nat} {Rt : RStack}
    (h : unconsR Rstk = Some (d, Rt)) :
  WFR Rt /\ expandR Rstk = d :: expandR Rt.
Proof.
  destruct Rstk as [| [v | q M | M | [| k']] Rs]; cbn [unconsR] in h.
  - discriminate.
  - injection h as <- <-. exact (conj (proj2 hR) eq_refl).
  - pose proof (popLastAtomSBase_spec q (proj1 hR)) as hsp.
    destruct (popLastAtomS q M) as [[| d0 ds] [t |]]; cbn [fst snd] in hsp.
    + exfalso. exact (proj1 hsp eq_refl).
    + exfalso. exact (proj1 hsp eq_refl).
    + injection h as <- <-.
      split; [exact (wf_prependDigitsR ds (Rstk := midR q t :: Rs) (conj (proj1 (proj2 hsp)) (proj2 hR))) |].
      cbn [expandR expandSegR]. rewrite expandR_prependDigitsR.
      cbn [expandR expandSegR]. rewrite (proj2 (proj2 hsp)), <- app_assoc. reflexivity.
    + injection h as <- <-.
      split; [exact (wf_prependDigitsR ds (proj2 hR)) |].
      cbn [expandR expandSegR]. rewrite expandR_prependDigitsR.
      rewrite (proj2 (proj2 hsp)), app_nil_r. reflexivity.
  - pose proof (popLastAtomABase_spec (proj1 hR)) as hsp.
    destruct (popLastAtomABase M) as [[| d0 ds] [t |]]; cbn [fst snd] in hsp.
    + exfalso. exact (proj1 hsp eq_refl).
    + exfalso. exact (proj1 hsp eq_refl).
    + injection h as <- <-.
      split; [exact (wf_prependDigitsR ds (Rstk := midRA0 t :: Rs) (conj (proj1 (proj2 hsp)) (proj2 hR))) |].
      cbn [expandR expandSegR]. rewrite expandR_prependDigitsR.
      cbn [expandR expandSegR]. rewrite (proj2 (proj2 hsp)), <- app_assoc. reflexivity.
    + injection h as <- <-.
      split; [exact (wf_prependDigitsR ds (proj2 hR)) |].
      cbn [expandR expandSegR]. rewrite expandR_prependDigitsR.
      rewrite (proj2 (proj2 hsp)), app_nil_r. reflexivity.
  - injection h as <- <-. exact (conj (proj2 hR) eq_refl).
  - injection h as <- <-. exact (conj (conj I (proj2 hR)) eq_refl).
Qed.

Lemma wf_bumpL {Lstk : LStack} (hL : WFL Lstk) : WFL (bumpL Lstk).
Proof.
  unfold bumpL. destruct (unconsL Lstk) as [[a Ltl] |] eqn:hu.
  - exact (conj I (proj1 (unconsL_some hL hu))).
  - exact (conj I I).
Qed.

Lemma expandL_bumpL {Lstk : LStack} (hL : WFL Lstk) :
  expandL (bumpL Lstk) = rawBump (expandL Lstk).
Proof.
  unfold bumpL. destruct (unconsL Lstk) as [[a Ltl] |] eqn:hu.
  - rewrite (proj2 (unconsL_some hL hu)). reflexivity.
  - rewrite (unconsL_none hu). reflexivity.
Qed.

Lemma wf_bumpR {Rstk : RStack} (hR : WFR Rstk) : WFR (bumpR Rstk).
Proof.
  unfold bumpR. destruct (unconsR Rstk) as [[d Rt] |] eqn:hu.
  - exact (conj I (proj1 (unconsR_some hR hu))).
  - exact (conj I I).
Qed.

Lemma expandR_bumpR {Rstk : RStack} (hR : WFR Rstk) :
  expandR (bumpR Rstk) = rawBump (expandR Rstk).
Proof.
  unfold bumpR. destruct (unconsR Rstk) as [[d Rt] |] eqn:hu.
  - rewrite (proj2 (unconsR_some hR hu)). reflexivity.
  - rewrite (unconsR_none hR hu). reflexivity.
Qed.

Lemma wf_bumpR3 {Rstk : RStack} (hR : WFR Rstk) : WFR (bumpR3 Rstk).
Proof.
  destruct Rstk as [| [v | | |] Rt];
    first [exact (conj I (proj2 hR)) | exact (wf_bumpR (wf_bumpR (wf_bumpR hR)))].
Qed.

Lemma expandR_bumpR3 {Rstk : RStack} (hR : WFR Rstk) :
  expandR (bumpR3 Rstk) = rawBump (rawBump (rawBump (expandR Rstk))).
Proof.
  destruct Rstk as [| [v | | |] Rt]; cbn [bumpR3].
  - rewrite (expandR_bumpR (wf_bumpR (wf_bumpR hR))), (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). reflexivity.
  - cbn [expandR expandSegR rawBump app]. f_equal. lia.
  - rewrite (expandR_bumpR (wf_bumpR (wf_bumpR hR))), (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). reflexivity.
  - rewrite (expandR_bumpR (wf_bumpR (wf_bumpR hR))), (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). reflexivity.
  - rewrite (expandR_bumpR (wf_bumpR (wf_bumpR hR))), (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). reflexivity.
Qed.

Lemma wf_bumpR6 {Rstk : RStack} (hR : WFR Rstk) : WFR (bumpR6 Rstk).
Proof.
  destruct Rstk as [| [v | | |] Rt];
    first [exact (conj I (proj2 hR))
          | exact (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR))))))].
Qed.

Lemma expandR_bumpR6 {Rstk : RStack} (hR : WFR Rstk) :
  expandR (bumpR6 Rstk) = rawBump (rawBump (rawBump (rawBump (rawBump (rawBump (expandR Rstk)))))).
Proof.
  destruct Rstk as [| [v | | |] Rt]; cbn [bumpR6].
  - rewrite (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR)))))),
            (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR))))),
            (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR)))),
            (expandR_bumpR (wf_bumpR (wf_bumpR hR))),
            (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). reflexivity.
  - cbn [expandR expandSegR rawBump app]. f_equal. lia.
  - rewrite (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR)))))),
            (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR))))),
            (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR)))),
            (expandR_bumpR (wf_bumpR (wf_bumpR hR))),
            (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). reflexivity.
  - rewrite (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR)))))),
            (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR))))),
            (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR)))),
            (expandR_bumpR (wf_bumpR (wf_bumpR hR))),
            (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). reflexivity.
  - rewrite (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR)))))),
            (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR))))),
            (expandR_bumpR (wf_bumpR (wf_bumpR (wf_bumpR hR)))),
            (expandR_bumpR (wf_bumpR (wf_bumpR hR))),
            (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). reflexivity.
Qed.

Lemma expandL_cons_nonempty (s : SegL) (Ls : LStack) :
  exists a Ltl, expandL (s :: Ls) = a :: Ltl.
Proof.
  destruct s as [v | t].
  - exists v, (expandL Ls). reflexivity.
  - destruct (BTree_toBools t) as [| b bs] eqn:h.
    + exfalso. exact (toBools_nonempty t h).
    + exists (bitNat b), (List.map bitNat bs ++ expandL Ls).
      cbn [expandL expandSegL]. unfold BTree_toDigits. rewrite h. reflexivity.
Qed.

Lemma expandR_cons_nonempty {s : SegR} {Rs : RStack} (hR : WFR (s :: Rs)) :
  exists d Rt, expandR (s :: Rs) = d :: Rt.
Proof.
  destruct (unconsR (s :: Rs)) as [[d Rt] |] eqn:hru.
  - exists d, (expandR Rt). exact (proj2 (unconsR_some hR hru)).
  - exfalso. pose proof (unconsR_none hR hru) as h0.
    destruct s as [v | q M | M | k]; cbn [expandR expandSegR] in h0.
    + discriminate.
    + destruct (proj1 hR) as [_ [qf [hrM hqf]]].
      apply app_eq_nil in h0.
      exact (runS_s01_nonempty _ _ _ (toBools_nonempty M) hrM hqf (proj1 h0)).
    + apply app_eq_nil in h0. destruct h0 as [h0 _].
      apply app_eq_nil in h0. destruct h0 as [_ h3]. discriminate.
    + discriminate.
Qed.

(* ========================================================================== *)
(* Section 6: Derived Stack Rules & Automaton Soundness                       *)
(* ========================================================================== *)

Lemma rule_BL_cons_rawBump (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBL (a :: Ls) (rawBump Rs) -[ tm ]->*
  encodeRawMode rmDL (a :: Ls) (rawBump Rs).
Proof.
  destruct Rs as [| r Rt]; cbn [rawBump].
  - exact (rule_BL_cons_cons a 0 Ls []).
  - exact (rule_BL_cons_cons a (S r) Ls Rt).
Qed.

Lemma rule_BR_d1 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) (1 :: Rs) -[ tm ]->*
  encodeRawMode rmBR (1 :: a :: Ls) Rs.
Proof.
  exact (s_trans (rule_BR_sR (a :: Ls) Rs 0) (rule_DL_s_0 a Ls Rs)).
Qed.

Lemma rule_BR_d2 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) (2 :: Rs) -[ tm ]->*
  encodeRawMode rmBR (0 :: a :: Ls) (rawBump (rawBump Rs)).
Proof.
  exact (s_trans (rule_BR_sR (a :: Ls) Rs 1) (rule_DL_s_1 a Ls Rs)).
Qed.

Lemma rule_BR_d3 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) (3 :: Rs) -[ tm ]->*
  encodeRawMode rmBR (0 :: 1 :: a :: Ls) Rs.
Proof.
  exact (s_trans (s_trans (rule_BR_sR (a :: Ls) Rs 2) (rule_DL_s_g2 a 0 Ls Rs))
                 (rule_ER_0 (1 :: a :: Ls) Rs)).
Qed.

Lemma rule_BR_d4 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) (4 :: Rs) -[ tm ]->*
  encodeRawMode rmDL (0 :: 1 :: a :: Ls) (rawBump Rs).
Proof.
  exact (s_trans (s_trans (s_trans (rule_BR_sR (a :: Ls) Rs 3) (rule_DL_s_g2 a 1 Ls Rs))
                          (rule_ER_1 (1 :: a :: Ls) Rs))
                 (rule_BL_cons_rawBump 0 (1 :: a :: Ls) Rs)).
Qed.

Lemma rule_BR_d5 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) (5 :: Rs) -[ tm ]->*
  encodeRawMode rmBR (0 :: 0 :: 1 :: a :: Ls) Rs.
Proof.
  exact (s_trans (s_trans (s_trans (rule_BR_sR (a :: Ls) Rs 4) (rule_DL_s_g2 a 2 Ls Rs))
                          (rule_ER_g2 0 (1 :: a :: Ls) Rs))
                 (rule_ER_0 (0 :: 1 :: a :: Ls) Rs)).
Qed.

Lemma rule_BR_d6 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) (6 :: Rs) -[ tm ]->*
  encodeRawMode rmDL (0 :: 0 :: 1 :: a :: Ls) (rawBump Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (rule_BR_sR (a :: Ls) Rs 5) (rule_DL_s_g2 a 3 Ls Rs))
                                   (rule_ER_g2 1 (1 :: a :: Ls) Rs))
                          (rule_ER_1 (0 :: 1 :: a :: Ls) Rs))
                 (rule_BL_cons_rawBump 0 (0 :: 1 :: a :: Ls) Rs)).
Qed.

Lemma rule_BR_d7 (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) (7 :: Rs) -[ tm ]->*
  encodeRawMode rmBR (0 :: 0 :: 0 :: 1 :: a :: Ls) Rs.
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (rule_BR_sR (a :: Ls) Rs 6) (rule_DL_s_g2 a 4 Ls Rs))
                                   (rule_ER_g2 2 (1 :: a :: Ls) Rs))
                          (rule_ER_g2 0 (0 :: 1 :: a :: Ls) Rs))
                 (rule_ER_0 (0 :: 0 :: 1 :: a :: Ls) Rs)).
Qed.

Lemma rule_DL_wall_010_any (Rs : list nat) :
  encodeRawMode rmDL [0; 1; 0] Rs -[ tm ]->* encodeRawMode rmBR [0; 0; 1] (1 :: Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (s_trans
           (rule_DL_0s 0 [0] Rs)
           (rule_DL_00_nil (1 :: Rs)))
           (rule_DL_nil (1 :: 1 :: Rs)))
           (rule_BL_nil_s 2 (1 :: Rs)))
           (rule_ER_g2 0 [1] (1 :: Rs)))
           (rule_ER_0 [0; 1] (1 :: Rs))).
Qed.

Lemma rule_DL_001_cons (d : nat) (Rs : list nat) :
  encodeRawMode rmDL [0; 0; 1] (d :: Rs) -[ tm ]->* encodeRawMode rmBR [0; 0; 1] (S (S d) :: Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans
           (rule_DL_00s 0 [] (d :: Rs))
           (rule_ER_g2 1 [0] (d :: Rs)))
           (rule_ER_1 [0; 0] (d :: Rs)))
           (rule_BL_cons_cons 0 (S d) [0; 0] Rs))
           (rule_DL_000 [] (S d :: Rs)))
           (rule_BL_nil_s 2 (S (S d) :: Rs)))
           (rule_ER_g2 0 [1] (S (S d) :: Rs)))
           (rule_ER_0 [0; 1] (S (S d) :: Rs))).
Qed.

Lemma rule_DL_wall_010 (Rs : list nat) :
  encodeRawMode rmDL [0; 1; 0] (3 :: Rs) -[ tm ]->* encodeRawMode rmBR [0; 0; 1] (1 :: 3 :: Rs).
Proof. exact (rule_DL_wall_010_any (3 :: Rs)). Qed.

Lemma rule_DL_wall_0001 (Rs : list nat) :
  encodeRawMode rmDL [0; 0; 0; 1] (1 :: Rs) -[ tm ]->* encodeRawMode rmBR [0; 0; 1] (1 :: 3 :: Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (s_trans
           (rule_DL_000 [1] (1 :: Rs))
           (rule_BL_cons_cons 1 3 [] (2 :: Rs)))
           (rule_DL_s_g2 0 1 [] (2 :: Rs)))
           (rule_ER_1 [1; 0] (2 :: Rs)))
           (rule_BL_cons_cons 0 3 [1; 0] Rs))
           (rule_DL_wall_010 Rs)).
Qed.

Lemma rule_DL_wall_1_33 (Rs : list nat) :
  encodeRawMode rmDL [1] (3 :: 3 :: Rs) -[ tm ]->* encodeRawMode rmBR [0; 0; 1] (1 :: 4 :: Rs).
Proof.
  exact (s_trans (s_trans (s_trans
           (rule_DL_s_g2 0 1 [] (3 :: Rs))
           (rule_ER_1 [1; 0] (3 :: Rs)))
           (rule_BL_cons_cons 0 4 [1; 0] Rs))
           (rule_DL_wall_010_any (4 :: Rs))).
Qed.

Lemma rule_DL_wall_11 (Rs : list nat) :
  encodeRawMode rmDL [1; 1] (3 :: Rs) -[ tm ]->* encodeRawMode rmBR [0; 0; 1] (3 :: rawBump Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans
           (rule_DL_s_g2 0 1 [1] Rs)
           (rule_ER_1 [1; 0; 1] Rs))
           (rule_BL_cons_rawBump 0 [1; 0; 1] Rs))
           (rule_DL_0s 0 [0; 1] (rawBump Rs)))
           (rule_DL_001_cons 1 (rawBump Rs))).
Qed.

Lemma rule_DL_wall_1001 (Rs : list nat) :
  encodeRawMode rmDL [1; 0; 0; 1] (3 :: Rs) -[ tm ]->*
  encodeRawMode rmBR [1] (1 :: 3 :: 2 :: rawBump Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans
           (rule_DL_s_g2 0 1 [0; 0; 1] Rs)
           (rule_ER_1 [1; 0; 0; 0; 1] Rs))
           (rule_BL_cons_rawBump 0 [1; 0; 0; 0; 1] Rs))
           (rule_DL_0s 0 [0; 0; 0; 1] (rawBump Rs)))
           (rule_DL_000 [0; 1] (1 :: rawBump Rs)))
           (rule_BL_cons_cons 0 3 [1] (2 :: rawBump Rs)))
           (rule_DL_0s 0 [] (3 :: 2 :: rawBump Rs)))
           (rule_DL_0_nil (1 :: 3 :: 2 :: rawBump Rs))).
Qed.

Lemma rule_DL_11 (a : nat) (W Rs : list nat) :
  encodeRawMode rmDL (1 :: 1 :: a :: W) (3 :: Rs) -[ tm ]->*
  encodeRawMode rmDL (a :: W) (3 :: 3 :: rawBump Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans
           (rule_DL_s_g2 0 1 (1 :: a :: W) Rs)
           (rule_ER_1 (1 :: 0 :: 1 :: a :: W) Rs))
           (rule_BL_cons_rawBump 0 (1 :: 0 :: 1 :: a :: W) Rs))
           (rule_DL_0s 0 (0 :: 1 :: a :: W) (rawBump Rs)))
           (rule_DL_00s 0 (a :: W) (1 :: rawBump Rs)))
           (rule_ER_g2 1 (0 :: a :: W) (1 :: rawBump Rs)))
           (rule_ER_1 (0 :: 0 :: a :: W) (1 :: rawBump Rs)))
           (rule_BL_cons_cons 0 2 (0 :: 0 :: a :: W) (rawBump Rs)))
           (rule_DL_000 (a :: W) (2 :: rawBump Rs)))
           (rule_BL_cons_cons a 3 W (3 :: rawBump Rs))).
Qed.

Lemma rule_DL_wall_111_32 (Rs : list nat) :
  encodeRawMode rmDL [1; 1; 1] (3 :: 2 :: Rs) -[ tm ]->*
  encodeRawMode rmBR [0; 0; 1] (1 :: 4 :: 3 :: Rs).
Proof.
  exact (s_trans (rule_DL_11 1 [] (2 :: Rs)) (rule_DL_wall_1_33 (3 :: Rs))).
Qed.

Lemma rule_DL_wall_1011001 (Rs : list nat) :
  encodeRawMode rmDL [1; 0; 1; 1; 0; 0; 1] (3 :: Rs) -[ tm ]->*
  encodeRawMode rmBR [0; 0; 1] (5 :: 3 :: 3 :: rawBump Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans
           (rule_DL_s_g2 0 1 [0; 1; 1; 0; 0; 1] Rs)
           (rule_ER_1 [1; 0; 0; 1; 1; 0; 0; 1] Rs))
           (rule_BL_cons_rawBump 0 [1; 0; 0; 1; 1; 0; 0; 1] Rs))
           (rule_DL_0s 0 [0; 0; 1; 1; 0; 0; 1] (rawBump Rs)))
           (rule_DL_000 [1; 1; 0; 0; 1] (1 :: rawBump Rs)))
           (rule_BL_cons_cons 1 3 [1; 0; 0; 1] (2 :: rawBump Rs)))
           (rule_DL_11 0 [0; 1] (2 :: rawBump Rs)))
           (rule_DL_001_cons 3 (3 :: 3 :: rawBump Rs))).
Qed.

Lemma rule_BR_wall_1_4 (Rs : list nat) :
  encodeRawMode rmBR [0; 0; 1] (1 :: 4 :: Rs) -[ tm ]->*
  encodeRawMode rmBR [1; 0; 1; 1; 0; 0; 1] (rawBump Rs).
Proof.
  exact (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans
           (rule_BR_d1 0 [0; 1] (4 :: Rs))
           (rule_BR_d4 1 [0; 0; 1] Rs))
           (rule_DL_0s 0 [1; 0; 0; 1] (rawBump Rs)))
           (rule_DL_0s 0 [0; 0; 1] (1 :: rawBump Rs)))
           (rule_DL_wall_0001 (1 :: rawBump Rs)))
           (rule_BR_d1 0 [0; 1] (3 :: 1 :: rawBump Rs)))
           (rule_BR_d3 1 [0; 0; 1] (1 :: rawBump Rs)))
           (rule_BR_d1 0 [1; 1; 0; 0; 1] (rawBump Rs))).
Qed.

Lemma rule_BR_wall_3_6 (Rs : list nat) :
  encodeRawMode rmBR [0; 0; 1] (3 :: 6 :: Rs) -[ tm ]->*
  encodeRawMode rmBR [0; 1; 0; 1; 1; 0; 0; 1] (rawBump (rawBump (rawBump Rs))).
Proof.
  set (R3 := rawBump (rawBump (rawBump Rs))).
  assert (h1 : encodeRawMode rmBR [0; 0; 1] (3 :: 6 :: Rs) -[ tm ]->*
               encodeRawMode rmDL [0; 0; 0; 1] (1 :: 3 :: R3)).
  { exact (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans
             (rule_BR_d3 0 [0; 1] (6 :: Rs))
             (rule_BR_d6 0 [1; 0; 0; 1] Rs))
             (rule_DL_00s 0 [0; 1; 0; 0; 1] (rawBump Rs)))
             (rule_ER_g2 1 [0; 0; 1; 0; 0; 1] (rawBump Rs)))
             (rule_ER_1 [0; 0; 0; 1; 0; 0; 1] (rawBump Rs)))
             (rule_BL_cons_rawBump 0 [0; 0; 0; 1; 0; 0; 1] (rawBump Rs)))
             (rule_DL_000 [0; 1; 0; 0; 1] (rawBump (rawBump Rs))))
             (rule_BL_cons_cons 0 3 [1; 0; 0; 1] R3))
             (rule_DL_0s 0 [0; 0; 1] (3 :: R3))). }
  assert (h2 := rule_DL_wall_0001 (3 :: R3)).
  assert (h3 : encodeRawMode rmBR [0; 0; 1] (1 :: 3 :: 3 :: R3) -[ tm ]->*
               encodeRawMode rmBR [0; 1; 0; 1; 1; 0; 0; 1] R3).
  { exact (s_trans (s_trans
             (rule_BR_d1 0 [0; 1] (3 :: 3 :: R3))
             (rule_BR_d3 1 [0; 0; 1] (3 :: R3)))
             (rule_BR_d3 0 [1; 1; 0; 0; 1] R3)). }
  exact (s_trans (s_trans h1 h2) h3).
Qed.

Lemma rule_BR_wall_1_3_2_4 (Rs : list nat) :
  encodeRawMode rmBR [1] (1 :: 3 :: 2 :: 4 :: Rs) -[ tm ]->*
  encodeRawMode rmBR [0; 1; 0; 1; 1; 0; 0; 1]
    (rawBump (rawBump (rawBump (rawBump (rawBump (rawBump Rs)))))).
Proof.
  set (R3 := rawBump (rawBump (rawBump Rs))).
  assert (h1 : encodeRawMode rmBR [1] (1 :: 3 :: 2 :: 4 :: Rs) -[ tm ]->*
               encodeRawMode rmDL [0; 0; 0; 1; 1] (4 :: R3)).
  { exact (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans
           (s_trans (s_trans (s_trans (s_trans (s_trans (s_trans
             (rule_BR_d1 1 [] (3 :: 2 :: 4 :: Rs))
             (rule_BR_d3 1 [1] (2 :: 4 :: Rs)))
             (rule_BR_d2 0 [1; 1; 1] (4 :: Rs)))
             (rule_BR_d6 0 [0; 1; 1; 1] Rs))
             (rule_DL_00s 0 [0; 0; 1; 1; 1] (rawBump Rs)))
             (rule_ER_g2 1 [0; 0; 0; 1; 1; 1] (rawBump Rs)))
             (rule_ER_1 [0; 0; 0; 0; 1; 1; 1] (rawBump Rs)))
             (rule_BL_cons_rawBump 0 [0; 0; 0; 0; 1; 1; 1] (rawBump Rs)))
             (rule_DL_000 [0; 0; 1; 1; 1] (rawBump (rawBump Rs))))
             (rule_BL_cons_cons 0 3 [0; 1; 1; 1] R3))
             (rule_DL_00s 0 [1; 1] (3 :: R3)))
             (rule_ER_g2 1 [0; 1; 1] (3 :: R3)))
             (rule_ER_1 [0; 0; 1; 1] (3 :: R3)))
             (rule_BL_cons_cons 0 4 [0; 0; 1; 1] R3)). }
  assert (h2 : encodeRawMode rmDL [0; 0; 0; 1; 1] (4 :: R3) -[ tm ]->*
               encodeRawMode rmBR [0; 0; 1] (3 :: 6 :: R3)).
  { exact (s_trans (s_trans
             (rule_DL_000 [1; 1] (4 :: R3))
             (rule_BL_cons_cons 1 3 [1] (5 :: R3)))
             (rule_DL_wall_11 (5 :: R3))). }
  exact (s_trans (s_trans h1 h2) (rule_BR_wall_3_6 R3)).
Qed.

Lemma repeat_snoc {X : Type} (x : X) (n : nat) :
  repeat x (S n) = repeat x n ++ [x].
Proof.
  induction n as [| n ih]; cbn [repeat app]; [reflexivity | f_equal; exact ih].
Qed.

Lemma rule_DL_ones_pairs (m : nat) :
  forall (a : nat) (W Rs : list nat),
    encodeRawMode rmDL (repeat 1 (2 * S m) ++ a :: W) (3 :: Rs) -[ tm ]->*
    encodeRawMode rmDL (a :: W) (3 :: 3 :: repeat 4 m ++ rawBump Rs).
Proof.
  induction m as [| m ih]; intros a W Rs.
  - exact (rule_DL_11 a W Rs).
  - assert (h1 : encodeRawMode rmDL (1 :: 1 :: (repeat 1 (2 * S m) ++ a :: W)) (3 :: Rs) -[ tm ]->*
                 encodeRawMode rmDL (repeat 1 (2 * S m) ++ a :: W) (3 :: 3 :: rawBump Rs)).
    { replace (2 * S m) with (S (2 * m + 1)) by lia.
      cbn [repeat app]. exact (rule_DL_11 1 (repeat 1 (2 * m + 1) ++ a :: W) Rs). }
    pose proof (ih a W (3 :: rawBump Rs)) as h2.
    assert (hL_eq : repeat 1 (2 * S (S m)) ++ a :: W =
                    1 :: 1 :: (repeat 1 (2 * S m) ++ a :: W)).
    { replace (2 * S (S m)) with (S (S (2 * S m))) by lia. reflexivity. }
    assert (hR_eq : 3 :: 3 :: repeat 4 m ++ rawBump (3 :: rawBump Rs) =
                    3 :: 3 :: repeat 4 (S m) ++ rawBump Rs).
    { cbn [rawBump]. rewrite repeat_snoc, <- app_assoc. reflexivity. }
    rewrite hL_eq, <- hR_eq. exact (s_trans h1 h2).
Qed.

Lemma rule_ER_1_to_DL (Ls Rs : list nat) :
  encodeRawMode rmER Ls (1 :: Rs) -[ tm ]->* encodeRawMode rmDL (0 :: Ls) (rawBump Rs).
Proof.
  exact (s_trans (rule_ER_1 Ls Rs) (rule_BL_cons_rawBump 0 Ls Rs)).
Qed.

Lemma rule_ER_2_to_BR (Ls Rs : list nat) :
  encodeRawMode rmER Ls (2 :: Rs) -[ tm ]->* encodeRawMode rmBR (0 :: 0 :: Ls) Rs.
Proof. exact (s_trans (rule_ER_g2 0 Ls Rs) (rule_ER_0 (0 :: Ls) Rs)). Qed.

Lemma rule_ER_3_to_DL (Ls Rs : list nat) :
  encodeRawMode rmER Ls (3 :: Rs) -[ tm ]->* encodeRawMode rmDL (0 :: 0 :: Ls) (rawBump Rs).
Proof. exact (s_trans (rule_ER_g2 1 Ls Rs) (rule_ER_1_to_DL (0 :: Ls) Rs)). Qed.

Lemma rule_ER_4_to_BR (Ls Rs : list nat) :
  encodeRawMode rmER Ls (4 :: Rs) -[ tm ]->* encodeRawMode rmBR (0 :: 0 :: 0 :: Ls) Rs.
Proof. exact (s_trans (rule_ER_g2 2 Ls Rs) (rule_ER_2_to_BR (0 :: Ls) Rs)). Qed.

Lemma rule_ER_5_to_DL (Ls Rs : list nat) :
  encodeRawMode rmER Ls (5 :: Rs) -[ tm ]->* encodeRawMode rmDL (0 :: 0 :: 0 :: Ls) (rawBump Rs).
Proof. exact (s_trans (rule_ER_g2 3 Ls Rs) (rule_ER_3_to_DL (0 :: Ls) Rs)). Qed.

Definition sExL (q : Qs) : list nat :=
  match q with
  | qs0 => []
  | qs1 | qs2 => [0]
  | qs3 | qs4 | qs7 => [0; 0]
  | qs5 | qs6 => [0; 0; 0]
  end.

Definition sRTop (q : Qs) : nat :=
  match q with
  | qs0 | qs2 | qs3 | qs6 => 3
  | qs1 | qs4 | qs5 | qs7 => 1
  end.

Definition sPend (q : Qs) : list nat :=
  match q with
  | qs0 | qs1 | qs7 => []
  | qs2 | qs4 => [0]
  | qs3 | qs5 => [0; 0]
  | qs6 => [0; 0; 0]
  end.

Lemma sBit_DL_sound (q q' : Qs) (b : bool)
    (h : stepSNext q b = Some q') (t0 : nat) (T Rs : list nat) :
  encodeRawMode rmDL (sExL q ++ bitNat b :: t0 :: T) (sRTop q :: Rs) -[ tm ]->*
  encodeRawMode rmDL (sExL q' ++ t0 :: T)
    (sRTop q' :: (match emitSBit q b with None => [] | Some d => [d] end) ++ Rs).
Proof.
  destruct q, b; cbn [stepSNext] in h; try discriminate;
    injection h as <-; cbn [sExL sRTop bitNat emitSBit app].
  - apply evstep_refl.
  - exact (rule_DL_0s 0 (t0 :: T) (1 :: Rs)).
  - apply evstep_refl.
  - exact (rule_DL_0s 0 (t0 :: T) (3 :: Rs)).
  - apply evstep_refl.
  - exact (s_trans (s_trans (s_trans (rule_DL_00s 0 (t0 :: T) (3 :: Rs))
                                     (rule_ER_3_to_DL (0 :: t0 :: T) (3 :: Rs)))
                            (rule_DL_000 (t0 :: T) (4 :: Rs)))
                   (rule_BL_cons_cons t0 3 T (5 :: Rs))).
  - apply evstep_refl.
  - exact (s_trans (s_trans (s_trans (rule_DL_00s 0 (t0 :: T) (1 :: Rs))
                                     (rule_ER_3_to_DL (0 :: t0 :: T) (1 :: Rs)))
                            (rule_DL_000 (t0 :: T) (2 :: Rs)))
                   (rule_BL_cons_cons t0 3 T (3 :: Rs))).
  - apply evstep_refl.
  - exact (s_trans (s_trans (s_trans (s_trans (rule_DL_000 (1 :: t0 :: T) (1 :: Rs))
                                              (rule_BL_cons_cons 1 3 (t0 :: T) (2 :: Rs)))
                                     (rule_DL_s_g2 0 1 (t0 :: T) (2 :: Rs)))
                            (rule_ER_1_to_DL (1 :: 0 :: t0 :: T) (2 :: Rs)))
                   (rule_DL_0s 0 (0 :: t0 :: T) (3 :: Rs))).
  - exact (s_trans (s_trans (s_trans (s_trans (rule_DL_000 (1 :: t0 :: T) (3 :: Rs))
                                              (rule_BL_cons_cons 1 3 (t0 :: T) (4 :: Rs)))
                                     (rule_DL_s_g2 0 1 (t0 :: T) (4 :: Rs)))
                            (rule_ER_1_to_DL (1 :: 0 :: t0 :: T) (4 :: Rs)))
                   (rule_DL_0s 0 (0 :: t0 :: T) (5 :: Rs))).
  - exact (s_trans (rule_DL_000 (t0 :: T) (1 :: Rs))
                   (rule_BL_cons_cons t0 3 T (2 :: Rs))).
Qed.

Lemma sList_DL_sound (xs : list bool) :
  forall (q qf : Qs) (h : runS q xs = Some qf) (t0 : nat) (T Rs : list nat),
    encodeRawMode rmDL (sExL q ++ List.map bitNat xs ++ t0 :: T) (sRTop q :: Rs) -[ tm ]->*
    encodeRawMode rmDL (sExL qf ++ t0 :: T) (sRTop qf :: emitSList q xs ++ Rs).
Proof.
  induction xs as [| b xs ih]; intros q qf h t0 T Rs; cbn [runS] in h.
  - injection h as <-. cbn [List.map app emitSList]. apply evstep_refl.
  - destruct (stepSNext q b) as [qb |] eqn:hb; [| discriminate].
    pose proof (sBit_DL_sound q qb b hb
      (match xs with [] => t0 | b' :: _ => bitNat b' end)
      (match xs with [] => T | _ :: xs' => List.map bitNat xs' ++ t0 :: T end) Rs) as h1.
    assert (h1' : encodeRawMode rmDL (sExL q ++ List.map bitNat (b :: xs) ++ t0 :: T) (sRTop q :: Rs)
                  -[ tm ]->*
                  encodeRawMode rmDL (sExL qb ++ List.map bitNat xs ++ t0 :: T)
                    (sRTop qb :: (match emitSBit q b with None => [] | Some d => [d] end) ++ Rs)).
    { destruct xs; exact h1. }
    pose proof (ih qb qf h t0 T ((match emitSBit q b with None => [] | Some d => [d] end) ++ Rs)) as h2.
    cbn [emitSList]. rewrite hb, <- app_assoc.
    exact (s_trans h1' h2).
Qed.

Definition SInv (q : Qs) (pre em : list nat) : Prop :=
  match q with
  | qs7 =>
    exists d em' out, em = d :: em' /\ pre = out /\
      forall a Ls Rs,
        encodeRawMode rmBR (a :: Ls) (S (S d) :: em' ++ Rs) -[ tm ]->*
        encodeRawMode rmBR (out ++ a :: Ls) Rs
  | _ =>
    exists out, pre = out ++ sPend q /\
      forall a Ls Rs,
        encodeRawMode rmBR (a :: Ls) (em ++ Rs) -[ tm ]->*
        encodeRawMode rmBR (out ++ a :: Ls) Rs
  end.

Lemma sBit_BR_step (q q' : Qs) (b : bool) (h : stepSNext q b = Some q')
    (pre em : list nat) (hinv : SInv q pre em) :
  SInv q' (pre ++ [bitNat b])
    ((match emitSBit q b with None => [] | Some d => [d] end) ++ em).
Proof.
  destruct q, b; cbn [stepSNext] in h; try discriminate;
    injection h as <-; cbn [SInv sPend emitSBit bitNat app] in hinv |- *.
  - destruct hinv as [out [-> hr]]. exists out. split; [rewrite <- app_assoc; reflexivity | exact hr].
  - destruct hinv as [out [-> hr]]. exists (out ++ [1]).
    split; [rewrite !app_nil_r; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (rule_BR_d1 a Ls (em ++ Rs)) (hr 1 (a :: Ls) Rs)).
  - destruct hinv as [out [-> hr]]. exists out. split; [rewrite <- app_assoc; reflexivity | exact hr].
  - destruct hinv as [out [-> hr]]. exists (out ++ [0; 1]).
    split; [rewrite !app_nil_r, <- !app_assoc; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (rule_BR_d3 a Ls (em ++ Rs)) (hr 0 (1 :: a :: Ls) Rs)).
  - destruct hinv as [out [-> hr]]. exists out. split; [rewrite <- app_assoc; reflexivity | exact hr].
  - destruct hinv as [out [-> hr]]. exists (out ++ [0; 0; 1]).
    split; [rewrite !app_nil_r, <- !app_assoc; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (rule_BR_d5 a Ls (em ++ Rs)) (hr 0 (0 :: 1 :: a :: Ls) Rs)).
  - destruct hinv as [out [-> hr]]. exists out. split; [rewrite <- app_assoc; reflexivity | exact hr].
  - destruct hinv as [out [-> hr]]. exists (out ++ [0; 1]).
    split; [rewrite !app_nil_r, <- !app_assoc; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (rule_BR_d3 a Ls (em ++ Rs)) (hr 0 (1 :: a :: Ls) Rs)).
  - destruct hinv as [out [-> hr]]. exists out. split; [rewrite <- app_assoc; reflexivity | exact hr].
  - destruct hinv as [out [-> hr]]. exists 3, em, (out ++ [0; 0; 1]).
    repeat split; [rewrite <- app_assoc; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (rule_BR_d5 a Ls (em ++ Rs)) (hr 0 (0 :: 1 :: a :: Ls) Rs)).
  - destruct hinv as [out [-> hr]]. exists 5, em, (out ++ [0; 0; 0; 1]).
    repeat split; [rewrite <- app_assoc; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (rule_BR_d7 a Ls (em ++ Rs)) (hr 0 (0 :: 0 :: 1 :: a :: Ls) Rs)).
  - destruct hinv as [d [em' [out [-> [-> hr]]]]].
    exists (out ++ [0]). split; [rewrite !app_nil_r; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (rule_BR_d2 a Ls (d :: em' ++ Rs)) (hr 0 (a :: Ls) Rs)).
Qed.

Lemma sList_BR_inv (xs : list bool) :
  forall (q qf : Qs) (h : runS q xs = Some qf) (pre em : list nat),
    SInv q pre em ->
    SInv qf (pre ++ List.map bitNat xs) (emitSList q xs ++ em).
Proof.
  induction xs as [| b xs ih]; intros q qf h pre em hinv; cbn [runS] in h.
  - injection h as <-. cbn [List.map emitSList app]. rewrite app_nil_r. exact hinv.
  - destruct (stepSNext q b) as [qb |] eqn:hb; [| discriminate].
    pose proof (sBit_BR_step q qb b hb pre em hinv) as h1.
    pose proof (ih qb qf h _ _ h1) as h2.
    cbn [List.map emitSList]. rewrite hb.
    rewrite <- !app_assoc in h2 |- *. exact h2.
Qed.

Lemma sList_BR_sound {q : bool} {xs : list bool} {qf : Qs}
    (h : runS (qsOfBool q) xs = Some qf) (hqf : qf = qs0 \/ qf = qs1)
    (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) (emitSList (qsOfBool q) xs ++ Rs) -[ tm ]->*
  encodeRawMode rmBR (List.map bitNat xs ++ a :: Ls) Rs.
Proof.
  assert (h0 : SInv (qsOfBool q) [] []).
  { destruct q; exists (@nil nat); split; try reflexivity; intros; apply evstep_refl. }
  pose proof (sList_BR_inv xs (qsOfBool q) qf h [] [] h0) as h1.
  cbn [app] in h1. rewrite app_nil_r in h1.
  destruct hqf as [-> | ->]; destruct h1 as [out [hout hr]];
    cbn [sPend] in hout; rewrite app_nil_r in hout; subst out; exact (hr a Ls Rs).
Qed.

Definition aExL (q : Qa) : list nat :=
  match q with
  | qa0 => []
  | qa1 => [0; 0]
  | qa2 | qa3 => [0]
  end.

Definition aRTop (q : Qa) : list nat :=
  match q with
  | qa0 => [3; 2]
  | qa1 | qa3 => [1]
  | qa2 => [3]
  end.

Lemma aBit_DL_sound (q q' : Qa) (b : bool)
    (h : stepANext q b = Some q') (t0 : nat) (T Rs : list nat) :
  encodeRawMode rmDL (aExL q ++ bitNat b :: t0 :: T) (aRTop q ++ Rs) -[ tm ]->*
  encodeRawMode rmDL (aExL q' ++ t0 :: T)
    (aRTop q' ++ (match emitABit q b with None => [] | Some d => [d] end) ++ Rs).
Proof.
  destruct q, b; cbn [stepANext] in h; try discriminate;
    injection h as <-; cbn [aExL aRTop bitNat emitABit app].
  - exact (s_trans (s_trans (rule_DL_s_g2 0 1 (t0 :: T) (2 :: Rs))
                            (rule_ER_1_to_DL (1 :: 0 :: t0 :: T) (2 :: Rs)))
                   (rule_DL_0s 0 (0 :: t0 :: T) (3 :: Rs))).
  - apply evstep_refl.
  - exact (s_trans (rule_DL_000 (t0 :: T) (1 :: Rs))
                   (rule_BL_cons_cons t0 3 T (2 :: Rs))).
  - exact (rule_DL_0s 0 (t0 :: T) (3 :: Rs)).
  - apply evstep_refl.
Qed.

Lemma aList_DL_sound (xs : list bool) :
  forall (q qf : Qa) (h : runA q xs = Some qf) (t0 : nat) (T Rs : list nat),
    encodeRawMode rmDL (aExL q ++ List.map bitNat xs ++ t0 :: T) (aRTop q ++ Rs) -[ tm ]->*
    encodeRawMode rmDL (aExL qf ++ t0 :: T) (aRTop qf ++ emitAList q xs ++ Rs).
Proof.
  induction xs as [| b xs ih]; intros q qf h t0 T Rs; cbn [runA] in h.
  - injection h as <-. cbn [List.map app emitAList]. apply evstep_refl.
  - destruct (stepANext q b) as [qb |] eqn:hb; [| discriminate].
    pose proof (aBit_DL_sound q qb b hb
      (match xs with [] => t0 | b' :: _ => bitNat b' end)
      (match xs with [] => T | _ :: xs' => List.map bitNat xs' ++ t0 :: T end) Rs) as h1.
    assert (h1' : encodeRawMode rmDL (aExL q ++ List.map bitNat (b :: xs) ++ t0 :: T) (aRTop q ++ Rs)
                  -[ tm ]->*
                  encodeRawMode rmDL (aExL qb ++ List.map bitNat xs ++ t0 :: T)
                    (aRTop qb ++ (match emitABit q b with None => [] | Some d => [d] end) ++ Rs)).
    { destruct xs; exact h1. }
    pose proof (ih qb qf h t0 T ((match emitABit q b with None => [] | Some d => [d] end) ++ Rs)) as h2.
    cbn [emitAList]. rewrite hb, <- app_assoc.
    exact (s_trans h1' h2).
Qed.

Definition AInv (q : Qa) (pre em : list nat) : Prop :=
  match q with
  | qa0 =>
    exists em' pre', em = 3 :: em' /\ pre = pre' ++ [0] /\
      forall a Ls Rs,
        encodeRawMode rmBR (a :: Ls) (em' ++ Rs) -[ tm ]->*
        encodeRawMode rmBR (pre' ++ a :: Ls) Rs
  | qa1 =>
    exists em' pre', em = 3 :: em' /\ pre = pre' /\
      forall a Ls Rs,
        encodeRawMode rmBR (a :: Ls) (em' ++ Rs) -[ tm ]->*
        encodeRawMode rmBR (pre' ++ a :: Ls) Rs
  | qa2 =>
    exists em' pre', em = 2 :: 3 :: em' /\ pre = pre' ++ [0; 0] /\
      forall a Ls Rs,
        encodeRawMode rmBR (a :: Ls) (em' ++ Rs) -[ tm ]->*
        encodeRawMode rmBR (pre' ++ a :: Ls) Rs
  | qa3 =>
    exists em' pre', em = 3 :: 2 :: 3 :: em' /\ pre = pre' ++ [0; 0; 1] /\
      forall a Ls Rs,
        encodeRawMode rmBR (a :: Ls) (em' ++ Rs) -[ tm ]->*
        encodeRawMode rmBR (pre' ++ a :: Ls) Rs
  end.

Lemma aBit_BR_step (q q' : Qa) (b : bool) (h : stepANext q b = Some q')
    (pre em : list nat) (hinv : AInv q pre em) :
  AInv q' (pre ++ [bitNat b])
    ((match emitABit q b with None => [] | Some d => [d] end) ++ em).
Proof.
  destruct q, b; cbn [stepANext] in h; try discriminate;
    injection h as <-; cbn [AInv emitABit bitNat app] in hinv |- *.
  - destruct hinv as [em' [pre' [-> [-> hr]]]].
    exists (3 :: em'), (pre' ++ [0; 1]).
    repeat split; [rewrite <- app_assoc; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (rule_BR_d3 a Ls (em' ++ Rs)) (hr 0 (1 :: a :: Ls) Rs)).
  - destruct hinv as [em' [pre' [-> [-> hr]]]].
    exists em', pre'. repeat split; [rewrite <- app_assoc; reflexivity | exact hr].
  - destruct hinv as [em' [pre' [-> [-> hr]]]].
    exists em', pre'. repeat split; exact hr.
  - destruct hinv as [em' [pre' [-> [-> hr]]]].
    exists em', pre'. repeat split; [rewrite <- app_assoc; reflexivity | exact hr].
  - destruct hinv as [em' [pre' [-> [-> hr]]]].
    exists (2 :: 3 :: em'), (pre' ++ [0; 0; 1; 0]).
    repeat split; [rewrite <- app_assoc; reflexivity |].
    intros a Ls Rs. rewrite <- app_assoc.
    exact (s_trans (s_trans (rule_BR_d2 a Ls (3 :: em' ++ Rs))
                            (rule_BR_d5 0 (a :: Ls) (em' ++ Rs)))
                   (hr 0 (0 :: 1 :: 0 :: a :: Ls) Rs)).
Qed.

Lemma aList_BR_inv (xs : list bool) :
  forall (q qf : Qa) (h : runA q xs = Some qf) (pre em : list nat),
    AInv q pre em ->
    AInv qf (pre ++ List.map bitNat xs) (emitAList q xs ++ em).
Proof.
  induction xs as [| b xs ih]; intros q qf h pre em hinv; cbn [runA] in h.
  - injection h as <-. cbn [List.map emitAList app]. rewrite app_nil_r. exact hinv.
  - destruct (stepANext q b) as [qb |] eqn:hb; [| discriminate].
    pose proof (aBit_BR_step q qb b hb pre em hinv) as h1.
    pose proof (ih qb qf h _ _ h1) as h2.
    cbn [List.map emitAList]. rewrite hb.
    rewrite <- !app_assoc in h2 |- *. exact h2.
Qed.

Lemma aList_BR_sound {xs : list bool} (h : runA qa0 xs = Some qa0)
    (a : nat) (Ls Rs : list nat) :
  encodeRawMode rmBR (a :: Ls) ((emitAList qa0 xs ++ [3]) ++ Rs) -[ tm ]->*
  encodeRawMode rmBR ((0 :: List.map bitNat xs ++ [1]) ++ a :: Ls) Rs.
Proof.
  assert (h0 : AInv qa0 [0] [3])
    by (exists (@nil nat), (@nil nat); repeat split; intros; apply evstep_refl).
  pose proof (aList_BR_inv xs qa0 qa0 h [0] [3] h0) as [em' [pre' [hem [hpre hr]]]].
  pose proof (s_trans (rule_BR_d3 a Ls (em' ++ Rs)) (hr 0 (1 :: a :: Ls) Rs)) as hcomb.
  rewrite hem.
  assert (hout : pre' ++ 0 :: 1 :: a :: Ls = (0 :: List.map bitNat xs ++ [1]) ++ a :: Ls).
  { change (0 :: 1 :: a :: Ls) with ([0] ++ 1 :: a :: Ls).
    rewrite app_assoc, <- hpre. cbn [app]. rewrite <- app_assoc. reflexivity. }
  rewrite <- hout. exact hcomb.
Qed.

(* ========================================================================== *)
(* Section 7: Macro-Step Soundness                                            *)
(* ========================================================================== *)

Lemma trimS_cons_spec (q : bool) {t0 : BTree} {s0 : SegL} {Ls0 : LStack}
    (hP0 : WFTree t0) (ht1 : WFL (s0 :: Ls0))
    {P' : BTree} {qo : Qs} {tail : LStack}
    (h : trimS q (Some t0) None (s0 :: Ls0) = Some (P', qo, tail)) :
  WFTree P' /\ WFL tail /\ tail <> [] /\
  runS (qsOfBool q) (BTree_toBools P') = Some qo /\ (qo = qs0 \/ qo = qs1) /\
  BTree_toDigits t0 ++ expandL (s0 :: Ls0) = BTree_toDigits P' ++ expandL tail.
Proof.
  assert (hpop : forall {t : BTree} {tl : LStack}, WFTree t -> WFL tl ->
    let p := BTree_popBack t in
    WFOptTree (fst p) /\ WFL (pushLBit (snd p) tl) /\ pushLBit (snd p) tl <> [] /\
    BTree_toDigits t ++ expandL tl =
      List.map bitNat (optToBools (fst p)) ++ expandL (pushLBit (snd p) tl)).
  { intros t tl ht htl.
    pose proof (popBack_spec ht) as hsp.
    destruct (BTree_popBack t) as [o b]; cbn [fst snd] in hsp |- *.
    refine (conj (proj1 hsp) (conj (wf_pushLBit b htl) (conj (cons_ne_nil _ _) _))).
    unfold BTree_toDigits. rewrite (proj2 hsp), map_app, <- app_assoc. reflexivity. }
  unfold trimS in h. cbn [pushLTreeOpt] in h.
  set (tail1 := s0 :: Ls0) in *.
  assert (hne1 : tail1 <> []) by discriminate.
  destruct (checkSQ01 t0 (qsOfBool q)) as [q0' |] eqn:hc0.
  - injection h as <- <- <-.
    destruct (checkSQ01_some_iff hP0 hc0) as [hr0 h01].
    exact (conj hP0 (conj ht1 (conj hne1 (conj hr0 (conj h01 eq_refl))))).
  - pose proof (hpop t0 tail1 hP0 ht1) as hp1.
    destruct (BTree_popBack t0) as [[t1 |] b1]; cbn [fst snd] in hp1; [| discriminate].
    destruct hp1 as [ho1 [ht2 [hne2 heq1]]].
    change (List.map bitNat (optToBools (Some t1))) with (BTree_toDigits t1) in heq1.
    destruct (checkSQ01 t1 (qsOfBool q)) as [q1' |] eqn:hc1.
    + injection h as <- <- <-.
      destruct (checkSQ01_some_iff ho1 hc1) as [hr1 h11].
      exact (conj ho1 (conj ht2 (conj hne2 (conj hr1 (conj h11 heq1))))).
    + pose proof (hpop t1 (pushLBit b1 tail1) ho1 ht2) as hp2.
      destruct (BTree_popBack t1) as [[t2 |] b2]; cbn [fst snd] in hp2; [| discriminate].
      destruct hp2 as [ho2 [ht3 [hne3 heq2]]].
      change (List.map bitNat (optToBools (Some t2))) with (BTree_toDigits t2) in heq2.
      destruct (checkSQ01 t2 (qsOfBool q)) as [q2' |] eqn:hc2.
      * injection h as <- <- <-.
        destruct (checkSQ01_some_iff ho2 hc2) as [hr2 h21].
        exact (conj ho2 (conj ht3 (conj hne3 (conj hr2 (conj h21 (eq_trans heq1 heq2)))))).
      * pose proof (hpop t2 (pushLBit b2 (pushLBit b1 tail1)) ho2 ht3) as hp3.
        destruct (BTree_popBack t2) as [[t3 |] b3]; cbn [fst snd] in hp3; [| discriminate].
        destruct hp3 as [ho3 [ht4 [hne4 heq3]]].
        change (List.map bitNat (optToBools (Some t3))) with (BTree_toDigits t3) in heq3.
        destruct (checkSQ01 t3 (qsOfBool q)) as [q3' |] eqn:hc3.
        -- injection h as <- <- <-.
           destruct (checkSQ01_some_iff ho3 hc3) as [hr3 h31].
           exact (conj ho3 (conj ht4 (conj hne4 (conj hr3 (conj h31 (eq_trans heq1 (eq_trans heq2 heq3))))))).
        -- pose proof (hpop t3 (pushLBit b3 (pushLBit b2 (pushLBit b1 tail1))) ho3 ht4) as hp4.
           destruct (BTree_popBack t3) as [[t4 |] b4]; cbn [fst snd] in hp4; [| discriminate].
           destruct hp4 as [ho4 [ht5 [hne5 heq4]]].
           change (List.map bitNat (optToBools (Some t4))) with (BTree_toDigits t4) in heq4.
           destruct (checkSQ01 t4 (qsOfBool q)) as [q4' |] eqn:hc4; [| discriminate].
           injection h as <- <- <-.
           destruct (checkSQ01_some_iff ho4 hc4) as [hr4 h41].
           exact (conj ho4 (conj ht5 (conj hne5 (conj hr4 (conj h41
             (eq_trans heq1 (eq_trans heq2 (eq_trans heq3 heq4)))))))).
Qed.

Lemma trimS_spec (q : bool) {P Suf : option BTree} {Lrest : LStack}
    (hP : WFOptTree P) (hS : WFOptTree Suf) (hL : WFL Lrest)
    {P' : BTree} {qo : Qs} {tail : LStack}
    (h : trimS q P Suf Lrest = Some (P', qo, tail)) :
  WFTree P' /\ WFL tail /\ tail <> [] /\
  runS (qsOfBool q) (BTree_toBools P') = Some qo /\ (qo = qs0 \/ qo = qs1) /\
  List.map bitNat (optToBools P ++ optToBools Suf) ++ expandL Lrest =
    BTree_toDigits P' ++ expandL tail.
Proof.
  destruct (pushLTreeOpt_spec hS hL) as [hwf_tail hexp_tail].
  destruct (pushLTreeOpt Suf Lrest) as [| s0 Ls0] eqn:htail0.
  - destruct P as [t |].
    + pose proof (popBack_spec hP) as hsp.
      destruct (BTree_popBack t) as [[t0 |] b0] eqn:hp; cbn [fst snd] in hsp.
      * assert (h' : trimS q (Some t0) None [ld (bitNat b0)] = Some (P', qo, tail)).
        { unfold trimS in h |- *. rewrite htail0 in h. cbn [pushLTreeOpt pushLBit] in h |- *.
          rewrite hp in h. exact h. }
        destruct (trimS_cons_spec q (s0 := ld (bitNat b0)) (Ls0 := []) (proj1 hsp) (conj I I) h')
          as [hP' [htail [hne [hrun [h01 hbits]]]]].
        refine (conj hP' (conj htail (conj hne (conj hrun (conj h01 _))))).
        rewrite map_app, <- app_assoc, <- hexp_tail, app_nil_r.
        cbn [optToBools]. rewrite (proj2 hsp), map_app. exact hbits.
      * unfold trimS in h. rewrite htail0 in h. cbn zeta in h. rewrite hp in h. discriminate.
    + unfold trimS in h. rewrite htail0 in h. discriminate.
  - destruct P as [t0 |].
    + assert (h' : trimS q (Some t0) None (s0 :: Ls0) = Some (P', qo, tail)).
      { unfold trimS in h |- *. rewrite htail0 in h. exact h. }
      destruct (trimS_cons_spec q hP hwf_tail h')
        as [hP' [htail [hne [hrun [h01 hbits]]]]].
      refine (conj hP' (conj htail (conj hne (conj hrun (conj h01 _))))).
      rewrite map_app, <- app_assoc, <- hexp_tail. exact hbits.
    + unfold trimS in h. rewrite htail0 in h. discriminate.
Qed.

Lemma trimA_cons_spec {t0 : BTree} {s0 : SegL} {Ls0 : LStack}
    (hP0 : WFTree t0) (ht1 : WFL (s0 :: Ls0))
    {P' : BTree} {tail : LStack}
    (h : trimA (Some t0) None (s0 :: Ls0) = Some (P', tail)) :
  WFTree P' /\ WFL tail /\ tail <> [] /\
  runA qa0 (BTree_toBools P') = Some qa0 /\
  BTree_toDigits t0 ++ expandL (s0 :: Ls0) = BTree_toDigits P' ++ expandL tail.
Proof.
  assert (hpop : forall {t : BTree} {tl : LStack}, WFTree t -> WFL tl ->
    let p := BTree_popBack t in
    WFOptTree (fst p) /\ WFL (pushLBit (snd p) tl) /\ pushLBit (snd p) tl <> [] /\
    BTree_toDigits t ++ expandL tl =
      List.map bitNat (optToBools (fst p)) ++ expandL (pushLBit (snd p) tl)).
  { intros t tl ht htl.
    pose proof (popBack_spec ht) as hsp.
    destruct (BTree_popBack t) as [o b]; cbn [fst snd] in hsp |- *.
    refine (conj (proj1 hsp) (conj (wf_pushLBit b htl) (conj (cons_ne_nil _ _) _))).
    unfold BTree_toDigits. rewrite (proj2 hsp), map_app, <- app_assoc. reflexivity. }
  unfold trimA in h. cbn [pushLTreeOpt] in h.
  set (tail1 := s0 :: Ls0) in *.
  assert (hne1 : tail1 <> []) by discriminate.
  destruct (isA0At t0) eqn:hc0.
  - injection h as <- <-.
    exact (conj hP0 (conj ht1 (conj hne1 (conj (isA0At_true_iff hP0 hc0) eq_refl)))).
  - pose proof (hpop t0 tail1 hP0 ht1) as hp1.
    destruct (BTree_popBack t0) as [[t1 |] b1]; cbn [fst snd] in hp1; [| discriminate].
    destruct hp1 as [ho1 [ht2 [hne2 heq1]]].
    change (List.map bitNat (optToBools (Some t1))) with (BTree_toDigits t1) in heq1.
    destruct (isA0At t1) eqn:hc1.
    + injection h as <- <-.
      exact (conj ho1 (conj ht2 (conj hne2 (conj (isA0At_true_iff ho1 hc1) heq1)))).
    + pose proof (hpop t1 (pushLBit b1 tail1) ho1 ht2) as hp2.
      destruct (BTree_popBack t1) as [[t2 |] b2]; cbn [fst snd] in hp2; [| discriminate].
      destruct hp2 as [ho2 [ht3 [hne3 heq2]]].
      change (List.map bitNat (optToBools (Some t2))) with (BTree_toDigits t2) in heq2.
      destruct (isA0At t2) eqn:hc2.
      * injection h as <- <-.
        exact (conj ho2 (conj ht3 (conj hne3 (conj (isA0At_true_iff ho2 hc2) (eq_trans heq1 heq2))))).
      * pose proof (hpop t2 (pushLBit b2 (pushLBit b1 tail1)) ho2 ht3) as hp3.
        destruct (BTree_popBack t2) as [[t3 |] b3]; cbn [fst snd] in hp3; [| discriminate].
        destruct hp3 as [ho3 [ht4 [hne4 heq3]]].
        change (List.map bitNat (optToBools (Some t3))) with (BTree_toDigits t3) in heq3.
        destruct (isA0At t3) eqn:hc3; [| discriminate].
        injection h as <- <-.
        exact (conj ho3 (conj ht4 (conj hne4 (conj (isA0At_true_iff ho3 hc3)
          (eq_trans heq1 (eq_trans heq2 heq3)))))).
Qed.

Lemma trimA_spec {P Suf : option BTree} {Lrest : LStack}
    (hP : WFOptTree P) (hS : WFOptTree Suf) (hL : WFL Lrest)
    {P' : BTree} {tail : LStack}
    (h : trimA P Suf Lrest = Some (P', tail)) :
  WFTree P' /\ WFL tail /\ tail <> [] /\
  runA qa0 (BTree_toBools P') = Some qa0 /\
  List.map bitNat (optToBools P ++ optToBools Suf) ++ expandL Lrest =
    BTree_toDigits P' ++ expandL tail.
Proof.
  destruct (pushLTreeOpt_spec hS hL) as [hwf_tail hexp_tail].
  destruct (pushLTreeOpt Suf Lrest) as [| s0 Ls0] eqn:htail0.
  - destruct P as [t |].
    + pose proof (popBack_spec hP) as hsp.
      destruct (BTree_popBack t) as [[t0 |] b0] eqn:hp; cbn [fst snd] in hsp.
      * assert (h' : trimA (Some t0) None [ld (bitNat b0)] = Some (P', tail)).
        { unfold trimA in h |- *. rewrite htail0 in h. cbn [pushLTreeOpt pushLBit] in h |- *.
          rewrite hp in h. exact h. }
        destruct (trimA_cons_spec (s0 := ld (bitNat b0)) (Ls0 := []) (proj1 hsp) (conj I I) h')
          as [hP' [htail [hne [hrun hbits]]]].
        refine (conj hP' (conj htail (conj hne (conj hrun _)))).
        rewrite map_app, <- app_assoc, <- hexp_tail, app_nil_r.
        cbn [optToBools]. rewrite (proj2 hsp), map_app. exact hbits.
      * unfold trimA in h. rewrite htail0 in h. cbn zeta in h. rewrite hp in h. discriminate.
    + unfold trimA in h. rewrite htail0 in h. discriminate.
  - destruct P as [t0 |].
    + assert (h' : trimA (Some t0) None (s0 :: Ls0) = Some (P', tail)).
      { unfold trimA in h |- *. rewrite htail0 in h. exact h. }
      destruct (trimA_cons_spec hP hwf_tail h')
        as [hP' [htail [hne [hrun hbits]]]].
      refine (conj hP' (conj htail (conj hne (conj hrun _)))).
      rewrite map_app, <- app_assoc, <- hexp_tail. exact hbits.
    + unfold trimA in h. rewrite htail0 in h. discriminate.
Qed.

Lemma inlineER_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (inlineER Lstk Rstk) /\
  encodeRawMode rmER (expandL Lstk) (expandR Rstk) -[ tm ]->* encodeRaw (inlineER Lstk Rstk).
Proof.
  unfold inlineER.
  destruct (unconsR Rstk) as [[r0 Rt] |] eqn:hu.
  - destruct (unconsR_some hR hu) as [hRt hReq]. rewrite hReq.
    destruct r0 as [| [| [| [| [| [| r]]]]]].
    + split; [exact (conj (conj I hL) hRt) | exact (rule_ER_0 (expandL Lstk) (expandR Rt))].
    + split; [exact (conj (conj I hL) (wf_bumpR hRt)) |].
      cbn [encodeRaw expandL expandSegL app]. rewrite (expandR_bumpR hRt).
      exact (rule_ER_1_to_DL (expandL Lstk) (expandR Rt)).
    + split; [exact (conj (conj I (conj I hL)) hRt) | exact (rule_ER_2_to_BR (expandL Lstk) (expandR Rt))].
    + split; [exact (conj (conj I (conj I hL)) (wf_bumpR hRt)) |].
      cbn [encodeRaw expandL expandSegL app]. rewrite (expandR_bumpR hRt).
      exact (rule_ER_3_to_DL (expandL Lstk) (expandR Rt)).
    + split; [exact (conj (conj I (conj I (conj I hL))) hRt) | exact (rule_ER_4_to_BR (expandL Lstk) (expandR Rt))].
    + split; [exact (conj (conj I (conj I (conj I hL))) (wf_bumpR hRt)) |].
      cbn [encodeRaw expandL expandSegL app]. rewrite (expandR_bumpR hRt).
      exact (rule_ER_5_to_DL (expandL Lstk) (expandR Rt)).
    + split; [exact (conj (conj I hL) (conj I hRt)) |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app].
      replace (S (S (S (S (S (S r)))))) with (S (S (r + 4))) by lia.
      exact (rule_ER_g2 (r + 4) (expandL Lstk) (expandR Rt)).
  - rewrite (unconsR_none hR hu).
    destruct Lstk as [| s Ls].
    + split; [repeat split | exact (s_trans (rule_ER_nil []) (rule_BL_nil_0 []))].
    + destruct (expandL_cons_nonempty s Ls) as [a [Ltl hLeq]].
      split; [exact (conj hL (conj I I)) |].
      cbn [encodeRaw expandR expandSegR app]. rewrite hLeq.
      exact (s_trans (rule_ER_nil (a :: Ltl)) (rule_BL_cons_cons a 0 Ltl [])).
Qed.

Lemma inlineBL_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (inlineBL Lstk Rstk) /\
  encodeRawMode rmBL (expandL Lstk) (expandR Rstk) -[ tm ]->* encodeRaw (inlineBL Lstk Rstk).
Proof.
  unfold inlineBL.
  destruct Lstk as [| s Ls].
  - destruct (unconsR Rstk) as [[r0 Rt] |] eqn:hu.
    + destruct (unconsR_some hR hu) as [hRt hReq]. rewrite hReq.
      destruct r0 as [| r].
      * split; [exact (conj (conj I I) (wf_bumpR (wf_bumpR hRt))) |].
        cbn [encodeRaw expandL expandSegL app].
        rewrite (expandR_bumpR (wf_bumpR hRt)), (expandR_bumpR hRt).
        exact (rule_BL_nil_0 (expandR Rt)).
      * destruct (inlineER_sound (Lstk := [ld 1]) (Rstk := rd r :: Rt) (conj I I) (conj I hRt))
          as [hwf hreach].
        split; [exact hwf | exact (s_trans (rule_BL_nil_s r (expandR Rt)) hreach)].
    + rewrite (unconsR_none hR hu).
      split; [repeat split | exact rule_BL_nil_nil].
  - destruct (expandL_cons_nonempty s Ls) as [a [Ltl hLeq]].
    destruct Rstk as [| sr Rs].
    + split; [exact hL |]. cbn [encodeRaw expandR]. rewrite hLeq.
      exact (rule_BL_cons_nil_halt a Ltl).
    + destruct (expandR_cons_nonempty hR) as [d [R' hReq]].
      split; [exact (conj hL hR) |]. cbn [encodeRaw]. rewrite hLeq, hReq.
      exact (rule_BL_cons_cons a d Ltl R').
Qed.

Lemma tryDLA0_sound {M : BTree} {Lrest : LStack} {Rt : RStack}
    (hM : WFTree M) (hL : WFL Lrest) (hRt : WFR Rt) {s' : RawState}
    (h : tryDLA0 M Lrest Rt = Some s') :
  WFRaw s' /\
  encodeRaw (DL (midL M :: Lrest) (rd 3 :: Rt)) -[ tm ]->* encodeRaw s'.
Proof.
  unfold tryDLA0 in h.
  assert (hfallback : forall R3,
    (if BTree_firstBit M && mayStartWith2R Rt then
       match unconsR Rt with
       | Some (2, R1) => match unconsR R1 with Some (3, R2) => Some R2 | _ => None end
       | _ => None
       end
     else None) = Some R3 ->
    WFR R3 /\ expandR Rt = 2 :: 3 :: expandR R3).
  { intros R3 hf.
    destruct (BTree_firstBit M && mayStartWith2R Rt); [| discriminate].
    destruct (unconsR Rt) as [[[| [| [| d1]]] R1] |] eqn:hu1; try discriminate.
    destruct (unconsR_some hRt hu1) as [hR1 hR1eq].
    destruct (unconsR R1) as [[[| [| [| [| d2]]]] R2] |] eqn:hu2; try discriminate.
    injection hf as <-.
    destruct (unconsR_some hR1 hu2) as [hR2 hR2eq].
    split; [exact hR2 | rewrite hR1eq, hR2eq; reflexivity]. }
  assert (hcore : forall R3, WFR R3 -> expandR Rt = 2 :: 3 :: expandR R3 ->
    (let '(P, Suf) := BTree_splitValidA qa0 M in
     match trimA P Suf Lrest with
     | None => None
     | Some (P', tail) => Some (DL tail (rd 3 :: rd 2 :: midRA0 P' :: R3))
     end) = Some s' ->
    WFRaw s' /\
    encodeRaw (DL (midL M :: Lrest) (rd 3 :: Rt)) -[ tm ]->* encodeRaw s').
  { intros R3 hR3 hRt_eq hc.
    pose proof (splitValidA_spec qa0 hM) as hsp.
    destruct (BTree_splitValidA qa0 M) as [P Suf]. cbn [fst snd] in hsp.
    destruct (trimA P Suf Lrest) as [[P' tail] |] eqn:htr; [| discriminate].
    injection hc as <-.
    destruct (trimA_spec (proj1 hsp) (proj1 (proj2 hsp)) hL htr)
      as [hP' [htail [htail_ne [hrun hbits]]]].
    destruct tail as [| st Lst]; [contradiction |].
    destruct (expandL_cons_nonempty st Lst) as [t0 [T' htail_eq]].
    assert (hM_eq : BTree_toDigits M ++ expandL Lrest = BTree_toDigits P' ++ t0 :: T').
    { rewrite <- htail_eq, <- hbits. unfold BTree_toDigits. rewrite (proj2 (proj2 hsp)). reflexivity. }
    refine (conj (conj htail (conj I (conj I (conj (conj hP' hrun) hR3)))) _).
    pose proof (aList_DL_sound (BTree_toBools P') qa0 qa0 hrun t0 T' (3 :: expandR R3)) as hDL.
    cbn [encodeRaw]. rewrite htail_eq.
    cbn [expandL expandSegL expandR expandSegR aExL aRTop app] in hDL |- *.
    rewrite hRt_eq, hM_eq, <- app_assoc. exact hDL. }
  destruct (match Rt with
            | rd 2 :: rd 3 :: R3 => Some R3
            | _ =>
              if BTree_firstBit M && mayStartWith2R Rt then
                match unconsR Rt with
                | Some (2, R1) => match unconsR R1 with Some (3, R2) => Some R2 | _ => None end
                | _ => None
                end
              else None
            end) as [R3 |] eqn:ho; [| discriminate].
  assert (hR3_spec : WFR R3 /\ expandR Rt = 2 :: 3 :: expandR R3).
  { destruct Rt as [| [[| [| [| v1]]] | | |] Rt1]; try exact (hfallback R3 ho).
    destruct Rt1 as [| [[| [| [| [| v2]]]] | | |] R3']; try exact (hfallback R3 ho).
    injection ho as <-. exact (conj (proj2 (proj2 hRt)) eq_refl). }
  destruct hR3_spec as [hR3 hEq]. exact (hcore R3 hR3 hEq h).
Qed.

Lemma maybePackL_spec {Lstk : LStack} (hL : WFL Lstk) :
  WFL (maybePackL Lstk) /\ expandL (maybePackL Lstk) = expandL Lstk.
Proof.
  unfold maybePackL. destruct (has16RawBits Lstk); [exact (packFrontL_spec hL) | exact (conj hL eq_refl)].
Qed.

Lemma stepDLBig_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk)
    {s' : RawState} (hres : stepDLBig Lstk Rstk = Some s') :
  WFRaw s' /\ encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw s'.
Proof.
  assert (hS1_core : forall {Mt : BTree} {Lrest : LStack} {Rt : RStack},
    WFTree Mt -> WFL Lrest -> WFR Rt ->
    expandL Lstk = 0 :: BTree_toDigits Mt ++ expandL Lrest ->
    (let '(P, Suf) := BTree_splitValidS qs1 Mt in
     match trimS true P Suf Lrest with
     | None => None
     | Some (P', qo, tail) =>
       match qo with
       | qs0 => Some (DL tail (rd 3 :: midR true P' :: Rt))
       | _ => Some (DL (ld 0 :: tail) (rd 1 :: midR true P' :: Rt))
       end
     end) = Some s' ->
    WFRaw s' /\ encodeRaw (DL Lstk (rd 1 :: Rt)) -[ tm ]->* encodeRaw s').
  { intros Mt Lrest Rt hMt hLrest hRt hL_eq htry.
    pose proof (splitValidS_spec qs1 hMt) as hsp.
    destruct (BTree_splitValidS qs1 Mt) as [P Suf]. cbn [fst snd] in hsp.
    destruct (trimS true P Suf Lrest) as [[[P' qo] tail] |] eqn:htr; [| discriminate].
    destruct (trimS_spec true (proj1 hsp) (proj1 (proj2 hsp)) hLrest htr)
      as [hP' [htail [htail_ne [hrun [h01 hbits]]]]].
    destruct tail as [| st Lst]; [contradiction |].
    destruct (expandL_cons_nonempty st Lst) as [t0 [T' htail_eq]].
    assert (hM_eq : expandL Lstk = 0 :: BTree_toDigits P' ++ t0 :: T').
    { rewrite hL_eq, <- htail_eq, <- hbits. unfold BTree_toDigits. rewrite (proj2 (proj2 hsp)). reflexivity. }
    pose proof (sList_DL_sound (BTree_toBools P') qs1 qo hrun t0 T' (expandR Rt)) as hDL.
    destruct h01 as [-> | ->]; injection htry as <-.
    - refine (conj (conj htail (conj I (conj (conj hP' (ex_intro _ qs0 (conj hrun (or_introl eq_refl)))) hRt))) _).
      cbn [encodeRaw expandR expandSegR sExL sRTop qsOfBool app] in hDL |- *.
      rewrite htail_eq, hM_eq. exact hDL.
    - refine (conj (conj (conj I htail) (conj I (conj (conj hP' (ex_intro _ qs1 (conj hrun (or_intror eq_refl)))) hRt))) _).
      cbn [encodeRaw]. change (expandL (ld 0 :: st :: Lst)) with (0 :: expandL (st :: Lst)).
      cbn [expandR expandSegR sExL sRTop qsOfBool app] in hDL |- *.
      rewrite htail_eq, hM_eq. exact hDL. }
  destruct Rstk as [| [[| [| [| [| vR]]]] | | |] Rt]; cbn [stepDLBig] in hres; try discriminate.
  - set (Lp := match Lstk with midL _ :: _ => Lstk | ld 0 :: midL _ :: _ => Lstk | _ => maybePackL Lstk end) in *.
    assert (hLp : WFL Lp /\ expandL Lp = expandL Lstk).
    { subst Lp. destruct Lstk as [| [[| v] | t] [| [v2 | t2] Ls2]];
        first [exact (conj hL eq_refl) | exact (maybePackL_spec hL)]. }
    destruct Lp as [| [[| v] | M] Lrest]; try discriminate.
    + destruct Lrest as [| [v2 | M] Lrest2]; try discriminate.
      destruct hLp as [[_ [hM hLr2]] hexp].
      exact (hS1_core M Lrest2 Rt hM hLr2 (proj2 hR) (eq_sym hexp) hres).
    + destruct hLp as [[hM hLr] hexp].
      destruct (BTree_firstBit M); [discriminate |].
      pose proof (popFront_spec hM) as hpf.
      destruct (BTree_popFront M) as [[|] [Mt |]]; cbn [fst snd optToBools] in hpf; try discriminate.
      assert (hLeq : expandL Lstk = 0 :: BTree_toDigits Mt ++ expandL Lrest).
      { rewrite <- hexp. cbn [expandL expandSegL]. unfold BTree_toDigits. rewrite (proj2 hpf). reflexivity. }
      exact (hS1_core Mt Lrest Rt (proj1 hpf) hLr (proj2 hR) hLeq hres).
  - set (Lp := match Lstk with midL _ :: _ => Lstk | _ => maybePackL Lstk end) in *.
    assert (hLp : WFL Lp /\ expandL Lp = expandL Lstk).
    { subst Lp. destruct Lstk as [| [v | t] Ls]; [exact (maybePackL_spec hL) | exact (maybePackL_spec hL) | exact (conj hL eq_refl)]. }
    destruct Lp as [| [v | M] Lrest]; try discriminate.
    destruct hLp as [[hM hLr] hexp].
    destruct (BTree_firstBit M).
    + destruct Rt as [| [v2 | q2 t2 | t2 | k2] Rt2]; [discriminate | | | |].
      * destruct (negb (v2 =? 2)); [discriminate |].
        destruct (tryDLA0_sound (Rt := rd v2 :: Rt2) hM hLr (proj2 hR) hres) as [hwf hr].
        split; [exact hwf | cbn [encodeRaw] in hr |- *; rewrite <- hexp; exact hr].
      * destruct (tryDLA0_sound (Rt := midR q2 t2 :: Rt2) hM hLr (proj2 hR) hres) as [hwf hr].
        split; [exact hwf | cbn [encodeRaw] in hr |- *; rewrite <- hexp; exact hr].
      * destruct (tryDLA0_sound (Rt := midRA0 t2 :: Rt2) hM hLr (proj2 hR) hres) as [hwf hr].
        split; [exact hwf | cbn [encodeRaw] in hr |- *; rewrite <- hexp; exact hr].
      * destruct (tryDLA0_sound (Rt := rep4 k2 :: Rt2) hM hLr (proj2 hR) hres) as [hwf hr].
        split; [exact hwf | cbn [encodeRaw] in hr |- *; rewrite <- hexp; exact hr].
    + destruct (tryDLA0 M Lrest Rt) as [pA |] eqn:hA0.
      * injection hres as <-.
        destruct (tryDLA0_sound hM hLr (proj2 hR) hA0) as [hwf hr].
        split; [exact hwf | cbn [encodeRaw] in hr |- *; rewrite <- hexp; exact hr].
      * pose proof (splitValidS_spec qs0 hM) as hsp.
        destruct (BTree_splitValidS qs0 M) as [P Suf]. cbn [fst snd] in hsp.
        destruct (trimS false P Suf Lrest) as [[[P' qo] tail] |] eqn:htr; [| discriminate].
        destruct (trimS_spec false (proj1 hsp) (proj1 (proj2 hsp)) hLr htr)
          as [hP' [htail [htail_ne [hrun [h01 hbits]]]]].
        destruct tail as [| st Lst]; [contradiction |].
        destruct (expandL_cons_nonempty st Lst) as [t0 [T' htail_eq]].
        assert (hM_eq : expandL Lstk = BTree_toDigits P' ++ t0 :: T').
        { rewrite <- hexp. cbn [expandL expandSegL]. rewrite <- htail_eq, <- hbits.
          unfold BTree_toDigits. rewrite (proj2 (proj2 hsp)). reflexivity. }
        pose proof (sList_DL_sound (BTree_toBools P') qs0 qo hrun t0 T' (expandR Rt)) as hDL.
        destruct h01 as [-> | ->]; injection hres as <-.
        -- refine (conj (conj htail (conj I (conj (conj hP' (ex_intro _ qs0 (conj hrun (or_introl eq_refl)))) (proj2 hR)))) _).
           cbn [encodeRaw expandR expandSegR sExL sRTop qsOfBool app] in hDL |- *.
           rewrite htail_eq, hM_eq. exact hDL.
        -- refine (conj (conj (conj I htail) (conj I (conj (conj hP' (ex_intro _ qs1 (conj hrun (or_intror eq_refl)))) (proj2 hR)))) _).
           cbn [encodeRaw]. change (expandL (ld 0 :: st :: Lst)) with (0 :: expandL (st :: Lst)).
           cbn [expandR expandSegR sExL sRTop qsOfBool app] in hDL |- *.
           rewrite htail_eq, hM_eq. exact hDL.
Qed.

Definition applyCarry2 (carry2 : bool) (xs : list nat) : list nat :=
  if carry2 then rawBump (rawBump xs) else xs.

Lemma sweepBREmpty_sound {Lstk : LStack} (hL : WFL Lstk) :
  WFRaw (sweepBREmpty Lstk) /\
  encodeRawMode rmBR (expandL Lstk) [] -[ tm ]->* encodeRaw (sweepBREmpty Lstk).
Proof.
  unfold sweepBREmpty.
  destruct (unconsL Lstk) as [[a Ltl] |] eqn:huL.
  - destruct (unconsL_some hL huL) as [hLt hLeq]. rewrite hLeq.
    destruct a as [| a'].
    + destruct (unconsL Ltl) as [[b Ltt] |] eqn:huL2.
      * destruct (unconsL_some hLt huL2) as [hLtt hLteq]. rewrite hLteq.
        destruct b as [| b'].
        -- destruct (inlineBL_sound hLtt (Rstk := [rd 3; rd 0]) (conj I (conj I I))) as [hwf hr].
           split; [exact hwf | exact (s_trans (rule_BR_00_nil (expandL Ltt)) hr)].
        -- destruct (inlineER_sound (Lstk := ld b' :: Ltt) (Rstk := [rd 3]) (conj I hLtt) (conj I I))
             as [hwf hr].
           split; [exact hwf | exact (s_trans (rule_BR_0s_nil b' (expandL Ltt)) hr)].
      * rewrite (unconsL_none huL2).
        split; [repeat split | exact rule_BR_0_nil].
    + split; [exact (conj (conj I hLt) (conj I I)) | exact (rule_BR_s_nil a' (expandL Ltl))].
  - rewrite (unconsL_none huL).
    split; [repeat split | exact rule_BR_nil_nil].
Qed.

Lemma sweepBR_sound (Rstk : RStack) :
  forall (carry2 : bool) (Lstk : LStack) (moved : bool),
    WFL Lstk -> WFR Rstk -> (carry2 = true -> moved = true) ->
    WFRaw (sweepBR Rstk carry2 Lstk moved) /\
    encodeRawMode rmBR (expandL Lstk) (applyCarry2 carry2 (expandR Rstk)) -[ tm ]->*
    encodeRaw (sweepBR Rstk carry2 Lstk moved).
Proof.
  induction Rstk as [| s Rt ih]; intros carry2 Lstk moved hL hR hcarry; cbn [sweepBR].
  - destruct carry2; [| exact (sweepBREmpty_sound hL)].
    destruct Lstk as [| sL Ls].
    + split; [repeat split | exact (rule_BR_sR [] [] 0)].
    + destruct (expandL_cons_nonempty sL Ls) as [a [Ltl hLeq]]. cbn [expandL] in hLeq.
      destruct (sweepBREmpty_sound (Lstk := ld 1 :: sL :: Ls) (conj I hL)) as [hwf hr].
      split; [exact hwf |].
      cbn [applyCarry2 expandR rawBump].
      assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) [1] -[ tm ]->*
                   encodeRawMode rmBR (expandL (ld 1 :: sL :: Ls)) []).
      { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d1 a Ltl []). }
      exact (s_trans h1 hr).
  - destruct Lstk as [| sL Ls].
    + destruct moved.
      * destruct carry2; cbn [applyCarry2 encodeRaw].
        -- split; [exact (conj I (wf_bumpR (wf_bumpR hR))) |].
           rewrite (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). apply evstep_refl.
        -- split; [exact (conj I hR) | apply evstep_refl].
      * destruct carry2; [discriminate (hcarry eq_refl) |].
        cbn [applyCarry2].
        destruct (unconsR (s :: Rt)) as [[r0 Rt'] |] eqn:huR.
        -- destruct (unconsR_some hR huR) as [hRt' hReq]. rewrite hReq.
           destruct r0 as [| r].
           ++ destruct (unconsR Rt') as [[r1 Rtt] |] eqn:huR2.
              ** destruct (unconsR_some hRt' huR2) as [hRtt hRt'eq]. rewrite hRt'eq.
                 destruct r1 as [| [| r']].
                 --- split; [repeat split; exact hRtt | exact (rule_BR_00_R [] (expandR Rtt))].
                 --- split; [repeat split; exact (wf_bumpR (wf_bumpR hRtt)) |].
                     cbn [encodeRaw expandL expandSegL app].
                     rewrite (expandR_bumpR (wf_bumpR hRtt)), (expandR_bumpR hRtt).
                     exact (rule_BR_01_R [] (expandR Rtt)).
                 --- destruct (inlineER_sound (Lstk := [ld 1; ld 0]) (Rstk := rd r' :: Rtt)
                                              (conj I (conj I I)) (conj I hRtt)) as [hwf hr].
                     split; [exact hwf | exact (s_trans (rule_BR_0g2_R [] (expandR Rtt) r') hr)].
              ** rewrite (unconsR_none hRt' huR2).
                 split; [repeat split | exact (rule_BR_0_halt [])].
           ++ split; [exact (conj (conj I I) (conj I hRt')) | exact (rule_BR_sR [] (expandR Rt') r)].
        -- exfalso. destruct (expandR_cons_nonempty hR) as [d [Rd hd]].
           rewrite (unconsR_none hR huR) in hd. discriminate.
    + destruct (expandL_cons_nonempty sL Ls) as [a [Ltl hLeq]]. cbn [expandL] in hLeq.
      destruct s as [v | q M | M | k], carry2; cbn [applyCarry2].
      * destruct v as [| [| [| [| [| [| v']]]]]]; cbn [expandR expandSegR rawBump app].
        -- destruct (ih true (ld 0 :: sL :: Ls) true (conj I hL) (proj2 hR) (fun _ => eq_refl)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (2 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: sL :: Ls)) (rawBump (rawBump (expandR Rt)))).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d2 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- destruct (ih false (ld 0 :: ld 1 :: sL :: Ls) true (conj I (conj I hL)) (proj2 hR) ltac:(discriminate)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (3 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: ld 1 :: sL :: Ls)) (expandR Rt)).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d3 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- split; [exact (conj (conj I (conj I hL)) (wf_bumpR (proj2 hR))) |].
           cbn [encodeRaw expandL expandSegL app]. rewrite (expandR_bumpR (proj2 hR)), hLeq.
           exact (rule_BR_d4 a Ltl (expandR Rt)).
        -- destruct (ih false (ld 0 :: ld 0 :: ld 1 :: sL :: Ls) true (conj I (conj I (conj I hL))) (proj2 hR) ltac:(discriminate)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (5 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: ld 0 :: ld 1 :: sL :: Ls)) (expandR Rt)).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d5 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- split; [exact (conj (conj I (conj I (conj I hL))) (wf_bumpR (proj2 hR))) |].
           cbn [encodeRaw expandL expandSegL app]. rewrite (expandR_bumpR (proj2 hR)), hLeq.
           exact (rule_BR_d6 a Ltl (expandR Rt)).
        -- destruct (ih false (ld 0 :: ld 0 :: ld 0 :: ld 1 :: sL :: Ls) true (conj I (conj I (conj I (conj I hL)))) (proj2 hR) ltac:(discriminate)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (7 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: ld 0 :: ld 0 :: ld 1 :: sL :: Ls)) (expandR Rt)).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d7 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- split; [exact (conj (wf_bumpL hL) (conj I (proj2 hR))) |].
           cbn [encodeRaw expandR expandSegR app]. rewrite (expandL_bumpL hL).
           exact (rule_BR_sR (expandL (sL :: Ls)) (expandR Rt) (S (S (S (S (S (S (S v')))))))).
      * destruct v as [| [| [| [| [| [| [| [| v']]]]]]]]; cbn [expandR expandSegR app].
        -- destruct moved.
           ++ split; [exact (conj hL hR) | apply evstep_refl].
           ++ destruct (unconsR Rt) as [[r1 Rtt] |] eqn:huR2.
              ** destruct (unconsR_some (proj2 hR) huR2) as [hRtt hRt'eq]. rewrite hRt'eq.
                 destruct r1 as [| [| r']].
                 --- split; [exact (conj (conj I (wf_bumpL hL)) hRtt) |].
                     cbn [encodeRaw expandL expandSegL app]. rewrite (expandL_bumpL hL).
                     exact (rule_BR_00_R (expandL (sL :: Ls)) (expandR Rtt)).
                 --- split; [exact (conj (conj I (wf_bumpL hL)) (wf_bumpR (wf_bumpR hRtt))) |].
                     cbn [encodeRaw expandL expandSegL app].
                     rewrite (expandL_bumpL hL), (expandR_bumpR (wf_bumpR hRtt)), (expandR_bumpR hRtt).
                     exact (rule_BR_01_R (expandL (sL :: Ls)) (expandR Rtt)).
                 --- destruct (inlineER_sound (Lstk := ld 1 :: bumpL (sL :: Ls)) (Rstk := rd r' :: Rtt)
                                              (conj I (wf_bumpL hL)) (conj I hRtt)) as [hwf hr].
                     split; [exact hwf |].
                     cbn [expandL expandSegL expandR expandSegR app] in hr.
                     rewrite (expandL_bumpL hL) in hr.
                     exact (s_trans (rule_BR_0g2_R (expandL (sL :: Ls)) (expandR Rtt) r') hr).
              ** rewrite (unconsR_none (proj2 hR) huR2).
                 split; [exact (wf_bumpL hL) |].
                 cbn [encodeRaw]. rewrite (expandL_bumpL hL).
                 exact (rule_BR_0_halt (expandL (sL :: Ls))).
        -- destruct (ih false (ld 1 :: sL :: Ls) true (conj I hL) (proj2 hR) ltac:(discriminate)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (1 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 1 :: sL :: Ls)) (expandR Rt)).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d1 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- destruct (ih true (ld 0 :: sL :: Ls) true (conj I hL) (proj2 hR) (fun _ => eq_refl)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (2 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: sL :: Ls)) (rawBump (rawBump (expandR Rt)))).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d2 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- destruct (ih false (ld 0 :: ld 1 :: sL :: Ls) true (conj I (conj I hL)) (proj2 hR) ltac:(discriminate)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (3 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: ld 1 :: sL :: Ls)) (expandR Rt)).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d3 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- split; [exact (conj (conj I (conj I hL)) (wf_bumpR (proj2 hR))) |].
           cbn [encodeRaw expandL expandSegL app]. rewrite (expandR_bumpR (proj2 hR)), hLeq.
           exact (rule_BR_d4 a Ltl (expandR Rt)).
        -- destruct (ih false (ld 0 :: ld 0 :: ld 1 :: sL :: Ls) true (conj I (conj I (conj I hL))) (proj2 hR) ltac:(discriminate)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (5 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: ld 0 :: ld 1 :: sL :: Ls)) (expandR Rt)).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d5 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- split; [exact (conj (conj I (conj I (conj I hL))) (wf_bumpR (proj2 hR))) |].
           cbn [encodeRaw expandL expandSegL app]. rewrite (expandR_bumpR (proj2 hR)), hLeq.
           exact (rule_BR_d6 a Ltl (expandR Rt)).
        -- destruct (ih false (ld 0 :: ld 0 :: ld 0 :: ld 1 :: sL :: Ls) true (conj I (conj I (conj I (conj I hL)))) (proj2 hR) ltac:(discriminate)) as [hwf hr].
           split; [exact hwf |].
           assert (h1 : encodeRawMode rmBR (expandL (sL :: Ls)) (7 :: expandR Rt) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: ld 0 :: ld 0 :: ld 1 :: sL :: Ls)) (expandR Rt)).
           { cbn [expandL expandSegL app]. rewrite hLeq. exact (rule_BR_d7 a Ltl (expandR Rt)). }
           exact (s_trans h1 hr).
        -- split; [exact (conj (wf_bumpL hL) (conj I (proj2 hR))) |].
           cbn [encodeRaw expandR expandSegR app]. rewrite (expandL_bumpL hL).
           exact (rule_BR_sR (expandL (sL :: Ls)) (expandR Rt) (S (S (S (S (S (S (S v')))))))).
      * split; [exact (conj hL (wf_bumpR (wf_bumpR hR))) |].
        cbn [encodeRaw]. rewrite (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). apply evstep_refl.
      * destruct (proj1 hR) as [hM [qf [hrun hqf]]].
        destruct (pushLTree_spec hM hL) as [hwf_p hexp_p].
        destruct (ih false (pushLTree M (sL :: Ls)) true hwf_p (proj2 hR) ltac:(discriminate)) as [hwf hr].
        split; [exact hwf |].
        assert (hstep : encodeRawMode rmBR (expandL (sL :: Ls)) (expandR (midR q M :: Rt)) -[ tm ]->*
                        encodeRawMode rmBR (expandL (pushLTree M (sL :: Ls))) (expandR Rt)).
        { rewrite hexp_p. cbn [expandL expandR expandSegR]. rewrite hLeq.
          exact (sList_BR_sound hrun hqf a Ltl (expandR Rt)). }
        exact (s_trans hstep hr).
      * split; [exact (conj hL (wf_bumpR (wf_bumpR hR))) |].
        cbn [encodeRaw]. rewrite (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR). apply evstep_refl.
      * destruct (proj1 hR) as [hM hrun].
        destruct (pushLTree_spec hM (Lstk := ld 1 :: sL :: Ls) (conj I hL)) as [hwf_p hexp_p].
        destruct (ih false (ld 0 :: pushLTree M (ld 1 :: sL :: Ls)) true (conj I hwf_p) (proj2 hR) ltac:(discriminate)) as [hwf hr].
        split; [exact hwf |].
        assert (hstep : encodeRawMode rmBR (expandL (sL :: Ls)) (expandR (midRA0 M :: Rt)) -[ tm ]->*
                        encodeRawMode rmBR (expandL (ld 0 :: pushLTree M (ld 1 :: sL :: Ls))) (expandR Rt)).
        { cbn [expandL expandSegL expandR expandSegR app].
          rewrite hexp_p. cbn [expandL expandSegL app]. rewrite hLeq.
          pose proof (aList_BR_sound hrun a Ltl (expandR Rt)) as hBR.
          unfold BTree_toDigits. cbn [app] in hBR |- *.
          repeat rewrite <- app_assoc in hBR.
          repeat rewrite <- app_assoc.
          cbn [app] in hBR |- *. exact hBR. }
        exact (s_trans hstep hr).
      * destruct k as [| k'].
        -- split; [exact (conj (conj I (conj I (conj I hL))) (wf_bumpR (proj2 hR))) |].
           cbn [encodeRaw expandL expandSegL expandR expandSegR repeat rawBump app].
           rewrite (expandR_bumpR (proj2 hR)), hLeq.
           exact (rule_BR_d6 a Ltl (expandR Rt)).
        -- split; [exact (conj (conj I (conj I (conj I hL))) (wf_bumpR (Rstk := rep4 k' :: Rt) (conj I (proj2 hR)))) |].
           cbn [encodeRaw expandL expandSegL app].
           rewrite (expandR_bumpR (Rstk := rep4 k' :: Rt) (conj I (proj2 hR))), hLeq.
           cbn [expandR expandSegR repeat rawBump app].
           exact (rule_BR_d6 a Ltl (4 :: repeat 4 k' ++ expandR Rt)).
      * destruct k as [| k'].
        -- split; [exact (conj (conj I (conj I hL)) (wf_bumpR (proj2 hR))) |].
           cbn [encodeRaw expandL expandSegL expandR expandSegR repeat app].
           rewrite (expandR_bumpR (proj2 hR)), hLeq.
           exact (rule_BR_d4 a Ltl (expandR Rt)).
        -- split; [exact (conj (conj I (conj I hL)) (wf_bumpR (Rstk := rep4 k' :: Rt) (conj I (proj2 hR)))) |].
           cbn [encodeRaw expandL expandSegL app].
           rewrite (expandR_bumpR (Rstk := rep4 k' :: Rt) (conj I (proj2 hR))), hLeq.
           cbn [expandR expandSegR repeat app].
           exact (rule_BR_d4 a Ltl (4 :: repeat 4 k' ++ expandR Rt)).
Qed.

Lemma stepDLElem_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (stepDLElem Lstk Rstk) /\
  encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw (stepDLElem Lstk Rstk).
Proof.
  unfold stepDLElem. cbn [encodeRaw].
  destruct (unconsL Lstk) as [[a Ltl] |] eqn:huL.
  - destruct (unconsL_some hL huL) as [hLt hLeq]. rewrite hLeq.
    destruct a as [| a'].
    + destruct (unconsL Ltl) as [[b Ltt] |] eqn:huL2.
      * destruct (unconsL_some hLt huL2) as [hLtt hLteq]. rewrite hLteq.
        destruct b as [| b'].
        -- destruct (unconsL Ltt) as [[c Lttt] |] eqn:huL3.
           ++ destruct (unconsL_some hLtt huL3) as [hLttt hLtteq]. rewrite hLtteq.
              destruct c as [| c'].
              ** destruct (inlineBL_sound hLttt (Rstk := rd 3 :: bumpR Rstk) (conj I (wf_bumpR hR))) as [hwf hr].
                 split; [exact hwf |].
                 cbn [expandR expandSegR app] in hr. rewrite (expandR_bumpR hR) in hr.
                 exact (s_trans (rule_DL_000 (expandL Lttt) (expandR Rstk)) hr).
              ** destruct (inlineER_sound (Lstk := ld c' :: Lttt) (Rstk := rd 3 :: Rstk) (conj I hLttt) (conj I hR)) as [hwf hr].
                 split; [exact hwf | exact (s_trans (rule_DL_00s c' (expandL Lttt) (expandR Rstk)) hr)].
           ++ rewrite (unconsL_none huL3).
              split; [exact (conj I (conj I hR)) | exact (rule_DL_00_nil (expandR Rstk))].
        -- split; [exact (conj (conj I hLtt) (conj I hR)) | exact (rule_DL_0s b' (expandL Ltt) (expandR Rstk))].
      * rewrite (unconsL_none huL2).
        split; [exact (conj (conj I I) hR) | exact (rule_DL_0_nil (expandR Rstk))].
    + destruct (unconsR Rstk) as [[r0 Rt] |] eqn:huR.
      * destruct (unconsR_some hR huR) as [hRt hReq]. rewrite hReq.
        destruct r0 as [| [| r']].
        -- split; [exact (conj (conj I (conj I hLt)) hRt) | exact (rule_DL_s_0 a' (expandL Ltl) (expandR Rt))].
        -- split; [exact (conj (conj I (conj I hLt)) (wf_bumpR (wf_bumpR hRt))) |].
           cbn [encodeRaw expandL expandSegL app].
           rewrite (expandR_bumpR (wf_bumpR hRt)), (expandR_bumpR hRt).
           exact (rule_DL_s_1 a' (expandL Ltl) (expandR Rt)).
        -- destruct (inlineER_sound (Lstk := ld 1 :: ld a' :: Ltl) (Rstk := rd r' :: Rt)
                                    (conj I (conj I hLt)) (conj I hRt)) as [hwf hr].
           split; [exact hwf | exact (s_trans (rule_DL_s_g2 a' r' (expandL Ltl) (expandR Rt)) hr)].
      * rewrite (unconsR_none hR huR).
        split; [exact (conj I hLt) |].
        exact (s_trans (rule_DL_s_nil a' (expandL Ltl)) (rule_BL_cons_nil_halt a' (expandL Ltl))).
  - rewrite (unconsL_none huL).
    destruct (inlineBL_sound (Lstk := []) I (wf_bumpR (wf_bumpR hR))) as [hwf hr].
    split; [exact hwf |].
    cbn [expandL] in hr. rewrite (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR) in hr.
    exact (s_trans (rule_DL_nil (expandR Rstk)) hr).
Qed.

Lemma finishTailDL01_sound {R1 : RStack} (hR1 : WFR R1) :
  WFRaw (BR [ld 1] (rd 1 :: R1)) /\
  encodeRaw (DL [ld 0; ld 1] R1) -[ tm ]->* encodeRaw (BR [ld 1] (rd 1 :: R1)).
Proof.
  split; [exact (conj (conj I I) (conj I hR1)) |].
  exact (s_trans (rule_DL_0s 0 [] (expandR R1)) (rule_DL_0_nil (1 :: expandR R1))).
Qed.

Lemma finishTailDL001_sound {R1 : RStack} (hR1 : WFR R1) :
  WFRaw (inlineBL [] (rd 3 :: bumpR (bumpR R1))) /\
  encodeRaw (DL [ld 0; ld 0; ld 1] R1) -[ tm ]->*
  encodeRaw (inlineBL [] (rd 3 :: bumpR (bumpR R1))).
Proof.
  destruct (inlineBL_sound (Lstk := []) (Rstk := rd 3 :: bumpR (bumpR R1))
                           I (conj I (wf_bumpR (wf_bumpR hR1)))) as [hwf hr].
  split; [exact hwf |].
  cbn [expandL expandR expandSegR app] in hr.
  rewrite (expandR_bumpR (wf_bumpR hR1)), (expandR_bumpR hR1) in hr.
  exact (s_trans (s_trans (s_trans (rule_DL_00s 0 [] (expandR R1))
                                   (rule_ER_3_to_DL [0] (expandR R1)))
                          (rule_DL_000 [] (rawBump (expandR R1)))) hr).
Qed.

Lemma finishTailDL_post {s : RawState} (hs : WFRaw s) :
  let res := match s with
             | DL [ld 0; ld 1] R1 => BR [ld 1] (rd 1 :: R1)
             | DL [ld 0; ld 0; ld 1] R1 => inlineBL [] (rd 3 :: bumpR (bumpR R1))
             | _ => s
             end in
  WFRaw res /\ encodeRaw s -[ tm ]->* encodeRaw res.
Proof.
  destruct s as [| [| [[| v0] |] [| [[| [| v1]] |] [| [[| [| v2]] |] [| s3 Ls3]]]] R1 | |];
    first [exact (finishTailDL01_sound (proj2 hs))
          | exact (finishTailDL001_sound (proj2 hs))
          | exact (conj hs (evstep_refl tm _))].
Qed.

Lemma finishTailDL_sound {s : RawState} (hs : WFRaw s) :
  WFRaw (finishTailDL s) /\ encodeRaw s -[ tm ]->* encodeRaw (finishTailDL s).
Proof.
  destruct s as [| Lstk Rstk | |];
    try exact (conj hs (evstep_refl tm _)).
  unfold finishTailDL.
  destruct (stepDLBig Lstk Rstk) as [s1 |] eqn:hbig.
  - destruct (stepDLBig_sound (proj1 hs) (proj2 hs) hbig) as [hwf1 hr1].
    destruct (finishTailDL_post hwf1) as [hwf2 hr2].
    exact (conj hwf2 (s_trans hr1 hr2)).
  - exact (finishTailDL_post hs).
Qed.

Lemma stepDLOne_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (stepDLOne Lstk Rstk) /\
  encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw (stepDLOne Lstk Rstk).
Proof.
  unfold stepDLOne.
  destruct (stepDLBig Lstk Rstk) as [s |] eqn:hbig.
  - destruct (stepDLBig_sound hL hR hbig) as [hwf1 hr1].
    destruct (finishTailDL_sound hwf1) as [hwf2 hr2].
    exact (conj hwf2 (s_trans hr1 hr2)).
  - pose proof (stepDLElem_sound hL hR) as he1.
    destruct (stepDLElem Lstk Rstk) as [| L1 R1 | |]; try exact he1.
    destruct he1 as [[hL1 hR1] hr1].
    destruct (stepDLBig L1 R1) as [s2 |] eqn:hbig2.
    + destruct (stepDLBig_sound hL1 hR1 hbig2) as [hwf2 hr2].
      destruct (finishTailDL_sound hwf2) as [hwf3 hr3].
      exact (conj hwf3 (s_trans (s_trans hr1 hr2) hr3)).
    + destruct (stepDLElem_sound hL1 hR1) as [hwf2 hr2].
      destruct (finishTailDL_sound hwf2) as [hwf3 hr3].
      exact (conj hwf3 (s_trans (s_trans hr1 hr2) hr3)).
Qed.

Definition applyDLCarry (c : DLCarry) (xs : list nat) : list nat :=
  match c with z0 => xs | z1 => 0 :: xs | z2 => 0 :: 0 :: xs end.

Lemma sweepDL_sound (Lstk : LStack) :
  forall (lz : DLCarry) (Rstk : RStack),
    WFL Lstk -> WFR Rstk ->
    WFRaw (sweepDL Lstk lz Rstk) /\
    encodeRawMode rmDL (applyDLCarry lz (expandL Lstk)) (expandR Rstk) -[ tm ]->*
    encodeRaw (sweepDL Lstk lz Rstk).
Proof.
  induction Lstk as [| s Ls ih]; intros lz Rstk hL hR; cbn [sweepDL applyDLCarry].
  - destruct lz.
    + destruct (inlineBL_sound (Lstk := []) I (wf_bumpR (wf_bumpR hR))) as [hwf hr].
      split; [exact hwf |].
      cbn [expandL] in hr |- *. rewrite (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR) in hr.
      exact (s_trans (rule_DL_nil (expandR Rstk)) hr).
    + split; [exact (conj (conj I I) hR) | exact (rule_DL_0_nil (expandR Rstk))].
    + destruct (inlineBL_sound (Lstk := []) I (wf_bumpR (wf_bumpR (Rstk := rd 1 :: Rstk) (conj I hR)))) as [hwf hr].
      split; [exact hwf |].
      cbn [expandL] in hr |- *.
      rewrite (expandR_bumpR (wf_bumpR (Rstk := rd 1 :: Rstk) (conj I hR))), (expandR_bumpR (Rstk := rd 1 :: Rstk) (conj I hR)) in hr.
      exact (s_trans (s_trans (rule_DL_00_nil (expandR Rstk)) (rule_DL_nil (1 :: expandR Rstk))) hr).
  - destruct lz.
    + destruct s as [[| a] | M].
      * exact (ih z1 Rstk (proj2 hL) hR).
      * cbn [expandL expandSegL app].
        destruct (unconsR Rstk) as [[r0 Rt] |] eqn:huR.
        -- destruct (unconsR_some hR huR) as [hRt hReq]. rewrite hReq.
           destruct r0 as [| [| r']].
           ++ split; [exact (conj (conj I (conj I (proj2 hL))) hRt) | exact (rule_DL_s_0 a (expandL Ls) (expandR Rt))].
           ++ split; [exact (conj (conj I (conj I (proj2 hL))) (wf_bumpR (wf_bumpR hRt))) |].
              cbn [encodeRaw expandL expandSegL app].
              rewrite (expandR_bumpR (wf_bumpR hRt)), (expandR_bumpR hRt).
              exact (rule_DL_s_1 a (expandL Ls) (expandR Rt)).
           ++ destruct (inlineER_sound (Lstk := ld 1 :: ld a :: Ls) (Rstk := rd r' :: Rt)
                                       (conj I (conj I (proj2 hL))) (conj I hRt)) as [hwf hr].
              split; [exact hwf | exact (s_trans (rule_DL_s_g2 a r' (expandL Ls) (expandR Rt)) hr)].
        -- rewrite (unconsR_none hR huR).
           split; [exact (conj I (proj2 hL)) |].
           exact (s_trans (rule_DL_s_nil a (expandL Ls)) (rule_BL_cons_nil_halt a (expandL Ls))).
      * pose proof (stepDLOne_sound hL hR) as hfb.
        destruct Ls as [| sL Ls']; [exact hfb |].
        cbn [isEmptyL].
        destruct Rstk as [| [[| [| [| [| vR]]]] | | |] Rt]; try exact hfb.
        destruct (checkSQ01 M qs0) as [q' |] eqn:hs0; [| exact hfb].
        destruct (checkSQ01_some_iff (proj1 hL) hs0) as [hrun h01].
        destruct (expandL_cons_nonempty sL Ls') as [t0 [T' htail_eq]].
        pose proof (sList_DL_sound (BTree_toBools M) qs0 q' hrun t0 T' (expandR Rt)) as h1.
        destruct h01 as [-> | ->].
        -- destruct (ih z0 (rd 3 :: midR false M :: Rt) (proj2 hL)
                        (conj I (conj (conj (proj1 hL) (ex_intro _ qs0 (conj hrun (or_introl eq_refl)))) (proj2 hR)))) as [hwf hr].
           split; [exact hwf |].
           assert (hst : encodeRawMode rmDL (expandL (midL M :: sL :: Ls')) (expandR (rd 3 :: Rt)) -[ tm ]->*
                         encodeRawMode rmDL (expandL (sL :: Ls')) (expandR (rd 3 :: midR false M :: Rt))).
           { change (expandL (midL M :: sL :: Ls')) with (BTree_toDigits M ++ expandL (sL :: Ls')).
             rewrite htail_eq. cbn [expandR expandSegR sExL sRTop qsOfBool app] in h1 |- *. exact h1. }
           exact (s_trans hst hr).
        -- destruct (ih z1 (rd 1 :: midR false M :: Rt) (proj2 hL)
                        (conj I (conj (conj (proj1 hL) (ex_intro _ qs1 (conj hrun (or_intror eq_refl)))) (proj2 hR)))) as [hwf hr].
           split; [exact hwf |].
           assert (hst : encodeRawMode rmDL (expandL (midL M :: sL :: Ls')) (expandR (rd 3 :: Rt)) -[ tm ]->*
                         encodeRawMode rmDL (0 :: expandL (sL :: Ls')) (expandR (rd 1 :: midR false M :: Rt))).
           { change (expandL (midL M :: sL :: Ls')) with (BTree_toDigits M ++ expandL (sL :: Ls')).
             rewrite htail_eq. cbn [expandR expandSegR sExL sRTop qsOfBool app] in h1 |- *. exact h1. }
           exact (s_trans hst hr).
    + destruct s as [[| [| b]] | M].
      * exact (ih z2 Rstk (proj2 hL) hR).
      * destruct (ih z1 (rd 1 :: Rstk) (proj2 hL) (conj I hR)) as [hwf hr].
        split; [exact hwf | exact (s_trans (rule_DL_0s 0 (expandL Ls) (expandR Rstk)) hr)].
      * split; [exact (conj (conj I (proj2 hL)) (conj I hR)) | exact (rule_DL_0s (S b) (expandL Ls) (expandR Rstk))].
      * pose proof (stepDLOne_sound (Lstk := ld 0 :: midL M :: Ls) (conj I hL) hR) as hfb.
        destruct Ls as [| sL Ls']; [exact hfb |].
        cbn [isEmptyL].
        destruct Rstk as [| [[| [| vR]] | | |] Rt]; try exact hfb.
        destruct (checkSQ01 M qs1) as [q' |] eqn:hs1; [| exact hfb].
        destruct (checkSQ01_some_iff (proj1 hL) hs1) as [hrun h01].
        destruct (expandL_cons_nonempty sL Ls') as [t0 [T' htail_eq]].
        pose proof (sList_DL_sound (BTree_toBools M) qs1 q' hrun t0 T' (expandR Rt)) as h1.
        destruct h01 as [-> | ->].
        -- destruct (ih z0 (rd 3 :: midR true M :: Rt) (proj2 hL)
                        (conj I (conj (conj (proj1 hL) (ex_intro _ qs0 (conj hrun (or_introl eq_refl)))) (proj2 hR)))) as [hwf hr].
           split; [exact hwf |].
           assert (hst : encodeRawMode rmDL (0 :: expandL (midL M :: sL :: Ls')) (expandR (rd 1 :: Rt)) -[ tm ]->*
                         encodeRawMode rmDL (expandL (sL :: Ls')) (expandR (rd 3 :: midR true M :: Rt))).
           { change (expandL (midL M :: sL :: Ls')) with (BTree_toDigits M ++ expandL (sL :: Ls')).
             rewrite htail_eq. cbn [expandR expandSegR sExL sRTop qsOfBool app] in h1 |- *. exact h1. }
           exact (s_trans hst hr).
        -- destruct (ih z1 (rd 1 :: midR true M :: Rt) (proj2 hL)
                        (conj I (conj (conj (proj1 hL) (ex_intro _ qs1 (conj hrun (or_intror eq_refl)))) (proj2 hR)))) as [hwf hr].
           split; [exact hwf |].
           assert (hst : encodeRawMode rmDL (0 :: expandL (midL M :: sL :: Ls')) (expandR (rd 1 :: Rt)) -[ tm ]->*
                         encodeRawMode rmDL (0 :: expandL (sL :: Ls')) (expandR (rd 1 :: midR true M :: Rt))).
           { change (expandL (midL M :: sL :: Ls')) with (BTree_toDigits M ++ expandL (sL :: Ls')).
             rewrite htail_eq. cbn [expandR expandSegR sExL sRTop qsOfBool app] in h1 |- *. exact h1. }
           exact (s_trans hst hr).
    + destruct s as [[| [| c]] | M].
      * destruct Ls as [| sL Ls']; cbn [isEmptyL].
        -- destruct (inlineBL_sound (Lstk := []) (Rstk := rd 3 :: bumpR Rstk) I (conj I (wf_bumpR hR))) as [hwf hr].
           split; [exact hwf |].
           cbn [expandL expandR expandSegR app] in hr |- *. rewrite (expandR_bumpR hR) in hr.
           exact (s_trans (rule_DL_000 [] (expandR Rstk)) hr).
        -- destruct (ih z0 (rd 3 :: bumpR Rstk) (proj2 hL) (conj I (wf_bumpR hR))) as [hwf hr].
           split; [exact hwf |].
           destruct (expandL_cons_nonempty sL Ls') as [t0 [T' htail_eq]].
           cbn [applyDLCarry expandR expandSegR app] in hr. rewrite (expandR_bumpR hR) in hr.
           assert (h2 : encodeRawMode rmBL (expandL (sL :: Ls')) (3 :: rawBump (expandR Rstk)) -[ tm ]->*
                        encodeRawMode rmDL (expandL (sL :: Ls')) (3 :: rawBump (expandR Rstk))).
           { rewrite htail_eq. exact (rule_BL_cons_cons t0 3 T' (rawBump (expandR Rstk))). }
           exact (s_trans (s_trans (rule_DL_000 (expandL (sL :: Ls')) (expandR Rstk)) h2) hr).
      * destruct Ls as [| sL Ls']; cbn [isEmptyL].
        -- destruct (inlineBL_sound (Lstk := []) (Rstk := rd 3 :: bumpR (bumpR Rstk))
                                    I (conj I (wf_bumpR (wf_bumpR hR)))) as [hwf hr].
           split; [exact hwf |].
           cbn [expandL expandR expandSegR app] in hr |- *.
           rewrite (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR) in hr.
           exact (s_trans (s_trans (s_trans (rule_DL_00s 0 [] (expandR Rstk))
                                            (rule_ER_3_to_DL [0] (expandR Rstk)))
                                   (rule_DL_000 [] (rawBump (expandR Rstk)))) hr).
        -- destruct (ih z0 (rd 3 :: bumpR (bumpR Rstk)) (proj2 hL) (conj I (wf_bumpR (wf_bumpR hR)))) as [hwf hr].
           split; [exact hwf |].
           destruct (expandL_cons_nonempty sL Ls') as [t0 [T' htail_eq]].
           cbn [applyDLCarry expandR expandSegR app] in hr.
           rewrite (expandR_bumpR (wf_bumpR hR)), (expandR_bumpR hR) in hr.
           assert (h4 : encodeRawMode rmBL (expandL (sL :: Ls')) (3 :: rawBump (rawBump (expandR Rstk))) -[ tm ]->*
                        encodeRawMode rmDL (expandL (sL :: Ls')) (3 :: rawBump (rawBump (expandR Rstk)))).
           { rewrite htail_eq. exact (rule_BL_cons_cons t0 3 T' (rawBump (rawBump (expandR Rstk)))). }
           exact (s_trans (s_trans (s_trans (s_trans (rule_DL_00s 0 (expandL (sL :: Ls')) (expandR Rstk))
                                                     (rule_ER_3_to_DL (0 :: expandL (sL :: Ls')) (expandR Rstk)))
                                            (rule_DL_000 (expandL (sL :: Ls')) (rawBump (expandR Rstk)))) h4) hr).
      * split; [exact (conj (conj I (conj I (conj I (proj2 hL)))) (wf_bumpR hR)) |].
        cbn [encodeRaw expandL expandSegL app]. rewrite (expandR_bumpR hR).
        exact (s_trans (rule_DL_00s (S c) (expandL Ls) (expandR Rstk))
                       (rule_ER_3_to_DL (S c :: expandL Ls) (expandR Rstk))).
      * exact (stepDLOne_sound (Lstk := ld 0 :: ld 0 :: midL M :: Ls) (conj I (conj I hL)) hR).
Qed.

Fixpoint listCodeR (ds : list nat) : N :=
  match ds with
  | [] => 1%N
  | d :: ds' => (2 * listCodeR ds' + N.of_nat d)%N
  end.

Lemma listCodeR_pos (ds : list nat) : (0 < listCodeR ds)%N.
Proof.
  induction ds as [| d ds ih]; cbn [listCodeR]; lia.
Qed.

Lemma listCodeR_inj (ds1 : list nat) :
  forall ds2, (forall d, In d ds1 -> d <= 1) -> (forall d, In d ds2 -> d <= 1) ->
    listCodeR ds1 = listCodeR ds2 -> ds1 = ds2.
Proof.
  induction ds1 as [| d1 t1 ih]; intros [| d2 t2] h1 h2 heq; cbn [listCodeR] in heq.
  - reflexivity.
  - pose proof (listCodeR_pos t2). lia.
  - pose proof (listCodeR_pos t1). lia.
  - assert (hd1 : d1 <= 1) by (apply h1; left; reflexivity).
    assert (hd2 : d2 <= 1) by (apply h2; left; reflexivity).
    assert (hdeq : d1 = d2) by lia.
    assert (hteq : listCodeR t1 = listCodeR t2) by lia.
    subst d2. f_equal.
    exact (ih t2 (fun d hd => h1 d (or_intror hd)) (fun d hd => h2 d (or_intror hd)) hteq).
Qed.

Lemma treeCodeR_eq (t : BTree) :
  forall acc : N,
    treeCodeR t acc = fold_right (fun d a => (2 * a + N.of_nat d)%N) acc (BTree_toDigits t).
Proof.
  induction t as [[|] | ? ? ? ? ? ? ? ? ? ? ? ? ? l ihl r ihr]; intro acc; cbn [treeCodeR].
  - cbn. lia.
  - cbn. lia.
  - unfold BTree_toDigits. cbn [BTree_toBools]. rewrite map_app, fold_right_app, ihr, ihl. reflexivity.
Qed.

Lemma foldr_eq_listCodeR (ds : list nat) :
  fold_right (fun d a => (2 * a + N.of_nat d)%N) 1%N ds = listCodeR ds.
Proof.
  induction ds as [| d ds ih]; cbn [fold_right listCodeR]; [reflexivity | rewrite ih; reflexivity].
Qed.

Lemma toDigits_bin (t : BTree) : forall d, In d (BTree_toDigits t) -> d <= 1.
Proof.
  intros d hd. unfold BTree_toDigits in hd.
  apply in_map_iff in hd. destruct hd as [[|] [<- _]]; cbn [bitNat]; lia.
Qed.

Lemma wallCodeLAux_sound (Lstk : LStack) :
  forall k : N, wallCodeLAux Lstk = k -> k <> 0%N ->
    (forall d, In d (expandL Lstk) -> d <= 1) /\ listCodeR (expandL Lstk) = k.
Proof.
  induction Lstk as [| [a | t] Ls ih]; intros k h hne; cbn [wallCodeLAux] in h.
  - subst k. split; [intros d [] | reflexivity].
  - destruct (a <=? 1) eqn:ha; [| subst k; contradiction].
    apply Nat.leb_le in ha.
    destruct (N.eqb (wallCodeLAux Ls) 0%N || N.leb 128%N (wallCodeLAux Ls)) eqn:hsub;
      [subst k; contradiction |].
    apply orb_false_iff in hsub. destruct hsub as [hsub0 _].
    apply N.eqb_neq in hsub0.
    destruct (ih _ eq_refl hsub0) as [hbin hcode].
    split.
    + intros d [<- | hd]; [exact ha | exact (hbin d hd)].
    + cbn [expandL expandSegL listCodeR app]. rewrite hcode. exact h.
  - destruct Ls as [| s2 Ls2]; [| subst k; contradiction].
    destruct (treeLe7 t 0 <=? 7); [| subst k; contradiction].
    cbn [expandL expandSegL]. rewrite app_nil_r.
    split; [exact (toDigits_bin t) | rewrite <- foldr_eq_listCodeR, <- treeCodeR_eq; exact h].
Qed.

Lemma wallCodeL_eq_of {Lstk : LStack} {ds : list nat}
    (h : wallCodeL Lstk = listCodeR ds) (hbin : forall d, In d ds -> d <= 1) :
  expandL Lstk = ds.
Proof.
  destruct Lstk as [| s Ls]; cbn [wallCodeL] in h.
  - pose proof (listCodeR_pos ds). lia.
  - pose proof (listCodeR_pos ds).
    destruct (wallCodeLAux_sound (s :: Ls) (listCodeR ds) h ltac:(lia)) as [hbinL hcodeL].
    exact (listCodeR_inj _ _ hbinL hbin hcodeL).
Qed.

Ltac bin_list :=
  intros d hd; repeat (destruct hd as [<- | hd]; [lia |]); destruct hd.

Lemma finishWallDL_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (finishWallDL Lstk Rstk) /\
  encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw (finishWallDL Lstk Rstk).
Proof.
  unfold finishWallDL.
  destruct (N.eqb (wallCodeL Lstk) 10%N) eqn:h10.
  - apply N.eqb_eq in h10.
    assert (hLeq : expandL Lstk = [0; 1; 0]) by (apply wallCodeL_eq_of; [exact h10 | bin_list]).
    destruct Rstk as [| [[| [| [| [| v]]]] | | |] Rt]; try exact (conj (conj hL hR) (evstep_refl tm _)).
    split; [repeat split; exact (proj2 hR) |].
    cbn [encodeRaw expandR expandSegR app]. rewrite hLeq. exact (rule_DL_wall_010 (expandR Rt)).
  - destruct (N.eqb (wallCodeL Lstk) 24%N) eqn:h24.
    + apply N.eqb_eq in h24.
      assert (hLeq : expandL Lstk = [0; 0; 0; 1]) by (apply wallCodeL_eq_of; [exact h24 | bin_list]).
      destruct Rstk as [| [[| [| v]] | | |] Rt]; try exact (conj (conj hL hR) (evstep_refl tm _)).
      split; [repeat split; exact (proj2 hR) |].
      cbn [encodeRaw expandR expandSegR app]. rewrite hLeq. exact (rule_DL_wall_0001 (expandR Rt)).
    + destruct (N.eqb (wallCodeL Lstk) 3%N) eqn:h3.
      * apply N.eqb_eq in h3.
        assert (hLeq : expandL Lstk = [1]) by (apply wallCodeL_eq_of; [exact h3 | bin_list]).
        destruct Rstk as [| [[| [| [| [| v1]]]] | | |] [| [[| [| [| [| v2]]]] | | |] Rt]];
          try exact (conj (conj hL hR) (evstep_refl tm _)).
        split; [repeat split; exact (proj2 (proj2 hR)) |].
        cbn [encodeRaw expandR expandSegR app]. rewrite hLeq. exact (rule_DL_wall_1_33 (expandR Rt)).
      * destruct (N.eqb (wallCodeL Lstk) 7%N) eqn:h7.
        -- apply N.eqb_eq in h7.
           assert (hLeq : expandL Lstk = [1; 1]) by (apply wallCodeL_eq_of; [exact h7 | bin_list]).
           destruct Rstk as [| [[| [| [| [| v]]]] | | |] Rt]; try exact (conj (conj hL hR) (evstep_refl tm _)).
           split; [repeat split; exact (wf_bumpR (proj2 hR)) |].
           cbn [encodeRaw expandR expandSegR app]. rewrite hLeq, (expandR_bumpR (proj2 hR)).
           exact (rule_DL_wall_11 (expandR Rt)).
        -- destruct (N.eqb (wallCodeL Lstk) 25%N) eqn:h25.
           ++ apply N.eqb_eq in h25.
              assert (hLeq : expandL Lstk = [1; 0; 0; 1]) by (apply wallCodeL_eq_of; [exact h25 | bin_list]).
              destruct Rstk as [| [[| [| [| [| v]]]] | | |] Rt]; try exact (conj (conj hL hR) (evstep_refl tm _)).
              split; [repeat split; exact (wf_bumpR (proj2 hR)) |].
              cbn [encodeRaw expandR expandSegR app]. rewrite hLeq, (expandR_bumpR (proj2 hR)).
              exact (rule_DL_wall_1001 (expandR Rt)).
           ++ destruct (N.eqb (wallCodeL Lstk) 15%N) eqn:h15.
              ** apply N.eqb_eq in h15.
                 assert (hLeq : expandL Lstk = [1; 1; 1]) by (apply wallCodeL_eq_of; [exact h15 | bin_list]).
                 destruct Rstk as [| [[| [| [| [| v1]]]] | | |] [| [[| [| [| v2]]] | | |] Rt]];
                   try exact (conj (conj hL hR) (evstep_refl tm _)).
                 split; [repeat split; exact (proj2 (proj2 hR)) |].
                 cbn [encodeRaw expandR expandSegR app]. rewrite hLeq. exact (rule_DL_wall_111_32 (expandR Rt)).
              ** destruct (N.eqb (wallCodeL Lstk) 205%N) eqn:h205.
                 --- apply N.eqb_eq in h205.
                     assert (hLeq : expandL Lstk = [1; 0; 1; 1; 0; 0; 1]) by (apply wallCodeL_eq_of; [exact h205 | bin_list]).
                     destruct Rstk as [| [[| [| [| [| v]]]] | | |] Rt]; try exact (conj (conj hL hR) (evstep_refl tm _)).
                     split; [repeat split; exact (wf_bumpR (proj2 hR)) |].
                     cbn [encodeRaw expandR expandSegR app]. rewrite hLeq, (expandR_bumpR (proj2 hR)).
                     exact (rule_DL_wall_1011001 (expandR Rt)).
                 --- exact (conj (conj hL hR) (evstep_refl tm _)).
Qed.

Lemma tryDLOnesCore_sound {k : nat} {Ltail : LStack} {Rt : RStack}
    {s' : RawState} (hLt : WFL Ltail) (hRt : WFR Rt)
    (h : tryDLOnesCore k Ltail Rt = Some s') :
  WFRaw s' /\
  encodeRawMode rmDL (repeat 1 k ++ expandL Ltail) (3 :: expandR Rt) -[ tm ]->* encodeRaw s'.
Proof.
  assert (hR4_spec : forall m : nat, 0 < m ->
    let Rtail := bumpR Rt in
    let R4 := if m <=? 1 then Rtail else rep4 (m - 2) :: Rtail in
    WFR R4 /\ expandR R4 = repeat 4 (m - 1) ++ rawBump (expandR Rt)).
  { intros m hm. cbn zeta. destruct (m <=? 1) eqn:hm1.
    - apply Nat.leb_le in hm1. replace (m - 1) with 0 by lia.
      exact (conj (wf_bumpR hRt) (expandR_bumpR hRt)).
    - apply Nat.leb_gt in hm1.
      split; [exact (conj I (wf_bumpR hRt)) |].
      cbn [expandR expandSegR]. rewrite (expandR_bumpR hRt).
      replace (S (m - 2)) with (m - 1) by lia. reflexivity. }
  unfold tryDLOnesCore in h.
  destruct Ltail as [| sT Ts].
  - destruct (3 <=? k) eqn:hk; [| discriminate].
    apply Nat.leb_le in hk. injection h as <-.
    set (m := Nat.div2 (k - 1)).
    pose proof (Nat.div2_odd (k - 1)) as hdo. fold m in hdo.
    assert (hm : 0 < m) by (destruct (Nat.odd (k - 1)); cbn [Nat.b2n] in hdo; lia).
    destruct (hR4_spec m hm) as [hR4wf hR4exp].
    pose proof (Nat.odd_pred k ltac:(lia)) as hop.
    rewrite <- Nat.sub_1_r in hop. rewrite hop, <- Nat.negb_odd in hdo.
    destruct (Nat.odd k); cbn [negb Nat.b2n] in hdo.
    + assert (hk_eq : k = 2 * S (m - 1) + 1) by lia.
      split; [repeat split; exact hR4wf |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app].
      rewrite app_nil_r, hR4exp, hk_eq, repeat_app.
      exact (rule_DL_ones_pairs (m - 1) 1 [] (expandR Rt)).
    + assert (hk_eq : k = 2 * S (m - 1) + 2) by lia.
      split; [repeat split; exact hR4wf |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app].
      rewrite app_nil_r, hR4exp, hk_eq, repeat_app.
      exact (rule_DL_ones_pairs (m - 1) 1 [1] (expandR Rt)).
  - destruct (expandL_cons_nonempty sT Ts) as [a [Wt hTeq]].
    destruct (2 <=? k) eqn:hk; [| discriminate].
    apply Nat.leb_le in hk. injection h as <-.
    set (m := Nat.div2 k).
    pose proof (Nat.div2_odd k) as hdo. fold m in hdo.
    assert (hm : 0 < m) by (destruct (Nat.odd k); cbn [Nat.b2n] in hdo; lia).
    destruct (hR4_spec m hm) as [hR4wf hR4exp].
    destruct (Nat.odd k); cbn [Nat.b2n] in hdo.
    + assert (hk_eq : k = 2 * S (m - 1) + 1) by lia.
      split; [exact (conj (conj I hLt) (conj I (conj I hR4wf))) |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app].
      rewrite hR4exp, hk_eq, repeat_app, <- app_assoc.
      exact (rule_DL_ones_pairs (m - 1) 1 (expandL (sT :: Ts)) (expandR Rt)).
    + assert (hk_eq : k = 2 * S (m - 1)) by lia.
      split; [exact (conj hLt (conj I (conj I hR4wf))) |].
      cbn [encodeRaw expandR expandSegR app].
      rewrite hTeq, hR4exp, hk_eq.
      exact (rule_DL_ones_pairs (m - 1) a Wt (expandR Rt)).
Qed.

Lemma tryDLOnesPacked_sound {Lstk : LStack} {Rstk : RStack} {s' : RawState}
    (hL : WFL Lstk) (hR : WFR Rstk) (h : tryDLOnesPacked Lstk Rstk = Some s') :
  WFRaw s' /\ encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw s'.
Proof.
  unfold tryDLOnesPacked in h.
  destruct Rstk as [| [[| [| [| [| v]]]] | | |] Rt]; try discriminate.
  destruct Lstk as [| [[| [| vL]] | M] Lrest]; try discriminate.
  - destruct Lrest as [| [v2 | M] Lrest2]; try discriminate.
    destruct (BTree_firstBit M); [| discriminate].
    pose proof (splitOnes_spec (proj1 (proj2 hL))) as hsp.
    destruct (BTree_splitOnes M) as [k [t |]]; cbn [fst snd optToBools] in hsp.
    + destruct (tryDLOnesCore_sound (Ltail := midL t :: Lrest2) (conj (proj1 hsp) (proj2 (proj2 hL))) (proj2 hR) h)
        as [hwf hr].
      split; [exact hwf |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app] in hr |- *.
      unfold BTree_toDigits in hr |- *. rewrite (proj2 hsp), map_app, map_repeat, <- app_assoc.
      exact hr.
    + destruct (tryDLOnesCore_sound (proj2 (proj2 hL)) (proj2 hR) h) as [hwf hr].
      split; [exact hwf |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app] in hr |- *.
      unfold BTree_toDigits. rewrite (proj2 hsp), app_nil_r, map_repeat.
      exact hr.
  - destruct (BTree_firstBit M); [| discriminate].
    pose proof (splitOnes_spec (proj1 hL)) as hsp.
    destruct (BTree_splitOnes M) as [k [t |]]; cbn [fst snd optToBools] in hsp.
    + destruct (tryDLOnesCore_sound (Ltail := midL t :: Lrest) (conj (proj1 hsp) (proj2 hL)) (proj2 hR) h)
        as [hwf hr].
      split; [exact hwf |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app] in hr |- *.
      unfold BTree_toDigits in hr |- *. rewrite (proj2 hsp), map_app, map_repeat, <- app_assoc.
      exact hr.
    + destruct (tryDLOnesCore_sound (proj2 hL) (proj2 hR) h) as [hwf hr].
      split; [exact hwf |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app] in hr |- *.
      unfold BTree_toDigits. rewrite (proj2 hsp), app_nil_r, map_repeat.
      exact hr.
Qed.

Lemma tryDLOnes_sound {Lstk : LStack} {Rstk : RStack} {s' : RawState}
    (hL : WFL Lstk) (hR : WFR Rstk) (h : tryDLOnes Lstk Rstk = Some s') :
  WFRaw s' /\ encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw s'.
Proof.
  destruct (maybePackL_spec hL) as [hpk hexp].
  destruct (tryDLOnesPacked_sound hpk hR h) as [hwf hr].
  split; [exact hwf | cbn [encodeRaw] in hr |- *; rewrite <- hexp; exact hr].
Qed.

Lemma finishTailDedup0_post {L1 : LStack} {R1 : RStack} (hL1 : WFL L1) (hR1 : WFR R1) :
  let res := match L1 with
             | [ld 0; ld 1] => BR [ld 1] (rd 1 :: R1)
             | [ld 0; ld 0; ld 1] => inlineBL [] (rd 3 :: bumpR (bumpR R1))
             | _ => finishWallDL L1 R1
             end in
  WFRaw res /\ encodeRaw (DL L1 R1) -[ tm ]->* encodeRaw res.
Proof.
  destruct L1 as [| [[| v0] |] [| [[| [| v1]] |] [| [[| [| v2]] |] [| s3 Ls3]]]];
    first [exact (finishTailDL01_sound hR1)
          | exact (finishTailDL001_sound hR1)
          | exact (finishWallDL_sound hL1 hR1)].
Qed.

Lemma finishTailDedup0_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (finishTailDedup0 Lstk Rstk) /\
  encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw (finishTailDedup0 Lstk Rstk).
Proof.
  unfold finishTailDedup0.
  destruct (stepDLBig Lstk Rstk) as [s1 |] eqn:hbig.
  - destruct (stepDLBig_sound hL hR hbig) as [hwf1 hr1].
    destruct s1 as [| L1 R1 | |]; try exact (conj hwf1 hr1).
    destruct (finishTailDedup0_post (proj1 hwf1) (proj2 hwf1)) as [hwf2 hr2].
    exact (conj hwf2 (s_trans hr1 hr2)).
  - exact (finishTailDedup0_post hL hR).
Qed.

Lemma finishTailDedup_sound {s : RawState} (hs : WFRaw s) :
  WFRaw (finishTailDedup s) /\ encodeRaw s -[ tm ]->* encodeRaw (finishTailDedup s).
Proof.
  destruct s as [| Lstk Rstk | |]; try exact (conj hs (evstep_refl tm _)).
  unfold finishTailDedup.
  destruct (tryDLOnes Lstk Rstk) as [s' |] eqn:ho.
  - destruct (tryDLOnes_sound (proj1 hs) (proj2 hs) ho) as [hwf1 hr1].
    destruct s' as [| L1 R1 | |]; try exact (conj hwf1 hr1).
    destruct (finishTailDedup0_sound (proj1 hwf1) (proj2 hwf1)) as [hwf2 hr2].
    exact (conj hwf2 (s_trans hr1 hr2)).
  - exact (finishTailDedup0_sound (proj1 hs) (proj2 hs)).
Qed.

Lemma doDLOnceDedup_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (doDLOnceDedup Lstk Rstk) /\
  encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw (doDLOnceDedup Lstk Rstk).
Proof.
  destruct (maybePackL_spec hL) as [hpk hexp].
  unfold doDLOnceDedup.
  destruct (tryDLOnesPacked (maybePackL Lstk) Rstk) as [s1 |] eqn:ho.
  - destruct (tryDLOnesPacked_sound hpk hR ho) as [hwf1 hr1].
    destruct (finishTailDedup_sound hwf1) as [hwf2 hr2].
    split; [exact hwf2 | cbn [encodeRaw] in hr1 |- *; rewrite <- hexp; exact (s_trans hr1 hr2)].
  - destruct (sweepDL_sound (maybePackL Lstk) z0 Rstk hpk hR) as [hwf1 hr1].
    destruct (finishTailDedup_sound hwf1) as [hwf2 hr2].
    split; [exact hwf2 | cbn [encodeRaw applyDLCarry] in hr1 |- *; rewrite <- hexp; exact (s_trans hr1 hr2)].
Qed.

Lemma doDLDedup_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (doDLDedup Lstk Rstk) /\
  encodeRaw (DL Lstk Rstk) -[ tm ]->* encodeRaw (doDLDedup Lstk Rstk).
Proof.
  pose proof (doDLOnceDedup_sound hL hR) as h1.
  unfold doDLDedup.
  destruct (doDLOnceDedup Lstk Rstk) as [| L1 R1 | |]; try exact h1.
  destruct h1 as [[hL1 hR1] hr1].
  destruct (doDLOnceDedup_sound hL1 hR1) as [hwf2 hr2].
  exact (conj hwf2 (s_trans hr1 hr2)).
Qed.

Lemma brWallPrefix_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  let res := brWallPrefix Lstk Rstk in
  WFL (fst res) /\ WFR (snd res) /\
  encodeRaw (BR Lstk Rstk) -[ tm ]->* encodeRaw (BR (fst res) (snd res)).
Proof.
  assert (hrefl : WFL Lstk /\ WFR Rstk /\ encodeRaw (BR Lstk Rstk) -[ tm ]->* encodeRaw (BR Lstk Rstk))
    by exact (conj hL (conj hR (evstep_refl tm _))).
  destruct Lstk as [| [[| [| v0]] |] Ls1]; try exact hrefl.
  - destruct Ls1 as [| [[| v1] |] [| [[| [| v2]] |] [| s3 Ls3]]]; try exact hrefl.
    destruct Rstk as [| [[| [| [| [| r0]]]] | | |] Rs1]; try exact hrefl.
    + destruct Rs1 as [| [[| [| [| [| [| r1]]]]] | | |] Rt]; try exact hrefl.
      cbn [brWallPrefix fst snd].
      refine (conj _ (conj (wf_bumpR (proj2 (proj2 hR))) _)); [repeat split |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app].
      rewrite (expandR_bumpR (proj2 (proj2 hR))). exact (rule_BR_wall_1_4 (expandR Rt)).
    + destruct Rs1 as [| [[| [| [| [| [| [| [| r1]]]]]]] | | |] Rt]; try exact hrefl.
      cbn [brWallPrefix fst snd].
      refine (conj _ (conj (wf_bumpR3 (proj2 (proj2 hR))) _)); [repeat split |].
      cbn [encodeRaw expandL expandSegL expandR expandSegR app].
      rewrite (expandR_bumpR3 (proj2 (proj2 hR))). exact (rule_BR_wall_3_6 (expandR Rt)).
  - destruct Ls1 as [| s1 Ls2]; try exact hrefl.
    destruct Rstk as [| [[| [| r0]] | | |] Rs1]; try exact hrefl.
    destruct Rs1 as [| [[| [| [| [| r1]]]] | | |] Rs2]; try exact hrefl.
    destruct Rs2 as [| [[| [| [| r2]]] | | |] Rs3]; try exact hrefl.
    destruct Rs3 as [| [[| [| [| [| [| r3]]]]] | | |] Rt]; try exact hrefl.
    cbn [brWallPrefix fst snd].
    refine (conj _ (conj (wf_bumpR6 (proj2 (proj2 (proj2 (proj2 hR))))) _)); [repeat split |].
    cbn [encodeRaw expandL expandSegL expandR expandSegR app].
    rewrite (expandR_bumpR6 (proj2 (proj2 (proj2 (proj2 hR))))). exact (rule_BR_wall_1_3_2_4 (expandR Rt)).
Qed.

Lemma runBRDedup_sound {Lstk : LStack} {Rstk : RStack} (hL : WFL Lstk) (hR : WFR Rstk) :
  WFRaw (runBRDedup Lstk Rstk) /\
  encodeRaw (BR Lstk Rstk) -[ tm ]->* encodeRaw (runBRDedup Lstk Rstk).
Proof.
  pose proof (brWallPrefix_sound hL hR) as hp.
  unfold runBRDedup.
  destruct (brWallPrefix Lstk Rstk) as [L0 R0]. cbn [fst snd] in hp.
  destruct hp as [hL0 [hR0 hr0]].
  pose proof (sweepBR_sound R0 false L0 false hL0 hR0 ltac:(discriminate)) as hsw.
  cbn [applyCarry2] in hsw.
  destruct (sweepBR R0 false L0 false) as [| L1 R1 | |];
    try exact (conj (proj1 hsw) (s_trans hr0 (proj2 hsw))).
  destruct hsw as [[hL1 hR1] hr1].
  destruct (doDLDedup_sound hL1 hR1) as [hwf2 hr2].
  exact (conj hwf2 (s_trans (s_trans hr0 hr1) hr2)).
Qed.

Lemma stepSlim_sound {s s' : RawState} (hwf : WFRaw s) (h : stepSlim s = Some s') :
  WFRaw s' /\ encodeRaw s -[ tm ]->* encodeRaw s'.
Proof.
  destruct s as [Lstk Rstk | Lstk Rstk | Lstk Rstk | Lstk]; cbn [stepSlim] in h.
  - pose proof (runBRDedup_sound (proj1 hwf) (proj2 hwf)) as h1.
    destruct (runBRDedup Lstk Rstk) as [L2 R2 | | |];
      injection h as <-; try exact h1.
    destruct h1 as [[hL2 hR2] hr1].
    destruct (runBRDedup_sound hL2 hR2) as [hwf2 hr2].
    exact (conj hwf2 (s_trans hr1 hr2)).
  - pose proof (doDLDedup_sound (proj1 hwf) (proj2 hwf)) as h1.
    destruct (doDLDedup Lstk Rstk) as [L2 R2 | | |];
      injection h as <-; try exact h1.
    destruct h1 as [[hL2 hR2] hr1].
    destruct (runBRDedup_sound hL2 hR2) as [hwf2 hr2].
    exact (conj hwf2 (s_trans hr1 hr2)).
  - pose proof (inlineER_sound (proj1 hwf) (proj2 hwf)) as h1.
    destruct (inlineER Lstk Rstk) as [L1 R1 | L1 R1 | |].
    + injection h as <-. destruct h1 as [[hL1 hR1] hr1].
      destruct (runBRDedup_sound hL1 hR1) as [hwf2 hr2].
      exact (conj hwf2 (s_trans hr1 hr2)).
    + destruct h1 as [[hL1 hR1] hr1].
      pose proof (doDLDedup_sound hL1 hR1) as h2.
      destruct (doDLDedup L1 R1) as [L2 R2 | | |];
        injection h as <-; try exact (conj (proj1 h2) (s_trans hr1 (proj2 h2))).
      destruct h2 as [[hL2 hR2] hr2].
      destruct (runBRDedup_sound hL2 hR2) as [hwf3 hr3].
      exact (conj hwf3 (s_trans (s_trans hr1 hr2) hr3)).
    + injection h as <-. exact h1.
    + injection h as <-. exact h1.
  - discriminate.
Qed.

Lemma iter_pos_slim_sound (p : positive) :
  forall s s', WFRaw s ->
    iter_pos p stepSlimOpt (Some s) = Some s' ->
    WFRaw s' /\ encodeRaw s -[ tm ]->* encodeRaw s'.
Proof.
  induction p as [q ih | q ih |]; intros s s' hwf h; cbn [iter_pos] in h.
  - destruct (iter_pos q stepSlimOpt (Some s)) as [s1 |] eqn:h1;
      [| rewrite (iter_pos_none stepSlimOpt eq_refl q) in h; discriminate].
    destruct (ih s s1 hwf h1) as [hwf1 hr1].
    destruct (iter_pos q stepSlimOpt (Some s1)) as [s2 |] eqn:h2; [| discriminate].
    destruct (ih s1 s2 hwf1 h2) as [hwf2 hr2].
    destruct (stepSlim_sound hwf2 h) as [hwf3 hr3].
    exact (conj hwf3 (s_trans (s_trans hr1 hr2) hr3)).
  - destruct (iter_pos q stepSlimOpt (Some s)) as [s1 |] eqn:h1;
      [| rewrite (iter_pos_none stepSlimOpt eq_refl q) in h; discriminate].
    destruct (ih s s1 hwf h1) as [hwf1 hr1].
    destruct (ih s1 s' hwf1 h) as [hwf2 hr2].
    exact (conj hwf2 (s_trans hr1 hr2)).
  - exact (stepSlim_sound hwf h).
Qed.

Lemma wf_ck_0 : WFRaw ck_0.
Proof. repeat split. Qed.

Lemma init_reaches_ck0 : c0 -[ tm ]->+ encodeRaw ck_0.
Proof. exact init_to_cfg_BR. Qed.

(* ========================================================================== *)
(* Section 8: Cycle-Entry Bridge & 25,928-Step Translated Cycle               *)
(* ========================================================================== *)

Fixpoint peelDigitsPrefix (k : nat) (Rstk : RStack) : option (list nat) :=
  match k with
  | 0 => Some []
  | S k' =>
    match unconsR Rstk with
    | None => None
    | Some (d, Rt) =>
      match peelDigitsPrefix k' Rt with
      | None => None
      | Some ds => Some (d :: ds)
      end
    end
  end.

Fixpoint list_nat_eqb (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => (x =? y) && list_nat_eqb xs' ys'
  | _, _ => false
  end.

Lemma list_nat_eqb_eq (xs : list nat) :
  forall ys, list_nat_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [| x xs ih]; intros [| y ys] h; cbn [list_nat_eqb] in h;
    try reflexivity; try discriminate.
  apply andb_true_iff in h. destruct h as [hxy htl].
  apply Nat.eqb_eq in hxy. subst y. f_equal. exact (ih ys htl).
Qed.

Definition target22 : list nat :=
  [1; 3; 2; 3; 3; 3; 4; 3; 3; 3; 3; 3; 3; 5; 5; 3; 3; 3; 3; 5; 5; 3].

Definition checkCycleEntry22 (s : RawState) : bool :=
  match s with
  | BR [ld 1] Rstk =>
    match peelDigitsPrefix 22 Rstk with
    | Some ds => list_nat_eqb ds target22
    | None => false
    end
  | _ => false
  end.

Lemma peelDigitsPrefix_sound (k : nat) :
  forall {Rstk : RStack} {ds : list nat},
    WFR Rstk -> peelDigitsPrefix k Rstk = Some ds ->
    exists Rrem : list nat, expandR Rstk = ds ++ Rrem.
Proof.
  induction k as [| k ih]; intros Rstk ds hR h; cbn [peelDigitsPrefix] in h.
  - injection h as <-. exists (expandR Rstk). reflexivity.
  - destruct (unconsR Rstk) as [[d Rt] |] eqn:hu; [| discriminate].
    destruct (unconsR_some hR hu) as [hRt hReq].
    destruct (peelDigitsPrefix k Rt) as [ds' |] eqn:hp; [| discriminate].
    injection h as <-.
    destruct (ih Rt ds' hRt hp) as [Rrem hRem].
    exists Rrem. rewrite hReq, hRem. reflexivity.
Qed.

Fixpoint N_syms_le (k : nat) (r : N) : list Sym :=
  match k with
  | 0 => []
  | S k' => (if N.odd r then S1 else S0) :: N_syms_le k' (N.div2 r)
  end.

Definition p115_syms : list Sym := N_syms_le 115 0x3dfbf7bdef7efdef7bdef7def7bbd%N.
Definition w150_syms : list Sym := N_syms_le 150 0x3bbf7ef7bf7eef7bdeef7bdefdfbbdefdfbdef%N.
Definition l3_syms : list Sym := [S1; S1; S0].

Fixpoint encWordSyms (xs : list nat) : list Sym :=
  match xs with
  | [] => []
  | a :: xr => repeat S1 (S a) ++ S0 :: encWordSyms xr
  end.

Lemma repSym_eq_Str_app (b : Sym) (n : nat) (tail : side) :
  repSym b n tail = Str_app (repeat b n) tail.
Proof.
  induction n as [| n ih]; cbn [repSym repeat Str_app]; [reflexivity | f_equal; exact ih].
Qed.

Lemma encWord_app_Str_app (xs ys : list nat) :
  encWord (xs ++ ys) = Str_app (encWordSyms xs) (encWord ys).
Proof.
  induction xs as [| a xs ih]; cbn [app encWord encWordSyms].
  - reflexivity.
  - rewrite Str_app_assoc, <- repSym_eq_Str_app. cbn [Str_app]. rewrite ih. reflexivity.
Qed.

Lemma ds22_syms_cert : encWordSyms target22 = S1 :: p115_syms.
Proof. vm_compute. reflexivity. Qed.

Record CycState : Type := mkCyc {
  cyc_q : Q;
  cyc_h : Sym;
  cyc_l : list Sym;
  cyc_r : list Sym
}.

Definition cpCyc0 : CycState := mkCyc B S1 l3_syms p115_syms.
Definition cpCycEnd : CycState := mkCyc B S1 l3_syms (p115_syms ++ w150_syms).

Definition evalCyc (tail : side) (s : CycState) : Q * tape :=
  (cyc_q s, (Str_app (cyc_l s) 0inf, cyc_h s, Str_app (cyc_r s) tail)).

Lemma checkCycleEntry22_sound {s : RawState} (hwf : WFRaw s)
    (hchk : checkCycleEntry22 s = true) :
  exists tail : side, encodeRaw s = evalCyc tail cpCyc0.
Proof.
  destruct s as [[| [[| [| v]] |] [| s2 Ls2]] Rstk | | |];
    cbn [checkCycleEntry22] in hchk; try discriminate.
  destruct (peelDigitsPrefix 22 Rstk) as [ds |] eqn:hp; [| discriminate].
  apply list_nat_eqb_eq in hchk. subst ds.
  destruct (peelDigitsPrefix_sound 22 (proj2 hwf) hp) as [Rrem hRem].
  exists (encWord Rrem).
  unfold encodeRaw, encodeRawMode, evalCyc, cpCyc0, l3_syms. cbn [cyc_q cyc_h cyc_l cyc_r].
  rewrite hRem, encWord_app_Str_app, ds22_syms_cert.
  reflexivity.
Qed.

Definition tm_fast (q : Q) (h : Sym) : option (Sym * dir * Q) :=
  match q, h with
  | A, S0 => Some (S1, R, B)
  | A, S1 => Some (S1, R, E)
  | B, S0 => Some (S1, L, C)
  | B, S1 => Some (S1, R, C)
  | C, S0 => Some (S0, R, F)
  | C, S1 => Some (S1, L, D)
  | D, S0 => Some (S1, L, E)
  | D, S1 => Some (S0, L, B)
  | E, S0 => Some (S1, L, B)
  | E, S1 => Some (S0, R, A)
  | F, S0 => None
  | F, S1 => Some (S1, R, A)
  end.

Lemma tm_fast_eq (q : Q) (h : Sym) : tm_fast q h = tm (q, h).
Proof. destruct q, h; reflexivity. Qed.

Definition stepCyc (s : CycState) : option CycState :=
  match tm_fast (cyc_q s) (cyc_h s) with
  | None => None
  | Some (w, R, q') =>
    match cyc_r s with
    | [] => None
    | h' :: r' => Some (mkCyc q' h' (w :: cyc_l s) r')
    end
  | Some (w, L, q') =>
    match cyc_l s with
    | [] => Some (mkCyc q' S0 [] (w :: cyc_r s))
    | h' :: l' => Some (mkCyc q' h' l' (w :: cyc_r s))
    end
  end.

Definition stepCycOpt (os : option CycState) : option CycState :=
  match os with None => None | Some s => stepCyc s end.

Lemma stepCyc_sound (s s' : CycState) (tail : side) :
  stepCyc s = Some s' -> evalCyc tail s -[ tm ]-> evalCyc tail s'.
Proof.
  destruct s as [q h l r]; unfold stepCyc, evalCyc; cbn [cyc_q cyc_h cyc_l cyc_r].
  destruct (tm_fast q h) as [[[w d] q'] |] eqn:htm; [| discriminate].
  rewrite tm_fast_eq in htm.
  destruct d.
  - destruct l as [| h' l']; intro H; injection H as <-; cbn [cyc_q cyc_h cyc_l cyc_r Str_app].
    + pose proof (@step_left tm q q' h w 0inf (Str_app r tail) htm) as hs.
      rewrite move_left_const in hs. exact hs.
    + exact (@step_left tm q q' h w (h' >> Str_app l' 0inf) (Str_app r tail) htm).
  - destruct r as [| h' r']; [discriminate |].
    intro H; injection H as <-; cbn [cyc_q cyc_h cyc_l cyc_r Str_app].
    exact (@step_right tm q q' h w (Str_app l 0inf) (h' >> Str_app r' tail) htm).
Qed.

Lemma iter_pos_cyc_sound (p : positive) :
  forall s s' tail,
    iter_pos p stepCycOpt (Some s) = Some s' ->
    evalCyc tail s -[ tm ]->+ evalCyc tail s'.
Proof.
  induction p as [q ih | q ih |]; intros s s' tail h; cbn [iter_pos] in h.
  - destruct (iter_pos q stepCycOpt (Some s)) as [s1 |] eqn:h1;
      [| rewrite (iter_pos_none stepCycOpt eq_refl q) in h; discriminate].
    destruct (iter_pos q stepCycOpt (Some s1)) as [s2 |] eqn:h2; [| discriminate].
    exact (ptrans (ptrans (ih s s1 tail h1) (ih s1 s2 tail h2))
                  (progress_base (stepCyc_sound s2 s' tail h))).
  - destruct (iter_pos q stepCycOpt (Some s)) as [s1 |] eqn:h1;
      [| rewrite (iter_pos_none stepCycOpt eq_refl q) in h; discriminate].
    exact (ptrans (ih s s1 tail h1) (ih s1 s' tail h)).
  - exact (progress_base (stepCyc_sound s s' tail h)).
Qed.

Definition sym_eqb (x y : Sym) : bool :=
  match x, y with S0, S0 | S1, S1 => true | _, _ => false end.

Definition q_eqb (x y : Q) : bool :=
  match x, y with
  | A, A | B, B | C, C | D, D | E, E | F, F => true
  | _, _ => false
  end.

Fixpoint list_sym_eqb (xs ys : list Sym) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => sym_eqb x y && list_sym_eqb xs' ys'
  | _, _ => false
  end.

Definition cyc_eqb (x y : CycState) : bool :=
  q_eqb (cyc_q x) (cyc_q y) && sym_eqb (cyc_h x) (cyc_h y) &&
  list_sym_eqb (cyc_l x) (cyc_l y) && list_sym_eqb (cyc_r x) (cyc_r y).

Lemma list_sym_eqb_eq (xs : list Sym) :
  forall ys, list_sym_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [| x xs ih]; intros [| y ys] h; cbn [list_sym_eqb] in h;
    try reflexivity; try discriminate.
  apply andb_true_iff in h. destruct h as [hxy htl].
  destruct x, y; try discriminate.
  - f_equal. exact (ih ys htl).
  - f_equal. exact (ih ys htl).
Qed.

Lemma cyc_eqb_eq (x y : CycState) : cyc_eqb x y = true -> x = y.
Proof.
  destruct x as [qx hx lx rx], y as [qy hy ly ry].
  unfold cyc_eqb; cbn [cyc_q cyc_h cyc_l cyc_r].
  repeat rewrite andb_true_iff. intros [[[hq hh] hl] hr].
  apply list_sym_eqb_eq in hl. apply list_sym_eqb_eq in hr. subst ly ry.
  destruct qx, qy; try discriminate; destruct hx, hy; try discriminate; reflexivity.
Qed.

Definition check_cyc (n : positive) : bool :=
  match iter_pos n stepCycOpt (Some cpCyc0) with
  | Some s => cyc_eqb s cpCycEnd
  | None => false
  end.

Lemma cyc_25928_ok : check_cyc 25928%positive = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma cyc_step_plus_of (n : positive) (hok : check_cyc n = true) (tail : side) :
  evalCyc tail cpCyc0 -[ tm ]->+ evalCyc (Str_app w150_syms tail) cpCyc0.
Proof.
  unfold check_cyc in hok.
  destruct (iter_pos n stepCycOpt (Some cpCyc0)) as [send |] eqn:hrun;
    [| discriminate].
  apply cyc_eqb_eq in hok. subst send.
  pose proof (iter_pos_cyc_sound n cpCyc0 cpCycEnd tail hrun) as hplus.
  unfold evalCyc, cpCycEnd, cpCyc0 in hplus |- *. cbn [cyc_q cyc_h cyc_l cyc_r] in hplus |- *.
  rewrite Str_app_assoc in hplus. exact hplus.
Qed.

Lemma cyc_step_plus (tail : side) :
  evalCyc tail cpCyc0 -[ tm ]->+ evalCyc (Str_app w150_syms tail) cpCyc0.
Proof. exact (cyc_step_plus_of 25928%positive cyc_25928_ok tail). Qed.

Lemma cfgCycle_safe (n : nat) :
  forall tail : side, Safe n (evalCyc tail cpCyc0).
Proof.
  induction n as [n ih] using strong_induction.
  intro tail.
  exact (Safe_of_stepPlus (cyc_step_plus tail)
           (fun n' hlt => ih n' hlt (Str_app w150_syms tail))).
Qed.

(* ========================================================================== *)
(* Section 9: 666,924-Step Orbit Certificate & Main Non-Halting Theorem       *)
(* ========================================================================== *)

Definition check_orbit_and_entry (n : positive) : bool :=
  match iter_pos n stepSlimOpt (Some ck_0) with
  | Some s => checkCycleEntry22 s
  | None => false
  end.

Lemma orbit_and_entry_ok : check_orbit_and_entry 666924%positive = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma nonhalt_of_orbit (n : positive) (hok : check_orbit_and_entry n = true) :
  ~ halts tm c0.
Proof.
  unfold check_orbit_and_entry in hok.
  destruct (iter_pos n stepSlimOpt (Some ck_0)) as [send |] eqn:horb;
    [| discriminate].
  destruct (iter_pos_slim_sound n ck_0 send wf_ck_0 horb) as [hwf_end hstar].
  destruct (checkCycleEntry22_sound hwf_end hok) as [tail heq].
  apply (nonhalt_of_forall_safe (evalCyc tail cpCyc0)).
  - rewrite <- heq. exact (s_trans (p_to_s init_reaches_ck0) hstar).
  - intro k. exact (cfgCycle_safe k tail).
Qed.

Theorem nonhalt_internal : ~ halts tm c0.
Proof. exact (nonhalt_of_orbit 666924%positive orbit_and_entry_ok). Qed.

End Internal.

Theorem nonhalt : ~ halts tm c0.
Proof.
  exact Internal.nonhalt_internal.
Qed.
