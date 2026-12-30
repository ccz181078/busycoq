(** * 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- halts, given log_φ 2 to 408,503,142 bits and one evaluation.
    golden_log.py writes the files for both, up to [halt3 : halts (machine M3) c0].  They are too large for the
    repository; Coq 8.20.1 with native_compute has accepted all of them (about 16 hours on one core, 13 GB). *)
From BusyCoq Require Import BigUint FibBig FibStack3 FibStack3Hard FibStack3Laws GoldenLog FibStack3Read FibStack3Log
  FibStack3Run FibStack3Exact FibStack3Events FibStack3Third FibStack3Stage2.
From BusyCoq Require Import Individual62.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Ltac Zify.zify_post_hook ::= idtac.

Lemma rules : Rules Dead.
Proof.
  constructor.
  - intros s t H (u & H' & E). exists u. split; [exact (Rounds_trans _ _ _ H H')|exact E].
  - intros s H. exists s. split; [constructor|now left].
  - intros m a n r N -> H. eexists. split; [constructor|right; now apply eh_b].
  - intros m a n r N -> H. do 2 eexists. eapply rs_step; [apply r_hard, h_wlow, H|]. rewrite (Nat.add_1_r n).
    constructor.
  - intros m a n r N -> H H'. do 2 eexists. eapply rs_step; [apply r_hard, h_wnest; assumption|].
    rewrite (Nat.add_1_r n). constructor.
  - intros m a n r N -> H. eexists. split; [constructor|right; apply eh_a; lia].
Qed.
Lemma haltD' : Dead (first M3) -> halts tm (D;; 0inf {{0}} 0inf)%sym.
Proof. intro H; refine (halts_evstep _ _ _ (dead_halts _ _ H) _); [split; [solve_pos|lia]|unfold cfg, first;
  enter D 15000%N]. Qed.
Lemma dead3 : Dead (first M3) -> halts (machine M3) c0.
Proof. mirror (fun q => match q with A => C | B => D | C => E | D => A | E => B | F => F end) haltD'. Qed.

(* l2: log_φ 2 to q bits; the exact run, the first reading, the moves and the last blocks *)
Definition check3 mu n lims i1 i3 P E pr nr nm KP P' E' pr' q l2 : bool :=
  match xrun n lims x4 with None => false | Some x => match stage1 mu i1 i3 P E pr nr nm x with None => false
  | Some y => stage2 mu P' E' KP q pr' l2 y end end.
Open Scope Z_scope.
Theorem check3_ok mu n lims i1 i3 P E pr nr nm KP P' E' pr' q l2 : (forall x y, val (mu x y) = val x * val y) ->
  0 <= E' <= P' -> P' <= q -> 0 <= val l2 -> Lw q #2 (val l2) -> Uw q #2 (val l2 + 1) ->
  check3 mu n lims i1 i3 P E pr nr nm KP P' E' pr' q l2 = true -> halts (machine M3) c0.
Proof.
  intros M HE HP H0 L U K. apply dead3. unfold check3 in K. destruct (xrun _ _ _) as [x|] eqn:X; [|discriminate].
  destruct (stage1 _ _ _ _ _ _ _ _ _) as [y|] eqn:Y; [|discriminate].
  apply (xrun_ok _ _ _ _ _ x4_ok) in X. destruct (stage1_ok mu M _ _ _ _ _ _ _ _ _ _ X Y) as (w & N & O).
  exact (stage2_ok mu M P' E' KP q pr' l2 HE HP H0 L U Dead rules y _ w N O K).
Qed.
Print Assumptions check3_ok.

(* the same with l2 as the words of [Dl], from the logarithm *)
Theorem check3_ok' mu n lims i1 i3 P E pr nr nm KP P' E' pr' q l : (forall x y, val (mu x y) = val x * val y) ->
  (0 <=? E') && (E' <=? P') && (P' <=? q) = true -> Lw q #2 (BigUint.toZ l) /\ Uw q #2 (BigUint.toZ l + 1) ->
  check3 mu n lims i1 i3 P E pr nr nm KP P' E' pr' q (Bp l) = true -> halts (machine M3) c0.
Proof.
  intros M H [L U] K. repeat (apply andb_true_iff in H as [H ?]). rewrite !Z.leb_le in *.
  apply (check3_ok mu n lims i1 i3 P E pr nr nm KP P' E' pr' q (Bp l)); try assumption; [lia|exact (BigUint.toZ_ge0 l)].
Qed.
