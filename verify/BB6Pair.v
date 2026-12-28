(* BB6 #81504 and #92364. Each parallel segment proves a transfer from
   a bounded prefix with arbitrary continuation, for both blank starts. *)
From BusyCoq Require Import Individual62 BB6PairEngine
  BB6PairTrace01 BB6PairTrace02 BB6PairTrace03 BB6PairTrace04
  BB6PairTrace05 BB6PairTrace06 BB6PairTrace07 BB6PairTrace08
  BB6PairTrace09 BB6PairTrace10 BB6PairTrace11 BB6PairTrace12
  BB6PairTrace13 BB6PairTrace14 BB6PairTrace15 BB6PairTrace16.
From Coq Require Import String List Lia PeanoNat.
Import Visits.
Close Scope sym.
Local Open Scope nat_scope.
Local Opaque table credit initial key w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15.

Module PairCertificate.
Definition safe w n := forall c, region w n c -> ~halts tm c.

Lemma align (boot:bool) x t n :
 exists j, visit (join x t) n -[tm]->*
   visit (join (if boot then strip x else x) t) (n+j).
Proof.
 destruct boot; [apply strip_ok|].
 exists 0. rewrite Nat.add_0_r. apply evstep_refl.
Qed.

Lemma transfer f w n boot v : sound f ->
 accepts boot v (f w n) = true -> safe v credit -> safe w n.
Proof.
 intros F. destruct (f w n) as [u m|] eqn:E; [|discriminate].
 cbn [accepts]. destruct (Nat.leb credit m) eqn:G; [|discriminate].
 destruct (list_eq_dec _ _ _) as [J|]; [|discriminate].
 intros _ H c R. destruct (F _ _ _ _ E c R) as (d&(t&k&->)&P).
 eapply multistep_nonhalt; [apply progress_evstep; exact P|].
 unfold home. rewrite <- flat.
 destruct (align boot (flatten u) t (m+k)) as (j&Q).
 eapply multistep_nonhalt; [exact Q|]. apply H.
 exists (join (skipn (List.length (flatten v))
   (if boot then strip (flatten u) else flatten u)) t),(m-credit+k+j).
 unfold home. rewrite <-flat.
 pose proof (firstn_skipn (List.length (flatten v))
   (if boot then strip (flatten u) else flatten u)) as eq.
 apply Nat.leb_le in G. rewrite <- join_app.
 destruct boot; rewrite J in eq; rewrite eq; f_equal; lia.
Qed.

Lemma next j w v : accepts false v (section j w credit) = true ->
 safe v credit -> safe w credit.
Proof. apply transfer. apply replay_ok,audited. Qed.

Lemma boot_ok : accepts true w0 (play table 998 initial 1) = true.
Proof. native_check_eq. Qed.

Lemma last : safe w15 credit.
Proof.
 intros c R.
 assert (f : sound (section 4991)) by (apply replay_ok,audited).
 destruct (lifts _ _ _ f segment16 c R)
   as (d&H&P).
 eapply multistep_nonhalt; [apply progress_evstep; exact P|now apply forever].
Qed.

Theorem start : safe initial 1.
Proof.
 apply (transfer _ initial 1 true w0 (play_ok table 998 audited) boot_ok).
 apply (next _ _ _ segment01). apply (next _ _ _ segment02). apply (next _ _ _ segment03).
 apply (next _ _ _ segment04). apply (next _ _ _ segment05). apply (next _ _ _ segment06).
 apply (next _ _ _ segment07). apply (next _ _ _ segment08). apply (next _ _ _ segment09).
 apply (next _ _ _ segment10). apply (next _ _ _ segment11). apply (next _ _ _ segment12).
 apply (next _ _ _ segment13). apply (next _ _ _ segment14). apply (next _ _ _ segment15).
 exact last.
Qed.
End PairCertificate.

Module M81504.
Definition tm := Eval compute in (TM_from_str "1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD").
Theorem nonhalt : ~halts tm c0.
Proof. eapply multistep_nonhalt; [exact seedA|exact (PairCertificate.start _ (setup 1))]. Qed.
End M81504.

Module M92364.
Definition tm := Eval compute in (TM_from_str "1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB").
Theorem nonhalt : ~halts tm c0.
Proof.
 intro h. apply flip_halts in h.
 pose proof (perm_halts _ _ _ A tape0 mirror h) as hc.
 exact (multistep_nonhalt _ _ _ seedC (PairCertificate.start _ (setup 0)) hc).
Qed.
End M92364.
