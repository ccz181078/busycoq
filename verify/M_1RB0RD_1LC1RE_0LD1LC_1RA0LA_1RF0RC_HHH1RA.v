(** A return calculus for a gap queue.
    AI assistance: this proof sketch, the scripts and the checks were produced with the help of GPT-6 Astra (OpenAI). *)
From BusyCoq Require Import Individual62.
Require Import String List Arith Lia.
Import ListNotations.
Local Open Scope list.
Local Open Scope sym.
Local Open Scope nat_scope.

Definition tm := Eval compute in
  (TM_from_str "1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Definition word := list nat.
Fixpoint run (n:nat) (r:side) : side :=
  match n with O => r | S k => S1 >> run k r end.
Fixpoint lefts (w:word) : side :=
  match w with [] => 0inf | a::x => run a (S0 >> lefts x) end.
Fixpoint add1 (n:nat) (x:word) : word :=
  match n with O => x | S k => 1::add1 k x end.
Definition pair1 (x:word) := 1::1::x.
Definition digit n r := run n (S0 >> r).
Definition scan (l r:side) := l {{A}}> S0 >> r.
Definition back (l r:side) := l <{{C}} r.
Definition norm x r := back (S0 >> lefts x) r.
Definition entry x n r := norm x (digit n r).
Definition turn x n r := scan (lefts x) (digit n r).

Lemma run_add i j r : run i (run j r) = run (i+j) r.
Proof. induction i; cbn; [reflexivity|now f_equal]. Qed.
Lemma add1_add i j x : add1 i (add1 j x) = add1 (i+j) x.
Proof. induction i; cbn; [reflexivity|now f_equal]. Qed.

Lemma pull n l r :
  back (run n l) r -->* back l (run n r).
Proof.
  induction n as [|n IH] in r |- *.
  - apply evstep_refl.
  - eapply evstep_trans with (c':=back (run n l) (S1 >> r)).
    + cbn [run]. execute.
    + specialize (IH (run 1 r)). rewrite run_add in IH.
      rewrite Nat.add_1_r in IH. exact IH.
Qed.
Lemma put b t r :
  norm (1::b::t) r -->+ norm t (digit (b+2) r).
Proof.
  eapply progress_evstep_trans with
    (c':=back (run b (S0 >> lefts t)) (run 2 (S0 >> r))).
  - cbn [norm lefts run]. execute.
  - unfold norm, digit. rewrite <- run_add. apply pull.
Qed.
Lemma zero_ret b t r :
  norm (0::b::t) r -->+ scan (lefts (S b::t)) r.
Proof. cbn [norm lefts run]. execute. Qed.
Lemma high_ret a t r :
  norm (S (S a)::t) r -->+ scan (lefts (1::a::t)) r.
Proof. cbn [norm lefts run]. execute. Qed.
Lemma nil_ret r :
  norm [] r -->+ scan (lefts [1]) r.
Proof. cbn [norm lefts run]. execute. Qed.
Lemma single_ret r :
  norm [1] r -->+ scan (lefts [4]) r.
Proof. cbn [norm lefts run]. execute. Qed.
Lemma lone_zero_ret r :
  norm [0] r -->+ scan (lefts [1]) r.
Proof. cbn [norm lefts run]. execute. Qed.

Lemma shift k x n r :
  turn x (2*k+S n) r -->* turn (add1 k x) (S n) r.
Proof.
  induction k as [|k IH] in x |- *.
  - apply evstep_refl.
  - replace (2*S k+S n) with (S (S (2*k+S n))) by lia.
    eapply evstep_trans with (c':=turn (1::x) (2*k+S n) r).
    + replace (2*k+S n) with (S (2*k+n)) by lia.
      unfold turn,digit. cbn [run lefts]. execute.
    + specialize (IH (add1 1 x)). rewrite add1_add, Nat.add_1_r in IH. exact IH.
Qed.
Lemma even2 a x r :
  turn (a::x) 2 r -->+ scan (lefts ((3+a)::x)) r.
Proof. unfold turn,digit. cbn [run lefts]. execute. Qed.
Lemma even_many k x r :
  turn x (2*k+4) r -->+ scan (lefts (4::add1 k x)) r.
Proof.
  replace (2*k+4) with (2*(S k)+2) by lia.
  eapply evstep_progress_trans. apply shift. cbn [add1]. apply even2.
Qed.

Lemma odd3 x g r :
  turn x 3 (digit (3+g) r) -->+ entry x (3+g+4) r.
Proof.
  replace (3+g+4) with (7+g) by lia.
  unfold turn, entry, digit. cbn [run]. execute.
Qed.
Lemma skip3 x r :
  turn x 3 (digit 2 (S1 >> S1 >> r)) -->+
  scan (lefts (1::3::x)) (S1 >> S1 >> S1 >> r).
Proof. unfold turn,digit. cbn [run lefts]. execute. Qed.
Definition live g (r:side) := 3 <= g \/ (g=2 /\ exists s, r=S1 >> S1 >> s).
Definition next x g r :=
  match g with
  | 2 => scan (lefts (1::3::x)) (S1 >> r)
  | _ => entry x (g+4) r
  end.
Lemma odd_many k x g r :
  live g r ->
  turn x (2*k+3) (digit g r) -->+ next (add1 k x) g r.
Proof.
  intro Hv. eapply evstep_progress_trans. apply shift.
  destruct Hv as [H|[-> [s ->]]].
  - replace g with (3+(g-3)) by lia. apply odd3.
  - apply skip3.
Qed.
Lemma singleton k x :
  turn x (2*k+6) 0inf -->+ entry (1::add1 k x) 6 0inf.
Proof.
  eapply evstep_progress_trans. apply shift.
  unfold turn, entry, digit, norm. cbn [run lefts]. execute.
Qed.
Lemma begin_run : c0 -->+ turn [1] 6 0inf.
Proof. unfold turn, digit. cbn [run lefts]. execute. Qed.

(** First contact and the full return. The final index counts derivation nodes. *)
Inductive answer :=
| ready (a:nat) (x:word)
| again (x:word)
| jump (x:word).

Inductive hit : word -> answer -> nat -> Prop :=
| h_nil : hit [] (ready 1 []) 1
| h_zero : hit [0] (ready 1 []) 1
| h_one : hit [1] (ready 4 []) 1
| h_low b t : hit (0::b::t) (ready (S b) t) 1
| h_high a t : hit (S (S a)::t) (ready 1 (a::t)) 1
| h_add a t x k :
    hit t (ready a x) k -> hit (1::0::t) (ready (3+a) x) (S k)
| h_jump t v k :
    hit t (again v) k -> hit (1::0::t) (jump v) (S k)
| h_resume t v k :
    hit t (jump v) k -> hit (1::0::t) (again (1::3::v)) (S k)
| h_even b t p v k d :
    1 <= b -> b+p=2*d+2 -> ret t p v k ->
    hit (1::b::t) (ready 4 (add1 d v)) (S k)
| h_odd b t p v k d :
    1 <= b -> b+p=2*d+1 -> ret t p v k ->
    hit (1::b::t) (again (add1 d v)) (S k)
with ret : word -> nat -> word -> nat -> Prop :=
| r_done x a t k :
    hit x (ready a t) k -> ret x 0 (a::t) (S k)
| r_jump x v k :
    hit x (jump v) k -> ret x 1 (1::3::v) (S k)
| r_more x v p w k j :
    hit x (again v) k -> ret v p w j -> ret x p (pair1 w) (S (k+j)).

Definition finish (h:answer) g r :=
  match h with
  | ready a t => turn (a::t) g r
  | again v => next v g r
  | jump v => turn (1::3::v) (S g) r
  end.
Definition returns x g r n :=
  exists k p m u j, ret x p (add1 (2*m) u) k /\ j<n /\
    halts_in tm (turn u (g+p+4*m) r) j.
Definition contacts x g r n :=
  exists k h j, hit x h k /\ j<n /\ halts_in tm (finish h g r) j.

Lemma cost c c' n :
  halts_in tm c n -> c -->+ c' -> exists j, j<n /\ halts_in tm c' j.
Proof.
  intros H Hrun. apply progress_multistep in Hrun. destruct Hrun as [i Hi].
  assert (Hle : S i <= n) by (eapply within_halt; [exact H|exact Hi]).
  exists (n-S i). split; [lia|eapply preceeds_halt; eassumption].
Qed.

Lemma inner_digits b g t r n :
  live g r -> 1<=b ->
  returns t (b+2) (digit g r) n -> contacts (1::b::t) g r n.
Proof.
  intros Hg Hb [k [p [m [u [j [H [Hlt Hj]]]]]]].
  destruct (Nat.Even_or_Odd (b+p)) as [[d Hd]|[d Hd]].
  - destruct d as [|d]; [lia|].
    replace (b+2+p+4*m) with (2*(d+2*m)+4) in Hj by lia.
    destruct (cost _ _ _ Hj (even_many _ _ _)) as [i [Hi He]].
    exists (S k), (ready 4 (add1 d (add1 (2*m) u))), i.
    split; [eapply h_even; [exact Hb| |exact H]; lia|].
    rewrite add1_add. split; [lia|exact He].
  - replace (b+2+p+4*m) with (2*(d+2*m)+3) in Hj by lia.
    destruct (cost _ _ _ Hj (odd_many _ _ _ _ Hg)) as [i [Hi He]].
    exists (S k), (again (add1 d (add1 (2*m) u))), i.
    split; [eapply h_odd; [exact Hb| |exact H]; lia|].
    rewrite add1_add. split; [lia|exact He].
Qed.

Lemma inner_zero t g r n :
  live g r -> contacts t 2 (digit g r) n -> contacts (1::0::t) g r n.
Proof.
  intros Hg [k [h [j [H [Hlt Hj]]]]].
  destruct h as [a x|v|v].
  - destruct (cost _ _ _ Hj (even2 a x (digit g r))) as [i [Hi He]].
    exists (S k), (ready (3+a) x), i.
    split; [apply h_add; exact H|]. split; [lia|exact He].
  - exists (S k), (jump v), j. split; [apply h_jump; exact H|].
    split; assumption.
  - destruct (cost _ _ _ Hj (odd_many 0 (1::3::v) g r Hg)) as [i [Hi He]].
    exists (S k), (again (1::3::v)), i.
    split; [apply h_resume; exact H|]. split; [lia|exact He].
Qed.

Definition ask n :=
  forall x g r, live g r -> halts_in tm (entry x g r) n -> contacts x g r n.
Definition collect n :=
  forall x g r, 3<=g -> halts_in tm (entry x g r) n -> returns x g r n.

Lemma ask_step n : (forall j, j<n -> ask j /\ collect j) -> ask n.
Proof.
  intros IH x g r Hg H.
  destruct x as [|[|[|a]] x].
  - destruct (cost _ _ _ H (nil_ret _)) as [j Hj].
    exists 1,(ready 1 []),j. split; [apply h_nil|exact Hj].
  - destruct x as [|b t].
    + destruct (cost _ _ _ H (lone_zero_ret _)) as [j Hj].
      exists 1,(ready 1 []),j. split; [apply h_zero|exact Hj].
    + destruct (cost _ _ _ H (zero_ret b t _)) as [j Hj].
      exists 1,(ready (S b) t),j. split; [apply h_low|exact Hj].
  - destruct x as [|b t].
    + destruct (cost _ _ _ H (single_ret _)) as [j Hj].
      exists 1,(ready 4 []),j. split; [apply h_one|exact Hj].
    + destruct (cost _ _ _ H (put b t _)) as [j [Hj He]].
      destruct (IH j Hj) as [A0 C0].
      assert (Hc : contacts (1::b::t) g r j).
      { destruct b as [|b].
        - apply inner_zero; [exact Hg|].
          apply A0; [|exact He]. right. split; [reflexivity|].
          destruct Hg as [Hge|[Hge _]]; destruct g as [|[|g]]; try lia.
          all: eexists; reflexivity.
        - apply inner_digits; [exact Hg|lia|].
          apply C0; [lia|exact He]. }
      destruct Hc as [k [h [i [Hhit [Hi Hh]]]]].
      exists k,h,i. split; [exact Hhit|]. split; [lia|exact Hh].
  - destruct (cost _ _ _ H (high_ret a x _)) as [j Hj].
    exists 1,(ready 1 (a::x)),j. split; [apply h_high|exact Hj].
Qed.

Lemma collect_step n : ask n -> (forall j, j<n -> collect j) -> collect n.
Proof.
  intros A0 IH x g r Hg H.
  destruct (A0 x g r (or_introl Hg) H) as [k [h [j [Hh [Hj He]]]]].
  destruct h as [a t|v|v].
  - exists (S k),0,0,(a::t),j. split; [apply r_done; exact Hh|].
    replace (g+0+4*0) with g by lia. split; assumption.
  - change (halts_in tm (next v g r) j) in He.
    assert (Hn : next v g r = entry v (g+4) r).
    { destruct g as [|[|[|g]]]; try lia. reflexivity. }
    rewrite Hn in He.
    destruct (IH j Hj v (g+4) r ltac:(lia) He)
      as [i [p [m [u [l [Hr [Hl Ht]]]]]]].
    exists (S (k+i)),p,(S m),u,l.
    replace (2*S m) with (S (S (2*m))) by lia.
    split; [exact (r_more _ _ _ _ _ _ Hh Hr)|].
    replace (g+p+4*S m) with (g+4+p+4*m) by lia. split; [lia|exact Ht].
  - exists (S k),1,0,(1::3::v),j. split; [apply r_jump; exact Hh|].
    replace (g+1+4*0) with (S g) by lia. split; assumption.
Qed.

Lemma finite_returns n : ask n /\ collect n.
Proof.
  induction n as [n IH] using strong_induction.
  pose proof (ask_step n IH) as Ha. split; [exact Ha|].
  apply collect_step; [exact Ha|]. intros j Hj. exact (proj2 (IH j Hj)).
Qed.

Inductive reached : word -> Prop :=
| initial : reached [1]
| further w v k : reached w -> ret (1::w) 0 v k -> reached v.

Lemma ret_bit x p w k : ret x p w k -> p=0 \/ p=1.
Proof. intro H. induction H; auto. Qed.
Definition loss := exists w v k, reached w /\ ret (1::w) 1 v k.
Lemma to_loss n :
  forall m x, reached (add1 (2*m) x) ->
  halts_in tm (turn x (2*(2*m)+6) 0inf) n -> loss.
Proof.
  induction n as [n IH] using strong_induction. intros m x Hw H.
  destruct (cost _ _ _ H (singleton (2*m) x)) as [j [Hj He]].
  destruct (proj2 (finite_returns j) _ 6 0inf ltac:(lia) He)
    as [i [p [a [u [l [Hr [Hl Ht]]]]]]].
  destruct (ret_bit _ _ _ _ Hr) as [-> | ->].
  - replace (6+0+4*a) with (2*(2*a)+6) in Ht by lia.
    eapply (IH l ltac:(lia) a u); [eapply further; eassumption|exact Ht].
  - exists (add1 (2*m) x),(add1 (2*a) u),i. split; assumption.
Qed.
Lemma blank_loss : halts tm c0 -> loss.
Proof.
  intros [n H]. destruct (cost _ _ _ H begin_run) as [j [_ Hj]].
  exact (to_loss j 0 [1] initial Hj).
Qed.
Print Assumptions blank_loss.

(** The context of a call determines whether its first turn was a skip. *)
Inductive visit : word -> Prop :=
| v_start w : reached w -> visit (1::w)
| v_next x v k : visit x -> hit x (again v) k -> visit v.

Definition positive (x:word) := exists a t, x=S a::t.
Definition good (x:word) :=
  exists a t, x=a::t /\ (a=1 \/ a=4 \/ a=5 \/ 6<=a).
Definition small b := b=1 \/ b=2.

Lemma pos1 x : positive (1::x).
Proof. exists 0,x. reflexivity. Qed.
Lemma good1 x : good (1::x).
Proof. exists 1,x. auto. Qed.

Lemma ready_pos x a t k : hit x (ready a t) k -> 1<=a.
Proof.
  intro H. inversion H; subst; lia.
Qed.
Lemma ret_pos x p w k : ret x p w k -> positive w.
Proof.
  intro H. inversion H; subst; try apply pos1.
  match goal with G:hit _ (ready ?a _) _ |- _ =>
    pose proof (ready_pos _ _ _ _ G); destruct a; [lia|eexists; eexists; reflexivity] end.
Qed.
Lemma again_pos x v k : hit x (again v) k -> positive v.
Proof.
  intro H. inversion H; subst; try apply pos1.
  destruct d; [eapply ret_pos; eassumption|apply pos1].
Qed.

Lemma classic_small b : small b \/ ~ small b.
Proof.
  unfold small. destruct (Nat.eq_dec b 1), (Nat.eq_dec b 2), (Nat.eq_dec b 4); tauto.
Qed.

Lemma safe_heads x y k :
  ret x 0 y k ->
  good y \/ (exists b t, small b /\ x=0::b::t).
Proof.
  intro H. inversion H; subst; [|left; apply good1].
  match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst end;
    try solve [left; apply good1|left; eexists; eexists; split; [reflexivity|lia]].
  - destruct (classic_small b) as [Hsm|Hsm].
    + right. eexists; eexists; split; [exact Hsm|reflexivity].
    + unfold small in Hsm. left. eexists; eexists; split; [reflexivity|lia].
  - match goal with G:hit _ (ready _ _) _ |- _ =>
      pose proof (ready_pos _ _ _ _ G) as Hpos end.
    left. eexists; eexists; split; [reflexivity|lia].
Qed.

Lemma flagged_head x y k : ret x 1 y k -> exists t, y=1::t.
Proof. intro H. inversion H; subst; eexists; reflexivity. Qed.
Lemma flag_input x y k : ret x 1 y k -> exists t, x=1::t.
Proof.
  intro H. inversion H; subst;
    match goal with G:hit _ _ _ |- _ => inversion G; subst; eauto end.
Qed.

Lemma pair_flag x y n :
  visit (pair1 x) -> ret (pair1 x) 1 y n ->
  exists u w i j, ret x 0 u i /\
      ret u 1 w j /\ visit u /\ i+j<n.
Proof.
  intros Hv H. unfold pair1 in Hv,H.
  inversion H; subst.
  - match goal with G:hit _ (jump _) _ |- _ => inversion G end.
  - match goal with G:hit _ (again _) _ |- _ =>
      pose proof (v_next _ _ _ Hv G) as Hv'; inversion G; subst end.
    match goal with G:ret x ?p _ _ |- _ =>
      pose proof (ret_bit _ _ _ _ G); assert (p=0) by lia; subst p end.
    assert (d=0) by lia. subst d. cbn [add1] in *.
    do 4 eexists. repeat split; try eassumption; lia.
Qed.

Lemma flag_odd b t y n :
  1<=b -> visit (1::b::t) -> ret (1::b::t) 1 y n ->
  exists p u d w i j, b+p=2*d+1 /\ (p=0 \/ p=1) /\ ret t p u i /\
    ret (add1 d u) 1 w j /\ visit (add1 d u) /\ j<n.
Proof.
  intros Hb Hv H. inversion H; subst.
  - match goal with G:hit _ (jump _) _ |- _ => inversion G; subst; lia end.
  - match goal with G:hit _ (again _) _ |- _ =>
      pose proof (v_next _ _ _ Hv G) as Hv'; inversion G; subst; try lia end.
    match goal with G:ret t ?p ?u ?i, K:ret (add1 ?d ?u) 1 ?w ?j |- _ =>
      exists p,u,d,w,i,j; pose proof (ret_bit _ _ _ _ G); repeat split; try assumption; lia end.
Qed.

Lemma high_out a t y i : ret (S (S a)::t) 0 y i -> y=1::a::t.
Proof.
  intro H. inversion H; subst;
    match goal with G:hit _ _ _ |- _ => inversion G; subst; reflexivity end.
Qed.

Lemma from_one t u i : ret (1::t) 0 u i ->
  (exists s, u=1::s) -> (exists w, u=pair1 w /\ good w).
Proof.
  intro H. inversion H; subst; intros [s Es].
  - match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst; discriminate end.
  - match goal with G:hit _ (again _) _, K:ret _ 0 _ _ |- _ =>
      destruct (again_pos _ _ _ G) as [a [t' E0]];
      destruct (safe_heads _ _ _ K) as [Hg|[b [u' [_ He]]]] end.
    + eexists. split; [reflexivity|exact Hg].
    + congruence.
Qed.

Lemma flagged_shape x y n : ret x 1 y n ->
  exists t, y=1::3::t \/ y=1::1::1::t.
Proof.
  intro H. inversion H; subst.
  - eexists. left. reflexivity.
  - match goal with G:ret _ 1 _ _ |- _ =>
      destruct (flagged_head _ _ _ G) as [r Hr]; subst end.
    eexists. right. reflexivity.
Qed.

Lemma safe_positive x u k :
  positive x -> ret x 0 u k -> good u.
Proof.
  intros [a [t ->]] H.
  destruct (safe_heads _ _ _ H) as [Hg|[b [v [_ He]]]];
    [assumption|discriminate].
Qed.
Lemma good_positive x : good x -> positive x.
Proof.
  intros [a [t [-> Ha]]]. destruct a; [lia|]. now exists a,t.
Qed.

Definition ten_free x := forall t, x<>1::0::t.
Definition regular x := good x /\ ten_free x.
Definition level x := regular x /\ (forall t, x=pair1 t -> good t).

Lemma flag_regular x y k : ret x 1 y k -> regular y.
Proof.
  intro H. destruct (flagged_shape _ _ _ H) as [t [-> | ->]];
    split; [apply good1|intros s E; discriminate|apply good1|intros s E; discriminate].
Qed.
Lemma ret_good x p y k : positive x -> ret x p y k -> good y.
Proof.
  intros Hx H. destruct (ret_bit _ _ _ _ H) as [-> | ->].
  - exact (safe_positive _ _ _ Hx H).
  - exact (proj1 (flag_regular _ _ _ H)).
Qed.
Lemma level_out x p y k : good x -> ret x p y k -> level y.
Proof.
  intros Hg H. split.
  - split; [eapply ret_good; [apply good_positive; exact Hg|exact H]|].
    intros t He. subst y. inversion H; subst.
    match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst; try lia end;
      destruct Hg as [a1 [t1 [Hq Hd]]]; inversion Hq; subst; lia.
  - intros t E0. subst y. unfold pair1 in H. inversion H; subst.
    + match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst; try lia end;
        destruct Hg as [a1 [t1 [Hq Hd]]]; inversion Hq; subst; lia.
    + eapply ret_good; [eapply again_pos; eassumption|eassumption].
Qed.
Lemma regular_out x p y k : regular x -> ret x p y k ->
  (exists t, y=1::t) \/ (exists t, y=4::t).
Proof.
  intros [Hg H10] H. inversion H; subst; try solve [left; eexists; reflexivity].
  match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst end;
    try solve [left; eexists; reflexivity|right; eexists; reflexivity].
  - destruct Hg as [a1 [t1 [Hq Hd]]]. inversion Hq; subst; lia.
  - exfalso. eapply H10. reflexivity.
Qed.
Definition sent (y:word) := exists x k, ret x 1 y k.
Definition mostly (w:word) := good w \/ exists t, w=3::t.
Definition base (x:word) := positive x \/ x=[].
Definition wide x := regular x /\ (forall t, x=pair1 t -> mostly t).
Lemma lift_level x : level x -> wide x.
Proof. intros [Hr H]. split; [exact Hr|]. intros t He. left. now apply H. Qed.

Lemma wide_turn x y k : wide x -> hit x (again y) k -> regular y.
Proof.
  intros [Hreg Hl] H. inversion H; subst.
  - split; [apply good1|intros s He; discriminate].
  - destruct d as [|d].
    + assert (b=1) by lia. subst b.
      assert (p=0) by lia. subst p.
      destruct (Hl t eq_refl) as [Hg|[u ->]].
      * match goal with G:ret _ _ _ _ |- _ =>
          exact (proj1 (level_out _ _ _ _ Hg G)) end.
      * match goal with G:ret _ _ _ _ |- _ =>
          pose proof (high_out _ _ _ _ G) as Eq; subst end.
        split; [apply good1|intros s He; discriminate].
    + split; [apply good1|].
      intros s He. cbn [add1] in He. destruct d; [|discriminate].
      match goal with G:ret _ _ _ _ |- _ =>
        destruct (ret_pos _ _ _ _ G) as [u [r Eq]]; subst; discriminate end.
Qed.
Inductive suitable : word -> Prop :=
| su_one t : base t -> suitable (1::t)
| su_three t : suitable (3::t)
| su_four t : base t -> suitable (4::t)
| su_big a t : 5<=a -> suitable (a::t).

Inductive paired : word -> Prop :=
| pa_four t : sent t -> paired (4::t)
| pa_pair z : good z -> paired (pair1 z).
Inductive layer : word -> Prop :=
| ly_four t : good t -> layer (4::t)
| ly_two t : layer (1::2::t)
| ly_pair z : mostly z -> layer (pair1 z).
Inductive core : word -> Prop :=
| co_four t : wide t -> core (4::t)
| co_two t : core (1::2::t)
| co_pair z : layer z -> core (pair1 z).

Lemma nil_safe y k : ret [] 0 y k -> y=[1].
Proof.
  intro H. inversion H; subst; match goal with G:hit [] _ _ |- _ =>
    inversion G; subst; reflexivity end.
Qed.
Lemma base_good t y i : base t -> ret t 0 y i -> good y.
Proof.
  intros [Hp| ->] H; [eapply safe_positive; eassumption|].
  rewrite (nil_safe _ _ H). apply good1.
Qed.
Lemma sent_head y : sent y -> exists t, y=1::t.
Proof. intros [x [i H]]. exact (flagged_head _ _ _ H). Qed.
Lemma sent_lvl y : sent y -> level y.
Proof.
  intros [x [i H]]. split; [exact (flag_regular _ _ _ H)|].
  intros t Et. subst y. unfold pair1 in H. inversion H; subst.
  match goal with G:ret _ 1 _ _ |- _ => exact (proj1 (flag_regular _ _ _ G)) end.
Qed.
Lemma paired_layer z : paired z -> layer z.
Proof.
  intro H. destruct H as [t Hs|t Hg].
  - apply ly_four. exact (proj1 (proj1 (sent_lvl _ Hs))).
  - apply ly_pair. now left.
Qed.
Lemma paired_suitable z : paired z -> suitable z.
Proof.
  intro H. destruct H as [t Hs|t Hg].
  - apply su_four. left. apply good_positive. exact (proj1 (proj1 (sent_lvl _ Hs))).
  - apply su_one. left. apply pos1.
Qed.
Lemma pair_turn x u i : hit (pair1 x) (again u) i -> exists k, ret x 0 u k.
Proof.
  unfold pair1. intro H. inversion H; subst.
  match goal with G:ret _ _ _ _ |- _ => pose proof (ret_bit _ _ _ _ G) end.
  assert (p=0) by lia. subst p. assert (d=0) by lia. subst d.
  eexists; eassumption.
Qed.
Lemma pair_direct x a t i : hit (pair1 x) (ready a t) i -> a=4 /\ sent t.
Proof.
  unfold pair1. intro H. inversion H; subst.
  match goal with G:ret _ _ _ _ |- _ => pose proof (ret_bit _ _ _ _ G) end.
  assert (p=1) by lia. subst p. assert (d=0) by lia. subst d.
  split; [reflexivity|]. unfold sent. do 2 eexists; eassumption.
Qed.
Lemma pair_safe x y k : ret (pair1 x) 0 y k ->
  (exists t, y=4::t /\ sent t) \/
  (exists u z i j, ret x 0 u i /\ ret u 0 z j /\ y=pair1 z).
Proof.
  intro H. inversion H; subst.
  - match goal with G:hit _ (ready _ _) _ |- _ =>
      destruct (pair_direct _ _ _ _ G) as [-> Hs] end.
    left. eexists. auto.
  - match goal with G:hit _ (again _) _ |- _ =>
      destruct (pair_turn _ _ _ G) as [i Hi] end.
    right. do 4 eexists. split; [exact Hi|]. split; [eassumption|reflexivity].
Qed.
Lemma pair_out x y k : ret (pair1 x) 0 y k -> paired y.
Proof.
  intro H. destruct (pair_safe _ _ _ H) as [(u & -> & Hs)|(u & z & i & j & Hu & Hz & ->)].
  - now apply pa_four.
  - apply pa_pair. eapply safe_positive; [eapply ret_pos; exact Hu|exact Hz].
Qed.
Lemma sent_shift y : sent y -> exists t, 1::y=pair1 t /\ suitable t.
Proof.
  intros [x [i H]]. destruct (flagged_shape _ _ _ H) as [s [-> | ->]].
  - exists (3::s). split; [reflexivity|apply su_three].
  - exists (pair1 s). split; [reflexivity|apply su_one; left; apply pos1].
Qed.

Lemma two_safe x y k : ret (1::2::x) 0 y k ->
  (exists u i, ret x 0 u i /\ y=4::u) \/
  (exists z, paired z /\ y=pair1 z).
Proof.
  intro H. inversion H; subst.
  - match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst end.
    match goal with G:ret _ _ _ _ |- _ => pose proof (ret_bit _ _ _ _ G) end.
    assert (p=0) by lia. subst p. assert (d=0) by lia. subst d.
    left. do 2 eexists. split; [eassumption|reflexivity].
  - match goal with G:hit _ (again _) _ |- _ => inversion G; subst end.
    match goal with G:ret x _ _ _ |- _ =>
      pose proof (ret_bit _ _ _ _ G); assert (p=1) by lia; subst p end.
    assert (d=1) by lia. subst d. cbn [add1] in *.
    match goal with G:ret x 1 ?u ?j |- _ =>
      destruct (sent_shift u (ex_intro _ x (ex_intro _ j G))) as [s [Es _]] end.
    right. eexists. split; [|reflexivity]. eapply pair_out with (x:=s).
    rewrite <- Es. eassumption.
Qed.

Lemma regular_suitable x y k : regular x -> ret x 0 y k -> suitable y.
Proof.
  intros [Hg H10] Hr. destruct (regular_out _ _ _ _ (conj Hg H10) Hr) as [[t ->]|[t ->]].
  - apply su_one. destruct t as [|[|a] t]; [now right| |left; now exists a,t].
    exfalso. exact ((proj2 (proj1 (level_out _ _ _ _ Hg Hr))) t eq_refl).
  - apply su_four. inversion Hr; subst.
    match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst end.
    + right; reflexivity.
    + destruct Hg as [a1 [t1 [Hq Hd]]]. inversion Hq; subst; lia.
    + exfalso. eapply H10. reflexivity.
    + left. destruct d; [eapply ret_pos; eassumption|apply pos1].
Qed.

Lemma sent_suitable z : sent z -> suitable z.
Proof.
  intro H. destruct (sent_head _ H) as [t ->]. apply su_one.
  destruct t as [|[|a] t]; [now right| |left; now exists a,t].
  exfalso. exact ((proj2 (proj1 (sent_lvl _ H))) t eq_refl).
Qed.

Lemma twice_suitable x u v i j :
  mostly x -> ret x 0 u i -> ret u 0 v j -> suitable v.
Proof.
  intros [Hg|[t ->]] H K.
  - exact (regular_suitable u v j (proj1 (level_out _ _ _ _ Hg H)) K).
  - pose proof (high_out _ _ _ _ H) as Eu. subst u.
    apply paired_suitable. exact (pair_out t v j K).
Qed.

Lemma one_high b t y k :
  3<=b -> ret (1::b::t) 0 y k -> layer y.
Proof.
  intros Hb Hr. inversion Hr; subst.
  - match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst; try lia end.
    apply ly_four. destruct d; [lia|apply good1].
  - apply ly_pair. left. eapply safe_positive; [eapply again_pos; eassumption|eassumption].
Qed.

Lemma twice_layer x u v i j :
  suitable x -> ret x 0 u i -> ret u 0 v j -> layer v.
Proof.
  intros Hx H K. destruct Hx as [t Ht|t|t Ht|a t Ha].
  - inversion H; subst.
    + destruct Ht as [[b [r ->]]| ->];
        match goal with G:hit _ (ready _ _) _ |- _ =>
          inversion G; subst end;
        match goal with G:ret (4::_) _ _ _ |- _ =>
          pose proof (high_out _ _ _ _ G) as Eq; subst v; apply ly_two end.
    + apply paired_layer. eapply pair_out; eassumption.
  - pose proof (high_out _ _ _ _ H) as Eq. subst u.
    apply paired_layer. exact (pair_out t _ _ K).
  - pose proof (high_out _ _ _ _ H) as Eq. subst u.
    destruct (two_safe _ _ _ K) as [(z & m & Hz & ->)|(z & Hz & ->)].
    + apply ly_four. eapply base_good; eassumption.
    + apply ly_pair. left. destruct Hz as [z Hs|z Hg].
      * exists 4,z. auto.
      * apply good1.
  - destruct a as [|[|a]]; try lia.
    pose proof (high_out _ _ _ _ H) as Eq. subst u.
    eapply one_high; [|exact K]. lia.
Qed.

Lemma suitable_pair x y k :
  suitable x -> ret (pair1 x) 0 y k -> core y.
Proof.
  intros Hx H. destruct (pair_safe _ _ _ H) as [(t & -> & Hs)|(u & z & i & j & Hu & Hz & ->)].
  - apply co_four, lift_level. now apply sent_lvl.
  - apply co_pair. eapply twice_layer; eassumption.
Qed.

Lemma paired_twice z u v i j :
  mostly z -> ret (pair1 z) 0 u i -> ret u 0 v j -> core v.
Proof.
  intros Hz H K.
  destruct (pair_safe _ _ _ H) as [(t & -> & Hs)|(w & t & a & b & Hw & Ht & ->)].
  - pose proof (high_out _ _ _ _ K) as Eq. subst v. apply co_two.
  - exact (suitable_pair _ _ _ (twice_suitable _ _ _ _ _ Hz Hw Ht) K).
Qed.

Lemma layer_twice z u v i j :
  layer z -> ret z 0 u i -> ret u 0 v j -> core v.
Proof.
  intros Hz H K. destruct Hz as [t Hg|t|t Hg].
  - pose proof (high_out _ _ _ _ H) as Eq. subst u.
    destruct (two_safe _ _ _ K) as [(w & a & Hw & ->)|(w & Hw & ->)].
    + apply co_four, lift_level. eapply level_out; eassumption.
    + apply co_pair. now apply paired_layer.
  - destruct (two_safe _ _ _ H) as [(w & a & Hw & ->)|(w & Hw & ->)].
    + pose proof (high_out _ _ _ _ K) as Eq. subst v. apply co_two.
    + eapply suitable_pair; [apply paired_suitable; exact Hw|exact K].
  - eapply paired_twice; eassumption.
Qed.

Lemma nonzero_flag x y k : ten_free x -> ret x 1 y k ->
  exists u, y=pair1 u /\ sent u.
Proof.
  intros H10 H. inversion H; subst.
  - match goal with G:hit _ (jump _) _ |- _ =>
      inversion G; subst; exfalso; eapply H10; reflexivity end.
  - eexists. split; [reflexivity|]. unfold sent. do 2 eexists; eassumption.
Qed.

Lemma level_flag t b k :
  wide t -> ret t 1 b k ->
  exists w, 1::b=pair1 (pair1 (pair1 w)) /\ mostly w.
Proof.
  intros Hl H. inversion H; subst.
  - match goal with G:hit _ (jump _) _ |- _ =>
      inversion G; subst; exfalso; eapply (proj2 (proj1 Hl)); reflexivity end.
  - match goal with G:hit _ (again _) _, K:ret _ 1 _ _ |- _ =>
      pose proof (wide_turn _ _ _ Hl G) as Hu;
      destruct (nonzero_flag _ _ _ (proj2 Hu) K) as [z [Ez [q [j' Hq]]]] end.
    destruct (flagged_shape _ _ _ Hq) as [u [He | He]].
    + exists (3::u). split; [rewrite Ez,He; reflexivity|right; eauto].
    + exists (pair1 u). split; [rewrite Ez,He; reflexivity|left; apply good1].
Qed.

Lemma two_core t z i : ret (1::2::t) 0 (pair1 z) i -> core z.
Proof.
  intro H. unfold pair1 in H. inversion H; subst.
  - match goal with G:hit _ (ready 1 _) _ |- _ => inversion G end.
  - match goal with G:hit _ (again _) _ |- _ => inversion G; subst end.
    match goal with G:ret t _ _ _ |- _ =>
      pose proof (ret_bit _ _ _ _ G); assert (p=1) by lia; subst p end.
    assert (d=1) by lia. subst d. cbn [add1] in *.
    match goal with G:ret t 1 ?b ?l |- _ =>
      destruct (sent_shift b (ex_intro _ t (ex_intro _ l G))) as [s [Es Hs]] end.
    eapply suitable_pair; [exact Hs|]. rewrite <- Es. eassumption.
Qed.
(** Write P for two unit runs, so P x is [pair1 x]. A flag at the
    root of a call on P x forces two strictly smaller evaluations.
    A flagged first evaluation on x would make the head sum even
    and return directly with head 4. Thus x returns safely to u,
    and the evaluation on u carries the flag (pair_flag).
    For x in [core], each possible shape of x then exposes a smaller
    flagged call on P x' with x' in [core]. The descent in core_safe
    uses the number of derivation nodes. The entrance lemmas reduce
    a flag at a reachable singleton to just such a call. *)
Lemma core_safe n : forall x y, core x -> visit (pair1 x) ->
  ret (pair1 x) 1 y n -> False.
Proof.
  induction n as [n IH] using strong_induction.
  intros x y Hx Hv H. destruct (pair_flag _ _ _ Hv H)
    as (u & w & i & j & Hu & Hw & Hvu & Hij).
  destruct Hx as [t Hl|t|z Hz].
  - pose proof (high_out _ _ _ _ Hu) as Eq. subst u.
    destruct (flag_odd 2 t w j ltac:(lia) Hvu Hw)
      as (p & z & d & w' & a & l & Ed & Hp & Hr & Hf & Hv' & Hlt).
    assert (d=1) by lia. subst d. assert (p=1) by lia. subst p.
    destruct (level_flag _ _ _ Hl Hr) as [q [Eq Hm]].
    cbn [add1] in Hf,Hv'. rewrite Eq in Hf,Hv'.
    eapply (IH l ltac:(lia) (pair1 (pair1 q)) w'); [apply co_pair; apply ly_pair; exact Hm|exact Hv'|exact Hf].
  - destruct (two_safe _ _ _ Hu) as [(s & l & Hs & ->)|(z & Hz & ->)].
    + destruct (flag_input _ _ _ Hw) as [r E0]. discriminate.
    + eapply (IH j ltac:(lia) z w); [exact (two_core _ _ _ Hu)|exact Hvu|exact Hw].
  - destruct (pair_safe _ _ _ Hu) as [(s & -> & Hs)|(q & s & a & b & Hq & Hs & ->)].
    + destruct (flag_input _ _ _ Hw) as [r E0]. discriminate.
    + eapply (IH j ltac:(lia) s w); [eapply layer_twice; eassumption|exact Hvu|exact Hw].
Qed.
Print Assumptions core_safe.

(** Entrance lemmas. *)
Inductive warm : word -> Prop :=
| warm0 b : sent b -> warm b
| warm1 b : sent b -> warm (1::b).
Inductive front : word -> Prop :=
| fr_d t : warm t -> front (4::t)
| fr_p t : positive t -> front (pair1 t).

Lemma ret_split x y i :
  ret x 0 y i ->
  (exists a t k, hit x (ready a t) k /\ y=a::t) \/
  (exists v z k j, hit x (again v) k /\ ret v 0 z j /\ y=pair1 z).
Proof.
  intro H. inversion H; subst.
  - left. do 3 eexists. split; [eassumption|reflexivity].
  - right. do 4 eexists. split; [eassumption|]. split; [eassumption|reflexivity].
Qed.

Lemma flagged_cases z : sent z ->
  (exists v, z=1::3::v /\ positive v) \/ (exists t, z=pair1 t /\ sent t).
Proof.
  intros [x [k H]]. inversion H; subst.
  - left. match goal with G:hit _ (jump _) _ |- _ => inversion G; subst end.
    eexists. split; [reflexivity|eapply again_pos; eassumption].
  - right. eexists. split; [reflexivity|]. do 2 eexists; eassumption.
Qed.
Lemma three_direct a t u i :
  hit (1::3::t) (ready a u) i ->
  a=4 /\ exists b, u=1::b /\ sent b.
Proof.
  intro H. inversion H; subst.
  match goal with G:ret _ _ _ _ |- _ => pose proof (ret_bit _ _ _ _ G) end.
  assert (p=1) by lia. subst p. assert (d=1) by lia. subst d.
  split; [reflexivity|]. eexists. split; [reflexivity|]. do 2 eexists; eassumption.
Qed.
Lemma four_direct a t u i :
  hit (1::4::t) (ready a u) i ->
  a=4 /\ exists z k, u=1::z /\ ret t 0 z k.
Proof.
  intro H. inversion H; subst.
  match goal with G:ret _ _ _ _ |- _ => pose proof (ret_bit _ _ _ _ G) end.
  assert (p=0) by lia. subst p. assert (d=1) by lia. subst d.
  split; [reflexivity|]. do 2 eexists. split; [reflexivity|eassumption].
Qed.
Lemma four_turn t u i :
  hit (1::4::t) (again u) i ->
  exists b k, u=pair1 b /\ ret t 1 b k.
Proof.
  intro H. inversion H; subst.
  match goal with G:ret _ _ _ _ |- _ => pose proof (ret_bit _ _ _ _ G) end.
  assert (p=1) by lia. subst p. assert (d=2) by lia. subst d.
  do 2 eexists. split; [reflexivity|eassumption].
Qed.
Lemma warm_out t y k : warm t -> ret t 0 y k -> front y.
Proof.
  intros Ht H. destruct (ret_split _ _ _ H) as [(a & u & i & G & ->)|(v & z & i & j & G & K & ->)].
  - destruct Ht as [b Hb|b Hb].
    + destruct (flagged_cases _ Hb) as [(v & -> & _)|(s & -> & _)].
      * destruct (three_direct _ _ _ _ G) as [-> [w [-> Hs]]]. apply fr_d, warm1, Hs.
      * destruct (pair_direct _ _ _ _ G) as [-> Hs]. apply fr_d, warm0, Hs.
    + destruct (sent_shift _ Hb) as [w [E0 _]]. rewrite E0 in G.
      destruct (pair_direct _ _ _ _ G) as [-> Hs]. apply fr_d, warm0, Hs.
  - apply fr_p. eapply ret_pos; exact K.
Qed.

Lemma prepend_level t : front t -> level (1::t).
Proof.
  intro H. destruct H as [u Hu|u Hu]; split.
  - split; [apply good1|intros r He; discriminate].
  - intros r He. discriminate.
  - split; [apply good1|intros r He; discriminate].
  - intros r He. unfold pair1 in He. inversion He; subst. apply good1.
Qed.
Lemma one_flag_wide b : sent b -> wide (1::b).
Proof.
  intros [x [i H]]. destruct (flagged_shape _ _ _ H) as [t [-> | ->]]; split.
  - split; [apply good1|intros r He; discriminate].
  - intros r He. unfold pair1 in He. inversion He; subst. right; eauto.
  - split; [apply good1|intros r He; discriminate].
  - intros r He. unfold pair1 in He. inversion He; subst. left. apply good1.
Qed.

Lemma one_good_layer x y k :
  good x -> ret (1::x) 0 y k -> layer y.
Proof.
  intros [b [t [-> Hb]]] H. destruct Hb as [->|Hb].
  - apply paired_layer. eapply pair_out. exact H.
  - eapply one_high; [|exact H]. lia.
Qed.

Lemma sent_core x y k :
  sent x -> ret x 0 y k -> core y.
Proof.
  intros Hx H. destruct (flagged_cases _ Hx) as [(v & -> & Hv)|(t & -> & Ht)].
  - destruct (ret_split _ _ _ H) as [(a & u & i & G & ->)|(u & z & i & j & G & K & ->)].
    + destruct (three_direct _ _ _ _ G) as [-> [r [-> Hs]]]. apply co_four, one_flag_wide, Hs.
    + inversion G; subst.
      match goal with Q0:ret v _ _ _ |- _ => pose proof (ret_bit _ _ _ _ Q0) end.
      assert (p=0) by lia. subst p. assert (d=1) by lia. subst d.
      apply co_pair. eapply one_good_layer; [|exact K]. eapply safe_positive; eassumption.
  - eapply suitable_pair; [apply sent_suitable; exact Ht|exact H].
Qed.

Lemma front_core x y k :
  front x -> ret (1::x) 0 y k -> core y.
Proof.
  intros Hx H. destruct Hx as [t Ht|t Ht].
  - destruct (ret_split _ _ _ H) as [(a & u & i & G & ->)|(u & z & i & j & G & K & ->)].
    + destruct (four_direct _ _ _ _ G) as [-> [s [l [-> Hr]]]].
      apply co_four, lift_level, prepend_level. eapply warm_out; eassumption.
    + destruct (four_turn _ _ _ G) as [b [l [-> Hr]]].
      apply co_pair, paired_layer. eapply pair_out. exact K.
  - eapply suitable_pair with (x:=1::t); [apply su_one; now left|exact H].
Qed.

Inductive pe_tail : word -> Prop :=
| pe_one : pe_tail [1]
| pe_front z : front z -> pe_tail z
| pe_sent b : sent b -> pe_tail (1::b).

Inductive pp_tail : word -> Prop :=
| pp_four t : pp_tail (4::t)
| pp_pair t : pp_tail (pair1 t)
| pp_two t : good t -> pp_tail (1::2::t).

Inductive middle : word -> Prop :=
| mi_four t : middle (4::t)
| mi_two t : positive t -> middle (1::2::t)
| mi_pair t : middle (pair1 t)
| mi_seven t : middle (7::t).

Inductive opener : word -> Prop :=
| op_initial : opener [1]
| op_four z : pe_tail z -> opener (4::1::z)
| op_pair z : middle z -> opener (pair1 z).

Inductive root : word -> Prop :=
| rt_start : root [1]
| rt_four t : level (1::t) -> root (4::1::t)
| rt_pd t : t=[] \/ sent t -> root (pair1 (4::t))
| rt_pe z : pe_tail z -> root (pair1 (1::2::1::z))
| rt_pp x : pp_tail x -> root (pair1 (pair1 x)).

Lemma pe_positive z : pe_tail z -> positive z.
Proof.
  intro H. destruct H as [|x Hf|t Hs]; try apply pos1.
  destruct Hf; [do 2 eexists; reflexivity|apply pos1].
Qed.
Lemma pp_good x : pp_tail x -> good x.
Proof.
  intro H. destruct H; try apply good1. exists 4,t. auto.
Qed.

Lemma two_succ t y k :
  positive t -> ret (1::2::t) 0 y k ->
  (exists r, y=4::r /\ good r) \/ (exists r, y=pair1 r).
Proof.
  intros Hp H. destruct (two_safe _ _ _ H) as [(z & i & Hz & ->)|(z & _ & ->)].
  - left. exists z. split; [reflexivity|eapply safe_positive; eassumption].
  - right. eauto.
Qed.

Lemma second_mid z u v i j :
  middle z -> ret z 0 u i -> ret u 0 v j -> pp_tail v.
Proof.
  intros Hz H K. destruct Hz as [t|t Hp|t|t].
  - pose proof (high_out _ _ _ _ H) as Eq. subst u.
    destruct (two_safe _ _ _ K) as [(w & a & Hw & ->)|(w & Hw & ->)].
    + apply pp_four.
    + apply pp_pair.
  - destruct (two_succ _ _ _ Hp H) as [(r & -> & Hg)|(r & ->)].
    + pose proof (high_out _ _ _ _ K) as Eq. subst v. apply pp_two. exact Hg.
    + destruct (pair_out _ _ _ K); [apply pp_four|apply pp_pair].
  - destruct (pair_out _ _ _ H) as [s Hs|s Hg].
    + pose proof (high_out _ _ _ _ K) as Eq. subst v.
      apply pp_two. exact (proj1 (proj1 (sent_lvl _ Hs))).
    + destruct (pair_out _ _ _ K); [apply pp_four|apply pp_pair].
  - pose proof (high_out _ _ _ _ H) as Eq. subst u.
    destruct (ret_split _ _ _ K) as [(a & r & l & G & ->)|(w & s & q & l & G & J & ->)].
    + inversion G; subst. apply pp_four.
    + apply pp_pair.
Qed.
Lemma opener_root x y k :
  opener x -> ret x 0 y k -> root (pair1 y).
Proof.
  intros Hx H. destruct Hx as [|z Hz|z Hz].
  - inversion H; subst;
      match goal with G:hit [1] _ _ |- _ => inversion G; subst end.
    apply rt_pd. now left.
  - rewrite (high_out _ _ _ _ H). apply rt_pe. exact Hz.
  - destruct (pair_safe _ _ _ H) as [(t & -> & Hs)|(u & w & i & j & Hu & Hw & ->)].
    + apply rt_pd. now right.
    + apply rt_pp. eapply second_mid; eassumption.
Qed.

Lemma level_prepend_one t y k :
  ret (1::t) 0 y k -> level (1::y).
Proof.
  intro H. split.
  - split; [apply good1|].
    destruct (ret_pos _ _ _ _ H) as [a [s ->]]. intros z He. discriminate.
  - intros z Ez. unfold pair1 in Ez. inversion Ez; subst y.
    destruct (from_one _ _ _ H (ex_intro _ z eq_refl)) as [u [Eu Hu]].
    unfold pair1 in Eu. inversion Eu; subst. apply good1.
Qed.

Lemma one_full t y i : good t -> ret (1::t) 0 y i ->
  (exists r, y=4::r /\ positive r) \/ (exists z, y=pair1 z).
Proof.
  intros [a [u [-> Ha]]] H. destruct (ret_split _ _ _ H)
    as [(b & r & k & G & ->)|(v & z & k & j & G & K & ->)].
  - inversion G; subst; try lia. left. eexists. split; [reflexivity|].
    destruct d; [eapply ret_pos; eassumption|apply pos1].
  - right. eauto.
Qed.

Lemma root_direct w a t k : root w -> hit (1::w) (ready a t) k -> root (a::t).
Proof.
  intros Hw G. destruct Hw as [|x Hl|x Hx|z Hz|x Hx].
  - destruct (pair_direct [] _ _ _ G) as [-> Hs]. pose proof (sent_lvl _ Hs) as Hl'. destruct (sent_head _ Hs) as [s ->]. apply rt_four, Hl'.
  - destruct (four_direct _ _ _ _ G) as [-> [s [i [-> Hr]]]].
    apply rt_four. eapply level_prepend_one; exact Hr.
  - destruct (pair_direct (1::4::x) _ _ _ G) as [-> Hs]. pose proof (sent_lvl _ Hs) as Hl'. destruct (sent_head _ Hs) as [s ->]. apply rt_four, Hl'.
  - destruct (pair_direct (1::1::2::1::z) _ _ _ G) as [-> Hs]. pose proof (sent_lvl _ Hs) as Hl'. destruct (sent_head _ Hs) as [s ->]. apply rt_four, Hl'.
  - destruct (pair_direct (1::pair1 x) _ _ _ G) as [-> Hs]. pose proof (sent_lvl _ Hs) as Hl'. destruct (sent_head _ Hs) as [s ->]. apply rt_four, Hl'.
Qed.

Inductive remainder : word -> Prop :=
| re_sent b : sent b -> remainder b
| re_front t : front t -> remainder (1::t).

Lemma pe_direct z a r k :
  pe_tail z -> hit (1::z) (ready a r) k -> a=4 /\ remainder r.
Proof.
  intros Hz G. destruct Hz as [|t Hf|b Hb].
  - destruct (pair_direct [] _ _ _ G) as [-> Hs]. split; [reflexivity|apply re_sent,Hs].
  - destruct Hf as [t Ht|t Ht].
    + destruct (four_direct _ _ _ _ G) as [-> [v [i [-> K]]]].
      split; [reflexivity|apply re_front; eapply warm_out; eassumption].
    + destruct (pair_direct (1::t) _ _ _ G) as [-> Hs]. split; [reflexivity|apply re_sent,Hs].
  - destruct (pair_direct b _ _ _ G) as [-> Hs]. split; [reflexivity|apply re_sent,Hs].
Qed.

Lemma pe_skip z y k :
  pe_tail z -> ret (1::0::1::z) 0 y k ->
  exists r, y=7::r /\ remainder r.
Proof.
  intros Hz H. destruct (ret_split _ _ _ H)
    as [(a & u & i & G & ->)|(v & u & i & j & G & K & ->)].
  - inversion G; subst; try lia.
    match goal with Q0:hit (1::z) (ready _ _) _ |- _ =>
      destruct (pe_direct _ _ _ _ Hz Q0) as [-> Hu] end.
    eexists. split; [reflexivity|exact Hu].
  - inversion G; subst; try lia.
    destruct (pe_positive _ Hz) as [b [s ->]].
    match goal with Q0:hit _ (jump _) _ |- _ => inversion Q0 end.
Qed.

Lemma pair_four x t k : ret (pair1 x) 0 (4::t) k -> exists i, ret x 1 t i.
Proof.
  intro H. unfold pair1 in H. inversion H; subst.
  match goal with G:hit _ (ready _ _) _ |- _ => inversion G; subst end.
  match goal with K:ret _ _ _ _ |- _ => pose proof (ret_bit _ _ _ _ K) end.
  assert (p=1) by lia. subst p. assert (d=0) by lia. subst d.
  eexists; eassumption.
Qed.

Lemma pe_return z y k :
  pe_tail z -> ret (pair1 (2::1::z)) 0 y k ->
  exists r, y=pair1 (7::r) /\ remainder r.
Proof.
  intros Hz H. destruct (pair_safe _ _ _ H) as [(s & -> & Hs)|(u & w & i & j & Hu & Hw & ->)].
  - destruct (pair_four _ _ _ H) as [i Hi].
    destruct (flag_input _ _ _ Hi) as [s0 Eq]. discriminate.
  - pose proof (high_out _ _ _ _ Hu) as Eq. subst u.
    destruct (pe_skip _ _ _ Hz Hw) as [r [-> Hr]]. exists r. auto.
Qed.

Lemma root_turn w v k :
  root w -> hit (1::w) (again v) k -> opener v.
Proof.
  intros Hw G. destruct Hw as [|t Hl|t Ht|z Hz|x Hx].
  - destruct (pair_turn [] _ _ G) as [i Hi]. rewrite (nil_safe _ _ Hi). apply op_initial.
  - destruct (four_turn _ _ _ G) as [b [i [-> Hb]]].
    destruct (level_flag _ _ _ (lift_level _ Hl) Hb) as [q [Eq _]].
    unfold pair1 in Eq. inversion Eq; subst. apply op_pair, mi_pair.
  - destruct (pair_turn (1::4::t) _ _ G) as [i Hi].
    destruct (ret_split _ _ _ Hi) as [(a & u & j & H0 & ->)|(u & z & j & l & H0 & K & ->)].
    + destruct (four_direct _ _ _ _ H0) as [-> [s [m [-> Hr]]]].
      apply op_four. destruct Ht as [->|Ht].
      * rewrite (nil_safe _ _ Hr). apply pe_one.
      * apply pe_front. eapply warm_out; [apply warm0; exact Ht|exact Hr].
    + destruct (four_turn _ _ _ H0) as [b [m [-> Hb]]].
      apply op_pair. destruct (pair_out _ _ _ K); [apply mi_four|apply mi_pair].
  - destruct (pair_turn (pair1 (2::1::z)) _ _ G) as [i Hi].
    destruct (pe_return _ _ _ Hz Hi) as [r [-> _]]. apply op_pair, mi_seven.
  - destruct (pair_turn (pair1 (1::x)) _ _ G) as [i Hi].
    destruct (pair_safe _ _ _ Hi) as [(s & -> & Hs)|(u & w & j & l & Hu & Hw & ->)].
    + (* A flag at 1 x has a nonempty pair prefix. *)
      destruct (pair_four _ _ _ Hi) as [j Hj].
      assert (H10 : ten_free (1::x)).
      { destruct (good_positive _ (pp_good _ Hx)) as [a [t ->]]. intros s0 He. discriminate. }
      match goal with Q0:ret (1::x) 1 _ _ |- _ =>
        destruct (nonzero_flag _ _ _ H10 Q0) as [b [-> Hb]] end.
      apply op_four. apply pe_sent,Hb.
    + apply op_pair. destruct (one_full _ _ _ (pp_good _ Hx) Hu) as [(r & -> & Hp)|(r & ->)].
      * pose proof (high_out _ _ _ _ Hw) as Eq. subst w. apply mi_two. exact Hp.
      * destruct (pair_out _ _ _ Hw); [apply mi_four|apply mi_pair].
Qed.

Lemma actual w : reached w -> root w.
Proof.
  intro H. induction H as [|x y k Hx IH Hr]; [apply rt_start|].
  destruct (ret_split _ _ _ Hr) as [(a & t & i & G & ->)|(v & z & i & j & G & K & ->)].
  - eapply root_direct; eassumption.
  - exact (opener_root _ _ _ (root_turn _ _ _ IH G) K).
Qed.
Print Assumptions actual.

Lemma one_split t u k : good t -> hit t (ready 1 u) k -> positive u.
Proof.
  intros [b [r [-> Hb]]] G. destruct b as [|[|[|[|b]]]]; try lia.
  - inversion G.
  - inversion G; subst. do 2 eexists. reflexivity.
Qed.
Lemma ten_suitable t y k :
  good t -> ret (1::0::t) 0 y k -> suitable y.
Proof.
  intros Hg H. destruct (ret_split _ _ _ H)
    as [(a & u & i & G & ->)|(v & u & i & j & G & K & ->)].
  - inversion G; subst; try lia.
    match goal with J:hit _ (ready ?a0 _) _ |- _ =>
      pose proof (ready_pos _ _ _ _ J) as Hle; destruct (Nat.eq_dec a0 1) as [->|Hne] end.
    + apply su_four. left. eapply one_split; eassumption.
    + apply su_big. lia.
  - apply su_one. left. apply pos1.
Qed.

Lemma pp_suitable x v k z i :
  pp_tail x -> hit (1::x) (again v) k -> ret v 0 z i -> suitable z.
Proof.
  intros Hx G K. destruct Hx as [t|t|t Hg].
  - destruct (four_turn _ _ _ G) as [b [l [-> Hb]]].
    apply paired_suitable. eapply pair_out; exact K.
  - destruct (pair_turn (1::t) _ _ G) as [l H].
    eapply regular_suitable; [exact (proj1 (level_out _ _ _ _ (good1 _) H))|exact K].
  - destruct (pair_turn (2::t) _ _ G) as [l H].
    pose proof (high_out _ _ _ _ H) as Eq. subst v.
    exact (ten_suitable _ _ _ Hg K).
Qed.

Lemma pp_returns x u v i j :
  pp_tail x -> ret (1::x) 0 u i -> ret u 0 v j -> core v.
Proof.
  intros Hx H K.
  destruct (ret_split _ _ _ H) as [(a & t & l & G & ->)|(s & z & l & m & G & Hz & ->)].
  - destruct (good_positive _ (pp_good _ Hx)) as [b [r ->]].
    inversion G; subst.
    pose proof (high_out _ _ _ _ K) as Eq. subst v. apply co_two.
  - exact (suitable_pair _ _ _ (pp_suitable _ _ _ _ _ Hx G Hz) K).
Qed.

Lemma pe_safe r w k :
  remainder r -> visit (pair1 (7::r)) ->
  ret (pair1 (7::r)) 1 w k -> False.
Proof.
  intros Hr Hv H. destruct (pair_flag _ _ _ Hv H)
    as (u & v & i & j & Hu & Hf & Hv' & _).
  pose proof (high_out _ _ _ _ Hu) as Eq. subst u.
  destruct (flag_odd 5 r v j ltac:(lia) Hv' Hf)
    as (p & z & d & w' & a & l & Ed & Hp & Hz & Hw & Hvw & _).
  assert (p=0) by lia. subst p. assert (d=2) by lia. subst d.
  eapply (core_safe l z w'); [|exact Hvw|exact Hw].
  destruct Hr as [b Hb|t Ht].
  - eapply sent_core; eassumption.
  - eapply front_core; eassumption.
Qed.

Lemma root_safe x u i : root x -> hit (1::x) (again u) i ->
  forall y j, visit u -> ret u 1 y j -> False.
Proof.
  intros Hx G y j Hv Hf. destruct Hx as [|t Hl|t Ht|z Hz|w Hw].
  - destruct (pair_turn [] _ _ G) as [l H]. rewrite (nil_safe _ _ H) in Hf.
    inversion Hf; subst; match goal with K:hit [1] _ _ |- _ => inversion K end.
  - destruct (four_turn _ _ _ G) as [b [l [-> Hb]]].
    destruct (level_flag _ _ _ (lift_level _ Hl) Hb) as [q [Eq _]].
    unfold pair1 in Eq. inversion Eq; subst.
    eapply (core_safe j (pair1 (pair1 (1::q))) y); [|exact Hv|exact Hf].
    apply co_pair, ly_pair. left. apply good1.
  - destruct (pair_turn (1::4::t) _ _ G) as [l K].
    destruct (ret_split _ _ _ K) as [(a & s & m & G0 & ->)|(v & r & m & n & G0 & Hr & ->)].
    + destruct (four_direct _ _ _ _ G0) as [-> _].
      destruct (flag_input _ _ _ Hf) as [u Eq]. discriminate.
    + destruct (four_turn _ _ _ G0) as [b [q [-> Hb]]].
      eapply (core_safe j r y); [|exact Hv|exact Hf].
      eapply suitable_pair; [apply sent_suitable; exists t,q; exact Hb|exact Hr].
  - destruct (pair_turn (pair1 (2::1::z)) _ _ G) as [l K].
    destruct (pe_return _ _ _ Hz K) as [r [-> Hr]].
    exact (pe_safe _ _ _ Hr Hv Hf).
  - destruct (pair_turn (pair1 (1::w)) _ _ G) as [l K].
    destruct (pair_safe _ _ _ K) as [(s & -> & _)|(v & z & i' & j' & H0 & H1 & ->)].
    + destruct (flag_input _ _ _ Hf) as [s0 Eq]. discriminate.
    + exact (core_safe j z y (pp_returns _ _ _ _ _ Hw H0 H1) Hv Hf).
Qed.

Lemma nonhalt: ~halts tm c0.
Proof.
  intro H. destruct (blank_loss H) as (x & y & k & Hx & Hr).
  pose proof (actual _ Hx) as Hroot.
  inversion Hr; subst.
  - match goal with G:hit _ (jump _) _ |- _ => inversion G; subst end.
    inversion Hroot.
  - eapply root_safe; [exact Hroot|eassumption| |eassumption].
    eapply v_next; [apply v_start; exact Hx|eassumption].
Qed.
Print Assumptions nonhalt.
