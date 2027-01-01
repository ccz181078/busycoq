(* Machine 726, part 3: claims about the right part of the tape, followed pass by pass.

   A claim (M, rs, l) is about configurations whose runs next to the tail, read from the tail
   to the left, are rs, followed by a run whose length is in M (or by the left edge, if 0 is in M),
   with the head somewhere to the left, and with a tail of at least N - l runs. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String Lia List Bool Arith PeanoNat.
From BusyCoq Require Import BB6TailRuns.
Import ListNotations.
Import M726.
Close Scope sym.
Local Open Scope nat_scope.

Module C726.

Inductive mset := Ge (lo : nat) | Eq (q : nat).

Definition mem (m : nat) (M : mset) : Prop :=
  match M with Ge lo => lo <= m | Eq q => m = q end.
Definition shift (a : nat) (M : mset) : mset :=
  match M with Ge lo => Ge (a + lo) | Eq q => Eq (a + q) end.
Definition bad (M : mset) : bool :=
  match M with Ge lo => 21 <? lo | Eq q => 21 <? q end.
Definition has1 (M : mset) : bool :=
  match M with Ge lo => lo <=? 1 | Eq q => q =? 1 end.
Definition rem1 (M : mset) : mset :=
  match M with Ge 1 => Ge 2 | Eq 1 => Ge 22 | _ => M end.
Definition topin (rest : list nat) (M : mset) : Prop :=
  match rest with [] => mem 0 M | m :: _ => mem m M end.

Lemma mem_shift a m M : mem m M -> mem (a + m) (shift a M).
Proof. destruct M; cbn; lia. Qed.

Lemma mem_has1 M : mem 1 M -> has1 M = true.
Proof. destruct M; unfold mem, has1; intro H; [apply Nat.leb_le; lia | subst; reflexivity]. Qed.

Lemma mem_rem1 p M : mem p M -> p <> 1 -> mem p (rem1 M).
Proof.
  destruct M as [[|[|lo]]|[|[|q]]]; cbn; intros; try lia.
Qed.

Lemma bad_false rest M : topin rest M -> Forall (fun x => x <= 21) rest -> bad M = false.
Proof.
  intros H1 H2. assert (H : forall m, mem m M -> m <= 21 -> bad M = false).
  { intros m Hm Hle. destruct M; unfold bad, mem in *; apply Nat.ltb_ge; lia. }
  destruct rest as [|m rest]; unfold topin in H1.
  - apply (H 0 H1). lia.
  - inversion H2; subst. apply (H m H1). assumption.
Qed.

Definition claim := (mset * list nat * nat)%type.

(* States of the symbolic run. *)
Inductive st :=
| SE (P : mset) (a : nat) (qs : list nat) (l : nat)
| SB (M : mset) (p : nat) (kl qs : list nat) (l : nat)
| SC (M : mset) (kl qs : list nat) (l : nat).

Inductive res :=
| Step (s : st) | Step2 (s1 s2 : st) | Step0
| Out (M : mset) (rs : list nat) (l : nat) | Root | Fail.

Definition Bnd (c : rc) : Prop :=
  match c with
  | RC ls qs _ => Forall (fun x => x <= 21) ls /\ Forall (fun x => x <= 21) qs
  | RB p ls qs _ => p <= 21 /\ Forall (fun x => x <= 21) ls /\ Forall (fun x => x <= 21) (tl qs)
  end.

Definition Jn (c : rc) : Prop :=
  match c with RC _ qs _ | RB _ _ qs _ => Forall (fun x => x <> 0) qs end.

Section Claims.
Variable N : nat.

Definition step (s : st) : res :=
  match s with
  | SE P a qs l =>
    match qs with
    | [] => match a with
            | 0 => if has1 P then Step2 (SC (Ge 0) [] [] (pred l)) (SC (rem1 P) [] [] l)
                   else Step (SC (rem1 P) [] [] l)
            | 1 => Fail
            | _ => Step (SC (shift a P) [] [] l)
            end
    | 0 :: _ => Step0
    | 1 :: qs' => if bad (shift a P) then Step0 else Step (SB (shift a P) 1 [] qs' l)
    | 2 :: [] => if l <? N then Step (SC (shift (4 + a) P) [] [] (S l)) else Fail
    | 2 :: 0 :: _ => Step0
    | 2 :: 1 :: qs' => Step (SC (shift (4 + a) P) [] qs' l)
    | 2 :: S (S y) :: qs' => Step (SE P (4 + a) (S y :: qs') l)
    | 3 :: qs' => Step (SE P (4 + a) qs' l)
    | S (S (S (S x))) :: qs' =>
        if bad (shift (2 + a) P) then Step0 else Step (SB (shift (2 + a) P) 0 [] (S x :: qs') l)
    end
  | SB M p kl qs l =>
    match qs with
    | [] => match p with
            | 1 => Step (SC M kl [] (pred l))
            | _ => Step (SC M (p :: kl) [] l)
            end
    | 0 :: _ => Step0
    | 1 :: qs' => Step (SB M 1 (p :: kl) qs' l)
    | 2 :: [] => if l <? N then (if 17 <? p then Step0 else Step (SC M (4 + p :: kl) [] (S l))) else Fail
    | 2 :: 0 :: _ => Step0
    | 2 :: 1 :: qs' => if 17 <? p then Step0 else Step (SC M (4 + p :: kl) qs' l)
    | 2 :: S (S y) :: qs' => if 17 <? p then Step0 else Step (SB M (4 + p) kl (S y :: qs') l)
    | 3 :: qs' => if 17 <? p then Step0 else Step (SB M (4 + p) kl qs' l)
    | S (S (S (S x))) :: qs' => if 19 <? p then Step0 else Step (SB M 0 (S (S p) :: kl) (S x :: qs') l)
    end
  | SC M kl qs l =>
    match l with
    | 0 => Root
    | _ =>
      match kl with
      | [] => if bad M then Step0 else Out M (rev qs) l
      | 0 :: [] => Step (SE (shift 2 M) 0 qs l)
      | 0 :: q :: kl' => if 19 <? q then Step0 else Step (SB M (S (S q)) kl' qs l)
      | 1 :: kl' => match qs with
                    | [] => Step (SC M kl' [] (pred l))
                    | _ => Step (SC M kl' (1 :: qs) l)
                    end
      | S r :: kl' => Step (SC M kl' (S r :: qs) l)
      end
    end
  end.

Fixpoint run (f : nat) (s : st) (acc : list claim) : option (list claim) :=
  match f with
  | 0 => None
  | S f =>
    match step s with
    | Fail => None
    | Root | Step0 => Some acc
    | Out M rs l => Some ((M, rs, l) :: acc)
    | Step s' => run f s' acc
    | Step2 s1 s2 => match run f s1 acc with Some acc' => run f s2 acc' | None => None end
    end
  end.

(* Meaning of the states. *)
Definition gam (s : st) (c : rc) : Prop :=
  match s with
  | SE P a qs l => exists p ls n, mem p P /\ c = RB (a + p) ls qs n /\ N <= n + l
  | SB M p kl qs l => exists rest n, c = RB p (kl ++ rest) qs n /\ topin rest M /\ N <= n + l
  | SC M kl qs l => exists rest n, c = RC (kl ++ rest) qs n /\ topin rest M /\ N <= n + l
  end.

(* A configuration from which the head will come back: it is left of the runs  m :: rev rs. *)
Definition out_of (M : mset) (rs : list nat) (c : rc) (n : nat) : Prop :=
  exists m X ls, mem m M /\
    (c = RC ls (X ++ m :: rev rs) n \/ exists p, X <> [] /\ c = RB p ls (X ++ m :: rev rs) n).

Definition canon (x : claim) (c : rc) : Prop :=
  let '(M, rs, l) := x in gam (SC M [] (rev rs) l) c.

Definition Gam (x : claim) (c : rc) : Prop :=
  let '(M, rs, l) := x in canon x c \/ exists n, N <= n + l /\ out_of M rs c n.

Definition root : claim := (Ge 0, [], 0).

Variable Good : rc -> Prop.
Hypothesis Good_step : forall c c', Good c -> rstep c = Some c' -> Good c'.
Hypothesis Good_J : forall c, Good c -> Jn c.
Hypothesis Good_bnd : forall c, Good c -> Bnd c.

Definition reach (c c' : rc) : Prop := exists k, rsteps k c = Some c'.

Lemma reach_refl c : reach c c.
Proof. exists 0. reflexivity. Qed.

Lemma reach_step c c1 c' : rstep c = Some c1 -> reach c1 c' -> reach c c'.
Proof. intros H [k Hk]. exists (S k). cbn. rewrite H. exact Hk. Qed.

Lemma reach_trans c c1 c' : reach c c1 -> reach c1 c' -> reach c c'.
Proof.
  intros [k Hk]. revert c Hk. induction k; cbn; intros c Hk H.
  - inversion Hk; subst. exact H.
  - destruct (rstep c) eqn:E; [|discriminate]. eapply reach_step; eauto.
Qed.

Lemma reach_good c c' : reach c c' -> Good c -> Good c'.
Proof.
  intros [k Hk]. revert c Hk. induction k; cbn; intros c Hk H.
  - inversion Hk; subst. exact H.
  - destruct (rstep c) eqn:E; [|discriminate]. eauto.
Qed.

(* Every configuration in the meaning of a state is in the root claim when nothing is lost. *)
Lemma root_cover c ls qs n : c = RC ls qs n -> Good c -> N <= n -> Gam root c.
Proof.
  intros -> HG Hn. pose proof (Good_bnd _ HG) as [Hl Hq]. pose proof (Good_J _ HG) as HJ. cbn in HJ.
  unfold Gam, root.
  destruct (rev qs) as [|r rq] eqn:E.
  - left. cbn. assert (qs = []) by (destruct qs; [reflexivity | apply (f_equal (@length nat)) in E; rewrite length_rev in E; discriminate]).
    subst. exists ls, n. split; [reflexivity|]. split; [destruct ls; cbn; lia | lia].
  - right. exists n. split; [lia|]. exists r, (rev rq), ls. split; [cbn; lia|]. left.
    cbn. rewrite <- (rev_involutive qs), E. cbn. reflexivity.
Qed.

Definition res_ok (r : res) (c : rc) : Prop :=
  match r with
  | Fail => True
  | Root => Gam root c
  | Out M rs l => canon (M, rs, l) c
  | Step0 => False
  | Step s' => exists c', rstep c = Some c' /\ gam s' c'
  | Step2 s1 s2 => exists c', rstep c = Some c' /\ (gam s1 c' \/ gam s2 c')
  end.

Lemma Forall_app_l (P : nat -> Prop) a b : Forall P (a ++ b) -> Forall P b.
Proof. intro H. apply Forall_app in H. tauto. Qed.

Lemma good_next c c' : Good c -> rstep c = Some c' -> Bnd c'.
Proof. intros H E. apply Good_bnd. eapply Good_step; eassumption. Qed.

Lemma step_sound s c : gam s c -> Good c -> res_ok (step s) c.
Proof.
  intros Hg HG. pose proof (Good_J _ HG) as HJ. pose proof (Good_bnd _ HG) as HB.
  destruct s as [P a qs l | M p kl qs l | M kl qs l]; cbn [gam] in Hg.
  - (* SE *)
    destruct Hg as (p & ls & n & Hm & -> & Hn). cbn in HJ, HB. cbn [step].
    destruct qs as [|[|[|[|[|x]]]] qs'].
    + destruct a as [|[|a]]; cbn [res_ok]; auto.
      * cbn [Nat.add]. destruct (Nat.eq_dec p 1) as [->|Hp].
        -- rewrite (mem_has1 _ Hm). cbn. eexists. split; [reflexivity|]. left.
           exists ls, (S n). split; [reflexivity|]. split; [destruct ls; cbn; lia | lia].
        -- assert (Hr : rstep (RB p ls [] n) = Some (RC (p :: ls) [] n)).
           { cbn. destruct p as [|[|p]]; try reflexivity. congruence. }
           assert (Hc : gam (SC (rem1 P) [] [] l) (RC (p :: ls) [] n)).
           { exists (p :: ls), n. split; [reflexivity|]. split; [apply mem_rem1; assumption | lia]. }
           destruct (has1 P); cbn; eexists; (split; [exact Hr|]); auto.
      * eexists. split; [reflexivity|]. exists (S (S a) + p :: ls), n. split; [reflexivity|].
        split; [apply mem_shift, Hm | lia].
    + inversion HJ; congruence.
    + assert (Hc : gam (SB (shift a P) 1 [] qs' l) (RB 1 (a + p :: ls) qs' n)).
      { exists (a + p :: ls), n. split; [reflexivity|]. split; [apply mem_shift, Hm | lia]. }
      destruct (bad (shift a P)) eqn:Eb; cbn [res_ok].
      * assert (HG' : Good (RB 1 (a + p :: ls) qs' n)) by (eapply Good_step; [exact HG | reflexivity]).
        pose proof (Good_bnd _ HG') as (_ & Hl & _).
        rewrite (bad_false (a + p :: ls) (shift a P)) in Eb; [discriminate | apply mem_shift, Hm | exact Hl].
      * eexists. split; [reflexivity | exact Hc].
    + destruct qs' as [|[|[|y]] qs'].
      * destruct (l <? N) eqn:El; cbn [res_ok]; auto. apply Nat.ltb_lt in El.
        destruct n as [|n]; [lia|]. eexists. split; [reflexivity|].
        exists (4 + a + p :: ls), n. split; [reflexivity|]. split; [apply (mem_shift (4 + a)), Hm | lia].
      * inversion HJ as [|? ? _ HJ']; inversion HJ'; congruence.
      * cbn [res_ok]. eexists. split; [reflexivity|].
        exists (4 + a + p :: ls), n. split; [reflexivity|]. split; [apply (mem_shift (4 + a)), Hm | lia].
      * cbn [res_ok]. eexists. split; [reflexivity|]. exists p, ls, n. auto.
    + cbn [res_ok]. eexists. split; [reflexivity|]. exists p, ls, n. auto.
    + assert (Hc : gam (SB (shift (2 + a) P) 0 [] (S x :: qs') l) (RB 0 (2 + a + p :: ls) (S x :: qs') n)).
      { exists (2 + a + p :: ls), n. split; [reflexivity|]. split; [apply (mem_shift (2 + a)), Hm | lia]. }
      destruct (bad (shift (2 + a) P)) eqn:Eb; cbn [res_ok].
      * assert (HG' : Good (RB 0 (2 + a + p :: ls) (S x :: qs') n)) by (eapply Good_step; [exact HG | reflexivity]).
        pose proof (Good_bnd _ HG') as (_ & Hl & _).
        rewrite (bad_false (2 + a + p :: ls) (shift (2 + a) P)) in Eb; [discriminate | apply (mem_shift (2 + a)), Hm | exact Hl].
      * eexists. split; [reflexivity | exact Hc].
  - (* SB *)
    destruct Hg as (rest & n & -> & Ht & Hn). cbn in HJ. clear HB.
    cbn [step].
    destruct qs as [|[|[|[|[|x]]]] qs'].
    + destruct p as [|[|p]]; cbn [res_ok]; (eexists; split; [reflexivity|]).
      * exists rest, n. auto.
      * exists rest, (S n). split; [reflexivity|]. split; [assumption | lia].
      * exists rest, n. auto.
    + inversion HJ; congruence.
    + cbn [res_ok]. eexists. split; [reflexivity|]. exists rest, n. auto.
    + destruct qs' as [|[|[|y]] qs'].
      * destruct (l <? N) eqn:El; cbn [res_ok]; auto. apply Nat.ltb_lt in El.
        destruct n as [|n]; [lia|].
        destruct (17 <? p) eqn:Ep; cbn [res_ok].
        -- apply Nat.ltb_lt in Ep. pose proof (good_next _ _ HG eq_refl) as HB'. cbn in HB'.
           destruct HB' as [HB' _]. inversion HB'; lia.
        -- eexists. split; [reflexivity|]. exists rest, n. split; [reflexivity|]. split; [assumption | lia].
      * inversion HJ as [|? ? _ HJ']; inversion HJ'; congruence.
      * destruct (17 <? p) eqn:Ep; cbn [res_ok].
        -- apply Nat.ltb_lt in Ep. pose proof (good_next _ _ HG eq_refl) as HB'. cbn in HB'.
           destruct HB' as [HB' _]. inversion HB'; lia.
        -- eexists. split; [reflexivity|]. exists rest, n. auto.
      * destruct (17 <? p) eqn:Ep; cbn [res_ok].
        -- apply Nat.ltb_lt in Ep. pose proof (good_next _ _ HG eq_refl) as HB'. cbn in HB'. lia.
        -- eexists. split; [reflexivity|]. exists rest, n. auto.
    + destruct (17 <? p) eqn:Ep; cbn [res_ok].
      * apply Nat.ltb_lt in Ep. pose proof (good_next _ _ HG eq_refl) as HB'. cbn in HB'. lia.
      * eexists. split; [reflexivity|]. exists rest, n. auto.
    + destruct (19 <? p) eqn:Ep; cbn [res_ok].
      * apply Nat.ltb_lt in Ep. pose proof (good_next _ _ HG eq_refl) as HB'. cbn in HB'.
        destruct HB' as (_ & HB' & _). inversion HB'; lia.
      * eexists. split; [reflexivity|]. exists rest, n. auto.
  - (* SC *)
    destruct Hg as (rest & n & -> & Ht & Hn). cbn [step].
    destruct l as [|l'].
    { cbn [res_ok]. eapply root_cover; [reflexivity | exact HG | lia]. }
    remember (S l') as l.
    destruct kl as [|[|[|r]] kl'].
    + destruct (bad M) eqn:Eb; cbn [res_ok].
      * cbn in HB. destruct HB as [Hl _]. rewrite (bad_false rest M) in Eb; [discriminate | assumption | assumption].
      * cbn. rewrite rev_involutive. exists rest, n. auto.
    + destruct kl' as [|q kl']; cbn [res_ok].
      * destruct rest as [|q rest]; cbn in Ht; (eexists; split; [reflexivity|]).
        -- exists 2, (@nil nat), n. split; [apply (mem_shift 2 0), Ht | auto].
        -- exists (2 + q), rest, n. split; [apply (mem_shift 2), Ht | auto].
      * destruct (19 <? q) eqn:Ep; cbn [res_ok].
        -- apply Nat.ltb_lt in Ep. pose proof (good_next _ _ HG eq_refl) as HB'. cbn in HB'. lia.
        -- eexists. split; [reflexivity|]. exists rest, n. auto.
    + destruct qs as [|q0 qs]; cbn [res_ok]; (eexists; split; [reflexivity|]).
      * exists rest, (S n). split; [reflexivity|]. split; [assumption | lia].
      * exists rest, n. auto.
    + cbn [res_ok]. eexists. split; [reflexivity|]. exists rest, n. auto.
Qed.

Lemma run_sound f : forall s acc outs, run f s acc = Some outs ->
  incl acc outs /\
  forall c, gam s c -> Good c ->
    exists c', reach c c' /\ (Gam root c' \/ exists o, In o outs /\ canon o c').
Proof.
  induction f; intros s acc outs; cbn [run]; [discriminate|].
  destruct (step s) as [s' | s1 s2 | | M rs l | |] eqn:Es.
  - (* Step *)
    intro H. destruct (IHf _ _ _ H) as [Hi Hr]. split; [exact Hi|].
    intros c Hg HG. pose proof (step_sound s c Hg HG) as Hs. rewrite Es in Hs.
    destruct Hs as (c1 & E1 & Hg1).
    destruct (Hr c1 Hg1 (Good_step _ _ HG E1)) as (c' & Hre & Hc').
    exists c'. split; [eapply reach_step; eassumption | exact Hc'].
  - (* Step2 *)
    destruct (run f s1 acc) as [acc'|] eqn:E1'; [|discriminate]. intro H.
    destruct (IHf _ _ _ E1') as [Hi1 Hr1]. destruct (IHf _ _ _ H) as [Hi2 Hr2].
    split; [eapply incl_tran; eassumption|].
    intros c Hg HG. pose proof (step_sound s c Hg HG) as Hs. rewrite Es in Hs.
    destruct Hs as (c1 & E1 & [Hg1|Hg2]).
    + destruct (Hr1 c1 Hg1 (Good_step _ _ HG E1)) as (c' & Hre & [Hc'|(o & Ho & Hc')]).
      * exists c'. split; [eapply reach_step; eassumption | left; exact Hc'].
      * exists c'. split; [eapply reach_step; eassumption | right; exists o; auto].
    + destruct (Hr2 c1 Hg2 (Good_step _ _ HG E1)) as (c' & Hre & Hc').
      exists c'. split; [eapply reach_step; eassumption | exact Hc'].
  - (* Step0 *)
    intro H; inversion H; subst. split; [apply incl_refl|].
    intros c Hg HG. pose proof (step_sound s c Hg HG) as Hs. rewrite Es in Hs. destruct Hs.
  - (* Out *)
    intro H; inversion H; subst. split; [apply incl_tl, incl_refl|].
    intros c Hg HG. pose proof (step_sound s c Hg HG) as Hs. rewrite Es in Hs.
    exists c. split; [apply reach_refl|]. right. exists (M, rs, l). split; [left; reflexivity | exact Hs].
  - (* Root *)
    intro H; inversion H; subst. split; [apply incl_refl|].
    intros c Hg HG. pose proof (step_sound s c Hg HG) as Hs. rewrite Es in Hs.
    exists c. split; [apply reach_refl | left; exact Hs].
  - discriminate.
Qed.

(* The head is left of the runs  m :: rev rs  and has not touched them. *)
Lemma out_step M rs l c n : out_of M rs c n -> Jn c -> Bnd c -> N <= n + l ->
  exists c1, rstep c = Some c1 /\
    (out_of M rs c1 n \/
     exists m, mem m M /\ m <= 21 /\
       (gam (SE (Ge 1) 0 (m :: rev rs) l) c1 \/
        (exists m', m = S (S m') /\ gam (SE (Ge 4) 0 (S m' :: rev rs) l) c1) \/
        (m = 1 /\ canon (Ge 4, rs, l) c1))).
Proof.
  intros (m & X & ls & Hm & [->|(p & HX & ->)]) HJ HB Hn; cbn in HJ, HB.
  - (* state C, going left *)
    assert (Hle : m <= 21).
    { destruct HB as [_ Hq]. apply Forall_app_l in Hq. inversion Hq; assumption. }
    assert (Hq : exists q0 qs0, X ++ m :: rev rs = q0 :: qs0) by (destruct X; cbn; eauto).
    destruct Hq as (q0 & qs0 & Eq0).
    assert (Hout : forall ls' y, out_of M rs (RC ls' (y :: X ++ m :: rev rs) n) n).
    { intros ls' y. exists m, (y :: X), ls'. split; [exact Hm | left; reflexivity]. }
    assert (Harr : forall p ls', 1 <= p -> exists c1, Some (RB p ls' (X ++ m :: rev rs) n) = Some c1 /\
      (out_of M rs c1 n \/ exists m0, mem m0 M /\ m0 <= 21 /\
         (gam (SE (Ge 1) 0 (m0 :: rev rs) l) c1 \/
          (exists m', m0 = S (S m') /\ gam (SE (Ge 4) 0 (S m' :: rev rs) l) c1) \/
          (m0 = 1 /\ canon (Ge 4, rs, l) c1)))).
    { intros p ls' Hp. eexists. split; [reflexivity|]. destruct X as [|x X].
      - right. exists m. split; [exact Hm|]. split; [exact Hle|]. left. exists p, ls', n. cbn. auto.
      - left. exists m, (x :: X), ls'. split; [exact Hm|]. right. exists p. split; [discriminate | reflexivity]. }
    destruct ls as [|[|[|r]] ls].
    + cbn [rstep]. apply Harr. lia.
    + destruct ls as [|q ls]; cbn [rstep]; apply Harr; lia.
    + cbn [rstep]. rewrite Eq0. eexists. split; [reflexivity|]. left. rewrite <- Eq0. apply Hout.
    + cbn [rstep]. eexists. split; [reflexivity|]. left. apply Hout.
  - (* state B, going right *)
    destruct X as [|x X]; [congruence|]. clear HX. cbn [app] in *.
    assert (Hle : m <= 21).
    { destruct HB as (_ & _ & Hq). cbn in Hq. apply Forall_app_l in Hq. inversion Hq; assumption. }
    assert (Harr : forall p ls', 1 <= p -> exists c1, Some (RB p ls' (X ++ m :: rev rs) n) = Some c1 /\
      (out_of M rs c1 n \/ exists m0, mem m0 M /\ m0 <= 21 /\
         (gam (SE (Ge 1) 0 (m0 :: rev rs) l) c1 \/
          (exists m', m0 = S (S m') /\ gam (SE (Ge 4) 0 (S m' :: rev rs) l) c1) \/
          (m0 = 1 /\ canon (Ge 4, rs, l) c1)))).
    { intros p' ls' Hp. eexists. split; [reflexivity|]. destruct X as [|x' X].
      - right. exists m. split; [exact Hm|]. split; [exact Hle|]. left. exists p', ls', n. cbn. auto.
      - left. exists m, (x' :: X), ls'. split; [exact Hm|]. right. exists p'. split; [discriminate | reflexivity]. }
    destruct x as [|[|[|[|x]]]].
    + inversion HJ; congruence.
    + cbn [rstep]. apply Harr. lia.
    + destruct X as [|y X]; cbn [app] in *.
      * (* the run after the 2 is m *)
        destruct m as [|[|m']].
        -- inversion HJ as [|? ? _ HJ']; inversion HJ'; congruence.
        -- cbn [rstep]. eexists. split; [reflexivity|]. right. exists 1. split; [exact Hm|]. split; [lia|].
           right. right. split; [reflexivity|]. cbn.
           exists (4 + p :: ls), n. split; [reflexivity|]. split; [cbn; lia | exact Hn].
        -- cbn [rstep]. eexists. split; [reflexivity|]. right. exists (S (S m')). split; [exact Hm|]. split; [exact Hle|].
           right. left. exists m'. split; [reflexivity|]. exists (4 + p), ls, n. cbn. split; [lia | auto].
      * destruct y as [|[|y]].
        -- inversion HJ as [|? ? _ HJ']; inversion HJ'; congruence.
        -- cbn [rstep]. eexists. split; [reflexivity|]. left.
           exists m, X, (4 + p :: ls). split; [exact Hm | left; reflexivity].
        -- cbn [rstep]. eexists. split; [reflexivity|]. left.
           exists m, (S y :: X), ls. split; [exact Hm|]. right. exists (4 + p). split; [discriminate | reflexivity].
    + cbn [rstep]. apply Harr. lia.
    + cbn [rstep]. eexists. split; [reflexivity|]. left.
      exists m, (S x :: X), (S (S p) :: ls). split; [exact Hm|]. right. exists 0. split; [discriminate | reflexivity].
Qed.

(* The head is just right of the run in M. *)
Lemma canon_step M rs l c : canon (M, rs, l) c ->
  exists c1, rstep c = Some c1 /\
    ((exists n, N <= n + l /\ out_of M rs c1 n) \/
     (mem 0 M /\ gam (SE (Ge 2) 0 (rev rs) l) c1) \/
     (mem 1 M /\ rs = [] /\ canon (Ge 0, [], pred l) c1)).
Proof.
  cbn. intros (rest & n & -> & Ht & Hn).
  destruct rest as [|[|[|r]] rest]; cbn in Ht.
  - eexists. split; [reflexivity|]. right. left. split; [exact Ht|]. exists 2, (@nil nat), n. cbn. split; [lia | auto].
  - destruct rest as [|q rest]; (eexists; split; [reflexivity|]); right; left; (split; [exact Ht|]).
    + exists 2, (@nil nat), n. cbn. split; [lia | auto].
    + exists (2 + q), rest, n. cbn. split; [lia | auto].
  - destruct (rev rs) as [|q0 qs0] eqn:E.
    + eexists. split; [reflexivity|]. right. right. split; [exact Ht|].
      assert (rs = []) by (destruct rs; [reflexivity | apply (f_equal (@length nat)) in E; rewrite length_rev in E; discriminate]).
      split; [assumption|]. cbn. exists rest, (S n). split; [reflexivity|]. split; [destruct rest; cbn; lia | lia].
    + eexists. split; [reflexivity|]. left. exists n. split; [exact Hn|].
      exists 1, (@nil nat), rest. split; [exact Ht|]. left. rewrite E. reflexivity.
  - eexists. split; [reflexivity|]. left. exists n. split; [exact Hn|].
    exists (S (S r)), (@nil nat), rest. split; [exact Ht | left; reflexivity].
Qed.

(* What follows from a claim: every way in which the head can come to its runs. *)
Definition arrive1 (f : nat) (m : nat) (rs qs : list nat) (l : nat) (acc : list claim) : option (list claim) :=
  match m with
  | 0 => run f (SE (Ge 2) 0 qs l) acc
  | 1 => match run f (SE (Ge 1) 0 (1 :: qs) l) acc with
         | None => None
         | Some acc' => Some ((Ge 4, rs, l) :: match rs with [] => (Ge 0, [], pred l) :: acc' | _ => acc' end)
         end
  | S (S m') => match run f (SE (Ge 1) 0 (m :: qs) l) acc with
                | None => None
                | Some acc' => run f (SE (Ge 4) 0 (S m' :: qs) l) acc'
                end
  end.

Fixpoint succl (f : nat) (rs qs : list nat) (l : nat) (ms : list nat) (acc : list claim) : option (list claim) :=
  match ms with
  | [] => Some acc
  | m :: ms' => match arrive1 f m rs qs l acc with
                | None => None
                | Some acc' => succl f rs qs l ms' acc'
                end
  end.

Definition elems (M : mset) : list nat :=
  match M with Ge lo => seq lo (22 - lo) | Eq q => if q <=? 21 then [q] else [] end.

Definition succ (f : nat) (x : claim) : option (list claim) :=
  let '(M, rs, l) := x in succl f rs (rev rs) l (elems M) [].

Lemma mem_elems m M : mem m M -> m <= 21 -> In m (elems M).
Proof.
  destruct M; unfold mem, elems; intros H1 H2.
  - apply in_seq. lia.
  - subst. replace (q <=? 21) with true by (symmetry; apply Nat.leb_le; lia). left. reflexivity.
Qed.

Lemma arrive1_incl f m rs qs l acc outs : arrive1 f m rs qs l acc = Some outs -> incl acc outs.
Proof.
  destruct m as [|[|m']]; cbn [arrive1].
  - intro H. apply (run_sound _ _ _ _ H).
  - destruct (run f (SE (Ge 1) 0 (1 :: qs) l) acc) as [acc'|] eqn:E; [|discriminate].
    intro H; inversion H; subst. apply incl_tl. destruct rs; [apply incl_tl|]; apply (run_sound _ _ _ _ E).
  - destruct (run f (SE (Ge 1) 0 (S (S m') :: qs) l) acc) as [acc'|] eqn:E; [|discriminate].
    intro H. eapply incl_tran; [apply (run_sound _ _ _ _ E) | apply (run_sound _ _ _ _ H)].
Qed.

Lemma succl_spec f rs qs l ms : forall acc outs, succl f rs qs l ms acc = Some outs ->
  incl acc outs /\
  forall m, In m ms -> exists a o, arrive1 f m rs qs l a = Some o /\ incl o outs.
Proof.
  induction ms as [|m0 ms IH]; intros acc outs; cbn [succl].
  - intro H; inversion H; subst. split; [apply incl_refl | intros m []].
  - destruct (arrive1 f m0 rs qs l acc) as [acc'|] eqn:E; [|discriminate]. intro H.
    destruct (IH _ _ H) as [Hi Hm]. split.
    + eapply incl_tran; [eapply arrive1_incl, E | exact Hi].
    + intros m [<-|Hin]; [exists acc, acc'; auto | auto].
Qed.

Definition lands (outs : list claim) (c : rc) : Prop :=
  exists c', reach c c' /\ (Gam root c' \/ exists o, In o outs /\ canon o c').

Lemma lands_incl o1 o2 c : incl o1 o2 -> lands o1 c -> lands o2 c.
Proof.
  intros Hi (c' & Hr & [H|(o & Ho & Hc)]); exists c'; (split; [exact Hr|]); [left; exact H | right; exists o; auto].
Qed.

Lemma succ_sound f x outs c : succ f x = Some outs -> Gam x c -> Good c ->
  exists c1, rstep c = Some c1 /\ (Gam x c1 \/ lands outs c1).
Proof.
  destruct x as [[M rs] l]. unfold succ. intros Hs Hg HG.
  destruct (succl_spec _ _ _ _ _ _ _ Hs) as [_ Hms].
  pose proof (Good_J _ HG) as HJ. pose proof (Good_bnd _ HG) as HB.
  assert (Harr : forall m c1, mem m M -> m <= 21 -> Good c1 ->
     (gam (SE (Ge 1) 0 (m :: rev rs) l) c1 \/
        (exists m', m = S (S m') /\ gam (SE (Ge 4) 0 (S m' :: rev rs) l) c1) \/
        (m = 1 /\ canon (Ge 4, rs, l) c1)) -> lands outs c1).
  { intros m c1 Hm Hle HG1 Hc. destruct (Hms m (mem_elems _ _ Hm Hle)) as (a & o & Ha & Hio).
    apply (lands_incl o outs _ Hio).
    destruct Hc as [Hc|[(m' & -> & Hc)|[-> Hc]]].
    - destruct m as [|[|m']]; cbn [arrive1] in Ha.
      + destruct Hc as (p & ls & n & _ & Hc & _). pose proof (Good_J _ HG1) as HJ1. rewrite Hc in HJ1.
        cbn in HJ1. inversion HJ1; congruence.
      + destruct (run f (SE (Ge 1) 0 (1 :: rev rs) l) a) as [acc'|] eqn:E; [|discriminate].
        inversion Ha; subst. destruct (run_sound _ _ _ _ E) as [_ Hr].
        apply (lands_incl acc'); [|apply (Hr c1 Hc HG1)].
        apply incl_tl. destruct rs; [apply incl_tl|]; apply incl_refl.
      + destruct (run f (SE (Ge 1) 0 (S (S m') :: rev rs) l) a) as [acc'|] eqn:E; [|discriminate].
        destruct (run_sound _ _ _ _ E) as [_ Hr]. destruct (run_sound _ _ _ _ Ha) as [Hi _].
        apply (lands_incl acc' o _ Hi). apply (Hr c1 Hc HG1).
    - cbn [arrive1] in Ha.
      destruct (run f (SE (Ge 1) 0 (S (S m') :: rev rs) l) a) as [acc'|] eqn:E; [|discriminate].
      destruct (run_sound _ _ _ _ Ha) as [_ Hr]. apply (Hr c1 Hc HG1).
    - cbn [arrive1] in Ha.
      destruct (run f (SE (Ge 1) 0 (1 :: rev rs) l) a) as [acc'|] eqn:E; [|discriminate].
      inversion Ha; subst. exists c1. split; [apply reach_refl|]. right.
      exists (Ge 4, rs, l). split; [left; reflexivity | exact Hc]. }
  destruct Hg as [Hc|(n & Hn & Ho)].
  - (* canonical *)
    destruct (canon_step _ _ _ _ Hc) as (c1 & E1 & H1). exists c1. split; [exact E1|].
    pose proof (Good_step _ _ HG E1) as HG1.
    destruct H1 as [Hout|[[H0 Hg0]|[H1 [-> Hc1]]]].
    + left. right. exact Hout.
    + right. destruct (Hms 0 (mem_elems _ _ H0 ltac:(lia))) as (a & o & Ha & Hio).
      apply (lands_incl o outs _ Hio). cbn [arrive1] in Ha.
      destruct (run_sound _ _ _ _ Ha) as [_ Hr]. apply (Hr c1 Hg0 HG1).
    + right. destruct (Hms 1 (mem_elems _ _ H1 ltac:(lia))) as (a & o & Ha & Hio).
      apply (lands_incl o outs _ Hio). cbn [arrive1] in Ha.
      destruct (run f (SE (Ge 1) 0 (1 :: rev []) l) a) as [acc'|] eqn:E; [|discriminate].
      inversion Ha; subst. exists c1. split; [apply reach_refl|]. right.
      exists (Ge 0, @nil nat, pred l). split; [right; left; reflexivity | exact Hc1].
  - (* outside *)
    destruct (out_step _ _ l _ _ Ho HJ HB Hn) as (c1 & E1 & H1). exists c1. split; [exact E1|].
    pose proof (Good_step _ _ HG E1) as HG1.
    destruct H1 as [Hout|(m & Hm & Hle & Hc)].
    + left. right. exists n. auto.
    + right. apply (Harr m c1 Hm Hle HG1 Hc).
Qed.

(* One claim says no more than another. *)
Definition memb (r : nat) (M : mset) : bool :=
  match M with Ge b => b <=? r | Eq q => r =? q end.
Definition sub (Mo Mz : mset) : bool :=
  match Mo, Mz with
  | Ge a, Ge b => b <=? a
  | Eq q, Ge b => b <=? q
  | Eq q, Eq q' => q =? q'
  | Ge _, Eq _ => false
  end.
Fixpoint pre (rsz rso : list nat) (Mz Mo : mset) : bool :=
  match rsz, rso with
  | [], [] => sub Mo Mz
  | [], r :: _ => memb r Mz
  | a :: rsz', b :: rso' => (a =? b) && pre rsz' rso' Mz Mo
  | _ :: _, [] => false
  end.
Definition covers (z o : claim) : bool :=
  let '(Mz, rsz, lz) := z in let '(Mo, rso, lo) := o in (lo <=? lz) && pre rsz rso Mz Mo.

Lemma memb_mem r M : memb r M = true -> mem r M.
Proof. destruct M; unfold memb, mem; intro H; [apply Nat.leb_le in H | apply Nat.eqb_eq in H]; lia. Qed.

Lemma sub_mem Mo Mz m : sub Mo Mz = true -> mem m Mo -> mem m Mz.
Proof.
  destruct Mo, Mz; unfold sub, mem; intros H Hm; try discriminate;
    try (apply Nat.leb_le in H); try (apply Nat.eqb_eq in H); lia.
Qed.

Lemma pre_spec Mz Mo rsz : forall rso, pre rsz rso Mz Mo = true ->
  (rso = rsz /\ sub Mo Mz = true) \/ (exists r t, rso = rsz ++ r :: t /\ memb r Mz = true).
Proof.
  induction rsz as [|a rsz IH]; intros [|b rso]; cbn [pre]; intro H.
  - left. auto.
  - right. exists b, rso. auto.
  - discriminate.
  - apply andb_true_iff in H. destruct H as [H1 H2]. apply Nat.eqb_eq in H1. subst.
    destruct (IH _ H2) as [[-> Hs]|(r & t & -> & Hr)].
    + left. auto.
    + right. exists r, t. auto.
Qed.

Lemma covers_sound z o c : covers z o = true -> canon o c -> Gam z c.
Proof.
  destruct z as [[Mz rsz] lz], o as [[Mo rso] lo]. unfold covers. intro H.
  apply andb_true_iff in H. destruct H as [Hl Hp]. apply Nat.leb_le in Hl.
  cbn. intros (rest & n & -> & Ht & Hn).
  destruct (pre_spec _ _ _ _ Hp) as [[-> Hs]|(r & t & -> & Hr)].
  - left. exists rest, n. split; [reflexivity|]. split; [|lia].
    destruct rest; cbn in *; eapply sub_mem; eassumption.
  - right. exists n. split; [lia|]. exists r, (rev t), rest. split; [apply memb_mem, Hr|]. left.
    rewrite rev_app_distr. cbn. rewrite <- app_assoc. reflexivity.
Qed.

(* A set of claims that is closed: whatever follows from one of its claims is covered by one of them. *)
Section Closed.
Variable F : claim -> Prop.
Variable f : nat.
Hypothesis F_root : F root.
Hypothesis F_closed : forall x, F x -> exists outs, succ f x = Some outs /\
  forall o, In o outs -> snd o = 0 \/ exists z, F z /\ covers z o = true.

Definition InvF (c : rc) : Prop := Good c /\ exists x, F x /\ Gam x c.

Theorem closed_step c : InvF c -> exists c1, rstep c = Some c1 /\ exists c', reach c1 c' /\ InvF c'.
Proof.
  intros [HG (x & Hx & Hg)]. destruct (F_closed x Hx) as (outs & Hs & Hcov).
  destruct (succ_sound _ _ _ _ Hs Hg HG) as (c1 & E1 & H1). exists c1. split; [exact E1|].
  pose proof (Good_step _ _ HG E1) as HG1.
  destruct H1 as [Hg1|(c' & Hr & H')].
  - exists c1. split; [apply reach_refl|]. split; [exact HG1|]. exists x. auto.
  - exists c'. split; [exact Hr|]. pose proof (reach_good _ _ Hr HG1) as HG'. split; [exact HG'|].
    destruct H' as [Hroot|(o & Ho & Hc)].
    + exists root. auto.
    + destruct (Hcov o Ho) as [Hz|(z & Hz & Hcz)].
      * exists root. split; [exact F_root|]. destruct o as [[Mo rso] lo]. cbn in Hz. subst.
        cbn in Hc. destruct Hc as (rest & n & -> & _ & Hn).
        eapply root_cover; [reflexivity | exact HG' | lia].
      * exists z. split; [exact Hz | eapply covers_sound; eassumption].
Qed.

End Closed.

End Claims.
End C726.
