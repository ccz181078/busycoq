From BusyCoq Require Import W28Defs W28Sparse W28Prefix.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition term : Type := (bool * Z)%type.

Definition term_val (t : term) : Z := if fst t then 2 ^ snd t else - 2 ^ snd t.

Definition terms_sum (l : list term) : Z :=
  fold_right (fun t a => term_val t + a) 0 l.

Definition terms_ok (l : list term) : Prop := Forall (fun t => 0 <= snd t) l.

Definition omega_le (x : Z) (n : nat) : Prop :=
  exists l, (length l <= n)%nat /\ terms_ok l /\ terms_sum l = x.

Definition L0 : Z := 15546348936670800582926032451279.
Definition K0 : Z := 23319523405006200874389048676890.
Definition ones0 : Z := 8742546176177142889167185949213.

Lemma init_reading0 :
  exists w, reading 0 = Some w /\ st_aux w = false /\ st_h w = mark_S /\
    st_L w = L0 /\ st_K w = K0.
Proof.
  destruct W28_origin as (z & R & A & H & L & K & _).
  exists z. repeat (split; [assumption|]). assumption.
Qed.

Lemma init_x0_range w :
  reading 0 = Some w -> 2 ^ (L0 - 4) <= st_x w < 2 ^ L0.
Proof.
  intros Hw. destruct W28_origin as (z & R & _ & _ & L & _).
  destruct W28_origin_bounds as (y & Ry & _ & _ & _ & B).
  rewrite Hw in R, Ry. apply some_injective in R, Ry. subst z y.
  rewrite L in B. exact B.
Qed.

Lemma init_x0_ones w :
  reading 0 = Some w -> pi_t (9999 * L0 / 10000) (st_x w) = ones0.
Proof.
  intros Hw. destruct W28_origin as (z & R & _ & _ & L & _ & P).
  rewrite Hw in R. apply some_injective in R. subst z.
  rewrite L in P. exact P.
Qed.

Lemma init_x0_terms w :
  reading 0 = Some w ->
  exists l, (length l <= 1000)%nat /\ Forall (fun t => 0 <= snd t <= L0) l /\
    terms_sum l = st_x w.
Proof.
  intros Hw. destruct W28_origin as (z & R & _ & _ & L & _).
  destruct W28_origin_terms as (y & l & Ry & Hlen & Hpos & Hx).
  rewrite Hw in R, Ry. apply some_injective in R, Ry. subst z y.
  rewrite L in Hpos. exists l.
  split; [exact Hlen|]. split; [exact Hpos|]. symmetry. exact Hx.
Qed.

Lemma init_readings i :
  (i < 100)%nat ->
  exists w w' r, reading i = Some w /\ reading (S i) = Some w' /\
    st_r w = Some r /\ r < 1000.
Proof.
  intros Hi.
  destruct (W28_prefix_window i) as (w & r & c & R & Sr & Hr & _); [lia|].
  destruct (W28_prefix_window (S i)) as (w' & r' & c' & R' & _); [lia|].
  exists w, w', r. repeat (split; [assumption|]). assumption.
Qed.

Lemma init_positions i :
  (i <= 100)%nat -> exists c, pos_C i = Some c /\ Z.abs c < 1000.
Proof.
  intros Hi. destruct (W28_prefix_window i Hi) as (w & r & c & _ & _ & _ & C & B).
  exists c. split; assumption.
Qed.

Lemma init_C100 : pos_C 100 = Some 104.
Proof.
  destruct W28_reading_100 as (z & l & _ & _ & _ & C & _). exact C.
Qed.

Lemma init_reading100 :
  exists w, reading 100 = Some w /\ st_aux w = false /\ st_h w = mark_blank.
Proof.
  destruct W28_reading_100 as (z & l & R & A & H & _).
  exists z. repeat (split; [assumption|]). assumption.
Qed.

Lemma init_omega i w :
  (i <= 100)%nat -> reading i = Some w -> omega_le (st_x w) 1000.
Proof.
  intros Hi Hw.
  destruct (W28_prefix_terms i Hi) as (z & lA & lx & R & _ & _ & _ & Hlen & Hpos & Hx).
  rewrite Hw in R. apply some_injective in R. subst z.
  exists lx. split; [exact Hlen|]. split; [exact Hpos|]. symmetry. exact Hx.
Qed.

Lemma init_omega100 w :
  reading 100 = Some w -> omega_le (st_x w) 689.
Proof.
  intros Hw.
  destruct W28_reading_100 as (z & l & R & _ & _ & _ & Hlen & Hpos & Hx).
  rewrite Hw in R. apply some_injective in R. subst z.
  exists l. split; [change term with (bool * Z)%type; rewrite Hlen; apply le_n|]. split; [exact Hpos|]. symmetry. exact Hx.
Qed.
