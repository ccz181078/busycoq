(** * The carry counter behind the first level (port of [lean/Carry.lean])

    A level is [enc a b = (110)^a 11 (100)^b], a list of levels [encs].  A carry enters a level list from the left
    in state [A].  Every level with [b = 0] or [b = 1] (and [a >= 6]) is crossed and left in a "Z form"; the first
    level with [b >= 2] ticks and the head turns back in state [C].  On the way back each crossed level is restored,
    right to left; the head arrives from the right with a signal ([Sig]) and each left step ([lstep]) finishes the
    level to its right and leaves the current one as a signal. *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat.
From BusyCoq Require Import H112769_Base H112769_Macro H112769_CarryRules.
Set Default Goal Selector "!".
Open Scope nat_scope.

(** A level [(110)^a 11 (100)^b] in front of [R]. *)
Definition enc (a b : nat) (R : Tape) : Tape := rep a W (S1 >> S1 >> rep b V R).

(** A list of levels in front of [R]. *)
Fixpoint encs (Ls : list (nat * nat)) (R : Tape) : Tape :=
  match Ls with
  | [] => R
  | (a, b) :: Ls => enc a b (encs Ls R)
  end.

(** A crossed level: [(false, c)] is [(c + 6, 0)], [(true, c)] is [(c + 6, 1)]. *)
Definition zlev (z : bool * nat) : nat * nat :=
  match z with
  | (false, c) => (c + 6, 0)
  | (true, c) => (c + 6, 1)
  end.

(** The Z form a crossed level is left in (left tape, nearest cell first). *)
Definition Zl (z : bool * nat) (X : Tape) : Tape :=
  match z with
  | (false, c) => S0 >> S1 >> S0 >> S0 >> rep (5 + c) [S1; S0; S0] (S0 >> X)
  | (true, c) => S0 >> S1 >> S0 >> S0 >> S1 >> S0 >> rep (5 + c) [S0; S1; S0] (S0 >> S1 >> X)
  end.

(** The signal the head brings back from the right. *)
Inductive Sig := SC | Bv (n : nat) | Bz (n : nat).

(** The tape right of the head for a signal, in front of the finished levels [F]. *)
Definition stape (s : Sig) (F : Tape) : Tape :=
  match s with
  | SC => F
  | Bv n => S1 >> S0 >> rep n V F
  | Bz n => S0 >> S0 >> rep n V F
  end.

(** The head's state for a signal. *)
Definition sst (s : Sig) : state := match s with SC => C | _ => B end.

#[export] Hint Unfold enc stape sst : tdefs.

(** One left step: the signal and finished levels before and after crossing the level [z] back. *)
Definition lstep (z : bool * nat) (s : Sig * list (nat * nat)) : Sig * list (nat * nat) :=
  match z, s with
  | (false, c), (SC, Fs) => (Bz (c + 6), Fs)
  | (true, c), (SC, Fs) => (Bv (c + 7), Fs)
  | (false, c), (Bv (S n), Fs) => (Bv (c + 5), (2, n) :: Fs)
  | (true, c), (Bv n, Fs) => (SC, (c + 6, 0) :: (0, n + 1) :: Fs)
  | (false, c), (Bz (S (S (S (S (S (S n)))))), Fs) => (Bv (c + 5), (6, n + 1) :: Fs)
  | (true, c), (Bz (S n), Fs) => (SC, (c + 6, 0) :: (0, 0) :: (0, 0) :: (0, 0) :: (0, n) :: Fs)
  | _, s => s
  end.

Lemma enc_head : forall a b R, exists T, enc a b R = S1 >> T.
Proof. intros [| a] b R; eexists; reflexivity. Qed.

Lemma encs_head : forall f Fs R, exists T, encs (f :: Fs) R = S1 >> T.
Proof. intros [a b] Fs R. apply enc_head. Qed.

(** The signals that occur. *)
Definition Good (s : Sig * list (nat * nat)) (R : Tape) : Prop :=
  match s with
  | (SC, Fs) => exists T, encs Fs R = S1 >> T
  | (Bv n, _) => 1 <= n
  | (Bz n, _) => 6 <= n
  end.

Lemma good_lstep : forall z s R, Good s R -> Good (lstep z s) R.
Proof.
  intros [b c] [σ Fs] R h. destruct b, σ as [| n | n]; simpl in h |- *.
  - lia.
  - apply enc_head.
  - destruct n as [| [| [| [| [| [| n]]]]]]; simpl; try apply enc_head; lia.
  - lia.
  - destruct n as [| n]; simpl; [lia | lia].
  - destruct n as [| [| [| [| [| [| n]]]]]]; simpl; lia.
Qed.

Lemma rotV : forall n s, S1 >> S0 >> rep n [S0; S1; S0] (S0 >> s) = S1 >> S0 >> S0 >> rep n V s.
Proof. intros. rewrite <- rep_out3. exact (rep_rotate n [S1; S0] [S0; S1; S0] V eq_refl (S0 >> s)). Qed.

(** ** The pieces in these words *)

Lemma rpass : forall z X R, X {{A}}> enc (fst (zlev z)) (snd (zlev z)) R -->+ Zl z X {{A}}> R.
Proof.
  intros [[|] c] X R; simpl.
  - pose proof (rp1 c X R) as h. conv h.
  - pose proof (rp0 c X R) as h. conv h.
Qed.

Lemma tickG : forall a b X R, X {{A}}> enc (a + 1) (b + 2) R -->+ X {{C}}> enc (a + 3) b R.
Proof. intros. pose proof (tG a b X R) as h. conv h. Qed.

Lemma tickO : forall b X R, X {{A}}> enc 0 (b + 2) R -->+ X {{C}}> enc 2 b R.
Proof. intros. pose proof (tO b X R) as h. conv h. Qed.

Lemma tickQ : forall b X R,
  X {{A}}> encs [(0, 0); (0, 0); (0, 0); (0, b + 4)] R -->+ X {{C}}> enc 6 b R.
Proof. intros. pose proof (tQ b X R) as h. cbn [encs]. conv h. Qed.

Lemma lpass : forall z s X R, Good s R ->
  Zl z X {{sst (fst s)}}> stape (fst s) (encs (snd s) R) -->+
  X {{sst (fst (lstep z s))}}> stape (fst (lstep z s)) (encs (snd (lstep z s)) R).
Proof.
  intros [b c] [σ Fs] X R h. destruct σ as [| n | n]; simpl in h.
  - destruct h as [T hT]. destruct b; simpl; rewrite hT.
    + pose proof (lC1 c X T) as e. conv e.
    + pose proof (lC0 c X T) as e. conv e.
  - destruct b.
    + pose proof (lV1 c n X (encs Fs R)) as e. simpl. conv e.
    + destruct n as [| m]; [lia |].
      pose proof (lV0 c m X (encs Fs R)) as e. simpl. conv e.
  - destruct n as [| [| [| [| [| [| m]]]]]]; try lia.
    destruct b.
    + pose proof (lZ1 c (5 + m) X (encs Fs R)) as e. simpl. conv e.
    + pose proof (lZ0 c m X (encs Fs R)) as e. simpl. conv e.
Qed.
