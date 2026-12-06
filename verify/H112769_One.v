(** * The y = 1 regime and the block phases: the runs, in the words of the proof (port of [lean/One.lean])

    Restatements of the runs of [H112769_OneRules*.v] with the configurations named:
    - [S2c a b c d T], [S1c a b c d T]: the two forms of the second bouncer;
    - [Cp n w R]: the copy stage [0^∞ C> 010 W^n V V W^w V V R]; [Cq n w R]: [0^∞ C> 010 W^n V V W^w 101111 R];
    - [Bk v m R = 1011 W^v 11 V^m R]: a block;
    - [LX n w]: what the copy stage leaves left of the head when it reaches the first level. *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat.
From BusyCoq Require Import H112769_Base H112769_Macro H112769_Carry H112769_OneRules1 H112769_OneRules2.
Set Default Goal Selector "!".
Open Scope nat_scope.

(** Four [1]s. *)
Definition c4 (T : Tape) : Tape := S1 >> S1 >> S1 >> S1 >> T.

(** The second bouncer, form 2. *)
Definition S2c (a b c d : nat) (T : Tape) : Q * tape := cfg 0 (rep a W (c4 (rep b W (V *> V *> enc c d T)))).

(** The second bouncer, form 1. *)
Definition S1c (a b c d : nat) (T : Tape) : Q * tape :=
  cfg 0 (rep a W (c4 (rep b W (S1 >> S1 >> S1 >> S1 >> S1 >> S1 >> S1 >> S0 >> S0 >> enc c d T)))).

(** The copy stage. *)
Definition Cp (n w : nat) (R : Tape) : Q * tape :=
  blank {{C}}> (S0 >> S1 >> S0 >> rep n W (V *> V *> rep w W (V *> V *> R))).

(** The copy stage after a carry that did not come back as [SC]. *)
Definition Cq (n w : nat) (R : Tape) : Q * tape :=
  blank {{C}}> (S0 >> S1 >> S0 >> rep n W (V *> V *> rep w W (S1 >> S0 >> S1 >> S1 >> S1 >> S1 >> R))).

(** A block [1011 W^v 11 V^m]. *)
Definition Bk (v m : nat) (R : Tape) : Tape := S1 >> S0 >> S1 >> S1 >> enc v m R.

(** The left tape when the copy stage reaches the first level. *)
Definition LX (n w : nat) : Tape :=
  S0 >> S1 >> S0 >> S0 >> S1 >> S0 >> S0 >> S0 >> rep (1 + w) [S1; S0; S0] (S1 >> S0 >> S1 >> S0 >> S0 >> S1 >> S0 >>
    S0 >> S0 >> S1 >> S0 >> rep n [S0; S1; S0] (S0 >> S1 >> blank)).

#[export] Hint Unfold c4 S2c S1c Cp Cq Bk LX : tdefs.

Lemma e_ye0 (X x : nat) (T : Tape) :
  (cfg 0 (lv (x + 4) 0 (twin (X + 38) T))) -->+ (S2c (x + 4) 2 10 (X + 34) T).
Proof. pose proof (ye0 X x T) as h. conv h. Qed.

Lemma e_ye1 (X x : nat) (T : Tape) :
  (cfg 0 (lv (x + 4) 1 (twin (X + 38) T))) -->+ (S2c (x + 4) 4 16 (X + 28) T).
Proof. pose proof (ye1 X x T) as h. conv h. Qed.

Lemma e_ye2 (X x : nat) (T : Tape) :
  (cfg 0 (lv (x + 4) 2 (twin (X + 38) T))) -->+ (S2c (x + 4) 6 22 (X + 22) T).
Proof. pose proof (ye2 X x T) as h. conv h. Qed.

Lemma e_ye1z (X : nat) (T : Tape) :
  (cfg 0 (lv 0 1 (twin (X + 38) T))) -->+ (S2c 0 4 16 (X + 28) T).
Proof. pose proof (ye1z X T) as h. conv h. Qed.

Lemma e_b21 (a b c d : nat) (T : Tape) :
  (S2c (a + 4) (b + 2) (c + 2) (d + 8) T) -->+ (S1c (a + 2) (b + 4) (c + 10) d T).
Proof. pose proof (b21 a b c d T) as h. conv h. Qed.

Lemma e_b12 (a b c d : nat) (T : Tape) :
  (S1c (a + 4) (b + 2) (c + 2) (d + 10) T) -->+ (S2c (a + 2) (b + 6) (c + 12) d T).
Proof. pose proof (b12 a b c d T) as h. conv h. Qed.

Lemma e_b12z (b c d : nat) (T : Tape) :
  (S1c 2 (b + 2) (c + 2) (d + 10) T) -->+ (S2c 0 (b + 6) (c + 12) d T).
Proof. pose proof (b12z b c d T) as h. conv h. Qed.

Lemma e_bend (b c d : nat) (T : Tape) :
  (S2c 0 (b + 2) (c + 2) (d + 20) T) -->+ (Cp 0 (b + 4) (enc (c + 6) (d + 16) T)).
Proof. pose proof (bend b c d T) as h. conv h. Qed.

Lemma e_cpx (n w : nat) (R : Tape) :
  (Cp n (w + 2) R) -->+ (LX n w {{A}}> R).
Proof. pose proof (cpx n w R) as h. conv h. Qed.

Lemma e_cpC (n w : nat) (F : Tape) :
  (LX n w {{C}}> S1 >> F) -->+ (Cp (n + 2) (w + 2) (S1 >> F)).
Proof. pose proof (cpC n w F) as h. conv h. Qed.

Lemma e_cpBv (m n w : nat) (F : Tape) :
  (LX n w {{B}}> stape (Bv (m + 1)) F) -->+ (Cq (n + 2) (w + 1) (enc 2 m F)).
Proof. pose proof (cpBv m n w F) as h. conv h. Qed.

Lemma e_cpBz (m n w : nat) (F : Tape) :
  (LX n w {{B}}> stape (Bz (m + 6)) F) -->+ (Cq (n + 2) (w + 1) (enc 6 (m + 1) F)).
Proof. pose proof (cpBz m n w F) as h. conv h. Qed.

Lemma e_cqG2 (m n w : nat) (F : Tape) :
  (Cq (n + 2) (w + 15) (enc 2 (m + 12) F)) -->+ (cfg 0 (lv 0 (n + 2) (Bk 10 (w + 6) (Bk 6 (m + 9) F)))).
Proof. pose proof (cqG2 m n w F) as h. conv h. Qed.

Lemma e_cq5_2 (m n : nat) (F : Tape) :
  (Cq (n + 2) 5 (enc 2 (m + 12) F)) -->+ (cfg 0 (lv 0 (n + 2) (Bk 20 (m + 3) F))).
Proof. pose proof (cq5_2 m n F) as h. conv h. Qed.

Lemma e_cq9_2 (m n : nat) (F : Tape) :
  (Cq (n + 2) 9 (enc 2 (m + 12) F)) -->+ (cfg 0 (lv 0 (n + 2) (Bk 10 0 (Bk 6 (m + 9) F)))).
Proof. pose proof (cq9_2 m n F) as h. conv h. Qed.

Lemma e_cq13_2 (m n : nat) (F : Tape) :
  (Cq (n + 2) 13 (enc 2 (m + 12) F)) -->+ (cfg 0 (lv 0 (n + 2) (Bk 10 4 (Bk 6 (m + 9) F)))).
Proof. pose proof (cq13_2 m n F) as h. conv h. Qed.

Lemma e_cqG6 (m n w : nat) (F : Tape) :
  (Cq (n + 2) (w + 15) (enc 6 (m + 12) F)) -->+ (cfg 0 (lv 0 (n + 2) (Bk 10 (w + 6) (Bk 10 (m + 9) F)))).
Proof. pose proof (cqG6 m n w F) as h. conv h. Qed.

Lemma e_cq5_6 (m n : nat) (F : Tape) :
  (Cq (n + 2) 5 (enc 6 (m + 12) F)) -->+ (cfg 0 (lv 0 (n + 2) (Bk 24 (m + 3) F))).
Proof. pose proof (cq5_6 m n F) as h. conv h. Qed.

Lemma e_cq9_6 (m n : nat) (F : Tape) :
  (Cq (n + 2) 9 (enc 6 (m + 12) F)) -->+ (cfg 0 (lv 0 (n + 2) (Bk 10 0 (Bk 10 (m + 9) F)))).
Proof. pose proof (cq9_6 m n F) as h. conv h. Qed.

Lemma e_cq13_6 (m n : nat) (F : Tape) :
  (Cq (n + 2) 13 (enc 6 (m + 12) F)) -->+ (cfg 0 (lv 0 (n + 2) (Bk 10 4 (Bk 10 (m + 9) F)))).
Proof. pose proof (cq13_6 m n F) as h. conv h. Qed.

Lemma e_ab0 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 0 (Bk (v + 2) (m + 8) R))) -->+ (cfg 0 (lv (x + v + 16) (m + 0) R)).
Proof. pose proof (ab0 m v x R) as h. conv h. Qed.

Lemma e_pz0 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 0 (Bk 10 0 (Bk (v + 2) (m + 12) R)))) -->+ (cfg 0 (lv (x + v + 30) (m + 2) R)).
Proof. pose proof (pz0 m v x R) as h. conv h. Qed.

Lemma e_pf0 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 0 (Bk 10 4 (Bk (v + 2) (m + 12) R)))) -->+ (cfg 0 (lv (x + v + 34) (m + 3) R)).
Proof. pose proof (pf0 m v x R) as h. conv h. Qed.

Lemma e_ab1 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 1 (Bk (v + 2) (m + 8) R))) -->+ (cfg 0 (lv (x + v + 16) (m + 1) R)).
Proof. pose proof (ab1 m v x R) as h. conv h. Qed.

Lemma e_pz1 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 1 (Bk 10 0 (Bk (v + 2) (m + 12) R)))) -->+ (cfg 0 (lv (x + v + 30) (m + 3) R)).
Proof. pose proof (pz1 m v x R) as h. conv h. Qed.

Lemma e_pf1 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 1 (Bk 10 4 (Bk (v + 2) (m + 12) R)))) -->+ (cfg 0 (lv (x + v + 34) (m + 4) R)).
Proof. pose proof (pf1 m v x R) as h. conv h. Qed.

Lemma e_ab2 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 2 (Bk (v + 2) (m + 8) R))) -->+ (cfg 0 (lv (x + v + 16) (m + 2) R)).
Proof. pose proof (ab2 m v x R) as h. conv h. Qed.

Lemma e_pz2 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 2 (Bk 10 0 (Bk (v + 2) (m + 12) R)))) -->+ (cfg 0 (lv (x + v + 30) (m + 4) R)).
Proof. pose proof (pz2 m v x R) as h. conv h. Qed.

Lemma e_pf2 (m v x : nat) (R : Tape) :
  (cfg 0 (lv (x + 2) 2 (Bk 10 4 (Bk (v + 2) (m + 12) R)))) -->+ (cfg 0 (lv (x + v + 34) (m + 5) R)).
Proof. pose proof (pf2 m v x R) as h. conv h. Qed.

