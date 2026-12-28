(* Legacy #164, physical reductions. Left rows are stored reversed and
   complemented, both stacks outermost (nearest the head) first. *)
From BusyCoq Require Import Individual62.
From Coq Require Import String PArray PrimInt63 List Bool Lia PArith PeanoNat.
From Coq Require MSets.MSetPositive.
Module TM164.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.
Definition tm := Eval compute in (TM_from_str "1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD").

Module Rows.

Definition word := list bool.
Definition stack := list word.
Definition sym (b : bool) := if b then S1 else S0.
Definition ones := repeat true.
Definition zeros := repeat false.

Fixpoint front (x:word) (r:side) : side :=
  match x with
  | [] => r
  | b::y => S1 >> sym b >> front y r
  end.
Fixpoint back (x:word) (l:side) : side :=
  match x with
  | [] => l
  | b::y => back y (S1 >> sym (negb b) >> l)
  end.
Lemma front_cat x y r : front (x++y) r = front x (front y r).
Proof. induction x; cbn; congruence. Qed.
Lemma back_cat x y l : back (x++y) l = back y (back x l).
Proof. revert l; induction x; cbn; auto. Qed.

Lemma B_scan x l r :
  (S1 >> l {{B}}> front x r) -[tm]->* (S1 >> back x l {{B}}> r).
Proof.
  revert l; induction x as [|[] x IH]; intro l.
  - apply evstep_refl.
  - cbn. do 6 step. apply IH.
  - cbn. do 2 step. apply IH.
Qed.
Lemma C_scan x l r :
  (back x l <{{C}} S1 >> r) -[tm]->* (l <{{C}} S1 >> front x r).
Proof.
  revert l; induction x as [|[] x IH]; intro l.
  - apply evstep_refl.
  - cbn. follow IH. do 2 step. apply evstep_refl.
  - cbn. follow IH. do 6 step. apply evstep_refl.
Qed.

Definition block n := front (ones n).
Lemma block_shift n c r :
  S1 >> block n (c >> r) = block n (S1 >> c >> r).
Proof.
  induction n; [reflexivity|]. unfold block,ones in *. cbn. rewrite IHn. reflexivity.
Qed.
Lemma block_tail n r :
  S1 >> block n (S1 >> r) = block (S n) r.
Proof. induction n; [reflexivity|]. unfold block,ones in *. cbn in *. rewrite IHn. reflexivity. Qed.
Lemma block_back n r : back (zeros n) r = block n r.
Proof.
  revert r; induction n; intros r; [reflexivity|].
  change (back (zeros n) (S1 >> S1 >> r) = S1 >> S1 >> block n r).
  rewrite IHn, <-block_shift. apply block_tail.
Qed.
Lemma D_scan k l r :
  (l {{D}}> block k r) -[tm]->* (block k l {{D}}> r).
Proof.
  revert l; induction k; intro l; [apply evstep_refl|].
  cbn. do 2 step. follow IHk.
  rewrite <-block_shift, block_tail. apply evstep_refl.
Qed.

Fixpoint lefts (s:stack) : side :=
  match s with [] => 0inf | x::t => back x (S0 >> lefts t) end.
Fixpoint rights (s:stack) : side :=
  match s with [] => 0inf | x::t => front x (S0 >> rights t) end.
Definition B0 h s t := (B ;; block h (S0 >> lefts s) {{S0}} rights t).
Definition C0 k s t := (C ;; lefts s {{S0}} block k (S0 >> rights t)).
Definition go := progress tm.
Lemma go_trans x y z : go x y -> go y z -> go x z.
Proof. apply progress_trans. Qed.
Lemma left_pad : lefts [] = lefts [[]].
Proof. cbn. solve_const0_eq. Qed.
Lemma B_zero l x r :
  go (B ;; l {{S0}} front (false::x) r)
     (S1 >> back x (S1 >> S0 >> l) {{B}}> r).
Proof.
  unfold go. cbn. eapply progress_intro; [prove_step|].
  simpl_tape. do 4 step. apply B_scan.
Qed.
Lemma zero_tail n r :
  front (zeros n) (S1 >> S0 >> r) = S1 >> S0 >> front (zeros n) r.
Proof. induction n; [reflexivity|]. cbn in *. congruence. Qed.
Lemma B_one h s y t :
  go (B0 h s ((true::y)::t)) (C0 1 s ((zeros h++y)::t)).
Proof.
  unfold go,B0,C0. cbn. rewrite front_cat.
  eapply progress_intro; [prove_step|].
  simpl_tape. do 6 step. rewrite <-block_back.
  follow (C_scan (zeros h) (S0 >> lefts s) (S1 >> S0 >> front y (S0 >> rights t))).
  rewrite zero_tail. apply evstep_refl.
Qed.
Lemma B_zeros h s j t :
  go (B0 h s (zeros (S j)::t)) (B0 (S j) (zeros h::s) t).
Proof.
  unfold B0. eapply progress_evstep_trans; [apply (B_zero _ (zeros j) _)|].
  cbn [lefts]. rewrite !block_back, block_tail. apply evstep_refl.
Qed.
Lemma B_last h s x j t :
  go (B0 h s ((false::x++true::zeros j)::t))
     (B0 (S j) ((zeros h++true::x)::s) t).
Proof.
  unfold B0. eapply progress_evstep_trans; [apply (B_zero _ (x++true::zeros j) _)|].
  cbn [lefts]. rewrite !back_cat. cbn [back negb sym].
  rewrite !block_back, block_tail. apply evstep_refl.
Qed.

Lemma C_D k l r :
  go (C ;; l {{S0}} block k (S0 >> r)) (S1 >> block k (S0 >> l) {{E}}> r).
Proof.
  unfold go. eapply progress_intro; [prove_step|].
  simpl_tape. follow (D_scan k (S0 >> l) (S0 >> r)).
  step. apply evstep_refl.
Qed.
Lemma C_add k x s y t :
  go (C0 k (x::s) ((false::y)::t))
     (B0 0 ((x++true::zeros k)::s) (y::t)).
Proof.
  unfold C0, B0. cbn [rights lefts]. rewrite back_cat.
  cbn [back negb sym]. rewrite block_back, <-block_shift.
  eapply progress_trans; [apply C_D|]. apply progress_base. prove_step.
Qed.
Lemma C_term k x s :
  go (C0 k (x::s) [[true]]) (B0 1 ((x++true::zeros k)::s) []).
Proof.
  unfold C0, B0. cbn [rights lefts]. rewrite back_cat.
  cbn [back negb sym]. rewrite block_back, <-block_shift.
  eapply progress_trans; [apply C_D|].
  eapply progress_intro; [prove_step|].
  simpl_tape. do 2 step. apply evstep_refl.
Qed.
Lemma C_turn k l r :
  go (C ;; l {{S0}} block k (S0 >> S1 >> S1 >> S1 >> r))
     (S1 >> block k (S0 >> l) <{{C}} S1 >> S1 >> S0 >> r).
Proof.
  eapply progress_trans; [apply C_D|].
  eapply progress_intro; [prove_step|].
  simpl_tape. do 4 step. apply evstep_refl.
Qed.
Lemma C_turn_empty k l :
  go (C ;; l {{S0}} block k (S0 >> 0inf))
     (S1 >> block k (S0 >> l) <{{C}} S1 >> 0inf).
Proof.
  eapply progress_trans; [apply C_D|]. apply progress_base. prove_step.
Qed.

Definition gate x k s := back (x++true::zeros k) (S0 >> lefts s).
Lemma gate_eq x k s :
  gate x k s = S1 >> block k (S0 >> lefts (x::s)).
Proof.
  unfold gate. rewrite back_cat. cbn [back negb sym].
  rewrite block_back, <-block_shift. reflexivity.
Qed.
Lemma B_blank h x s :
  go (B0 h (x::s) [])
     (back ((x++true::zeros h)++[true]) (S0 >> lefts s) <{{C}} S1 >> 0inf).
Proof.
  unfold B0. rewrite back_cat. cbn [back negb sym].
  fold (gate x h s). rewrite gate_eq. unfold go.
  eapply progress_intro; [prove_step|].
  simpl_tape. apply progress_evstep. pose proof (C_turn_empty 0 (S1 >> block h (S0 >> lefts (x::s)))) as K. cbn [block front ones repeat] in K.
  rewrite <-const_unfold in K. exact K.
Qed.

Lemma return_gate p w a s r t :
  go p (back w (S0 >> lefts s) <{{C}} S1 >> r) ->
  front w r = block a (S1 >> S0 >> rights t) ->
  go p (C0 (S a) s t).
Proof.
  intros H V. eapply progress_evstep_trans; [exact H|].
  follow (C_scan w (S0 >> lefts s) r).
  rewrite V, block_tail. apply evstep_refl.
Qed.
Lemma turn_front a u k r :
  front ((ones a++false::u)++true::zeros k) r =
  block a (S1 >> S0 >> front u (S1 >> S1 >> front (zeros k) r)).
Proof. rewrite !front_cat. reflexivity. Qed.
Lemma turn_full a k r :
  front (ones a++true::zeros (S k)) r =
  block (S a) (S1 >> S0 >> front (zeros k) r).
Proof.
  rewrite front_cat. fold (block a (front (true::zeros (S k)) r)).
  cbn [front sym]. rewrite <-block_shift, block_tail. reflexivity.
Qed.

Lemma B_empty h a u s :
  go (B0 h ((ones a++false::u)::s) [])
     (C0 (S a) s [u++true::zeros h++[true]]).
Proof.
  eapply return_gate; [apply B_blank|].
  rewrite front_cat, turn_front. cbn [rights]. rewrite front_cat.
  cbn [front sym]. rewrite front_cat.
  replace (S0 >> 0inf) with 0inf by solve_const0_eq. reflexivity.
Qed.
Lemma B_full h a s :
  go (B0 (S h) (ones a::s) [])
     (C0 (S (S a)) s [zeros h++[true]]).
Proof.
  eapply return_gate; [apply B_blank|].
  rewrite front_cat, turn_full. cbn [rights]. rewrite front_cat.
  replace (S0 >> 0inf) with 0inf by solve_const0_eq. reflexivity.
Qed.

Lemma rights_gate q y t :
  rights ((ones (S q)++false::y)::t) =
  S1 >> S1 >> S1 >> front (ones q) (S0 >> rights (y::t)).
Proof.
  change (S1 >> S1 >> front (ones q++false::y) (S0 >> rights t) =
          S1 >> S1 >> S1 >> block q (S0 >> rights (y::t))).
  rewrite front_cat.
  rewrite block_shift. reflexivity.
Qed.
Lemma C_hit k a u s q y t :
  go (C0 k ((ones a++false::u)::s) ((ones (S q)++false::y)::t))
     (C0 (S a) s ((u++true::zeros (S k)++ones q)::y::t)).
Proof.
  eapply return_gate with (w:=(ones a++false::u)++true::zeros k)
    (r:=S1 >> S0 >> front (ones q) (S0 >> rights (y::t))).
  - fold (gate (ones a++false::u) k s). rewrite gate_eq.
    unfold C0. rewrite rights_gate. apply C_turn.
  - rewrite turn_front, zero_tail. cbn [rights]. rewrite front_cat.
    cbn [front sym]. rewrite front_cat. reflexivity.
Qed.
Lemma C_hit_full k a s q y t :
  go (C0 (S k) (ones a::s) ((ones (S q)++false::y)::t))
     (C0 (S (S a)) s ((zeros (S k)++ones q)::y::t)).
Proof.
  eapply return_gate with (w:=ones a++true::zeros (S k))
    (r:=S1 >> S0 >> front (ones q) (S0 >> rights (y::t))).
  - fold (gate (ones a) (S k) s). rewrite gate_eq.
    unfold C0. rewrite rights_gate. apply C_turn.
  - rewrite turn_full, zero_tail. cbn [rights]. rewrite front_cat. reflexivity.
Qed.
Definition edge (s:stack) := B0 4 s [[true]].
End Rows.
Import Rows.

Module Contracts.

(* D_k has q=0, ordinary A_k q=1, double A_k q=2.
   The reply is independent of the whole right continuation. *)
Definition reply k q h s t :=
  forall y r, go (C0 k s ((ones q++false::y)::r)) (B0 h t (y::r)).
Definition push x k := x++true::zeros k.
Lemma reply_D k x s : reply k 0 0 (x::s) (push x k::s).
Proof. intros y r. apply C_add. Qed.

Definition T : word := [true;false].
Fixpoint pairs n : word :=
  match n with 0 => [] | S m => T++pairs m end.
Definition root n := [true;false;false]++pairs n.
Fixpoint alt n : word :=
  match n with 0 => [false;false;false] | S m => false::true::alt m end.
Lemma phase n : pairs n++[true;false;false;false] = true::alt n.
Proof. induction n; [reflexivity|]. cbn in *. rewrite IHn. reflexivity. Qed.
Lemma pairs_s n : pairs n++T = pairs (S n).
Proof. induction n; [reflexivity|]. cbn in *. rewrite IHn. reflexivity. Qed.
Lemma peel n x r :
  go (C0 1 [x] (alt n::r))
     (B0 2 [[];x++pairs (S n)] r).
Proof.
  revert x; induction n as [|n IH]; intro x.
  - eapply go_trans; [apply (C_add 1 x [] [false;false] r)|].
    apply (B_zeros 0 _ 1 r).
  - eapply go_trans; [apply (C_add 1 x [] (true::alt n) r)|].
    eapply go_trans; [apply (B_one 0 _ (alt n) r)|].
    change (go (C0 1 [x++T] (alt n::r)) (B0 2 [[];x++(T++pairs (S n))] r)).
    rewrite app_assoc. apply IH.
Qed.
Lemma root_reply m : reply 2 1 2 [root m] [[];root (S m)].
Proof.
  intros y r.
  eapply go_trans; [apply (C_hit 2 1 (false::pairs m) [] 0 y r)|].
  change (go (C0 2 [] ((false::pairs m++[true;false;false;false])::y::r))
             (B0 2 [[];root (S m)] (y::r))).
  rewrite phase. unfold C0 at 1. rewrite left_pad.
  eapply go_trans; [apply (C_add 2 [] [] (true::alt m) _)|].
  eapply go_trans; [apply (B_one 0 _ (alt m) _)|].
  apply (peel m [true;false;false]).
Qed.

Definition newborn m : stack := [[];root m].
Definition seedE : word := [true;false;false;true;false;false;true;false].
Definition seedO : word := [false;false;true;false].
Definition born m := seedE::seedO::newborn m.

Lemma birth_1 m : reply 3 1 5 [pairs 3;root m] [T;T;root (S m)].
Proof.
  intros y r.
  eapply go_trans; [apply (C_hit 3 1 (pairs 2) _ 0 y r)|].
  eapply go_trans; [apply (root_reply m (pairs 2++zeros 3) (y::r))|].
  eapply go_trans; [apply (B_one 2 _ (false::pairs 1++zeros 3) _)|].
  eapply go_trans; [apply (C_add 1 [] _ (false::false::pairs 1++zeros 3) _)|].
  apply (B_last 0 _ [false] 4).
Qed.

Lemma birth_mid m : reply 2 1 2 [T;root m] (zeros 2::newborn (S m)).
Proof.
  intros y r.
  eapply go_trans; [apply (C_hit 2 1 [] _ 0 y r)|].
  eapply go_trans; [apply (root_reply m (zeros 2) (y::r))|].
  apply (B_zeros 2 _ 1).
Qed.

Lemma birth_2 m : reply 3 1 5 [T++T++seedE;T;root m] (born (S m)).
Proof.
  intros y r.
  eapply go_trans; [apply (C_hit 3 1 (T++seedE) _ 0 y r)|].
  eapply go_trans; [apply (birth_mid m (seedE++true::zeros 4) (y::r))|].
  let v := constr:([false;false;true;false;false;true;false]++true::zeros 4) in
  eapply go_trans; [apply (B_one 2 _ v _)|];
  eapply go_trans; [apply (C_add 1 (zeros 2) _ (false::v) _)|].
  apply (B_last 0 _ [false;false;true;false;false;true;false] 4).
Qed.

Definition D12 x := push (push x 1) 2.
Definition D123 x := push (D12 x) 3.
Definition U n := pairs n++[true].
Definition tail n := match n with 0 => [] | S m => false::U m end.
Lemma U_head n : U n = true::tail n.
Proof. destruct n; reflexivity. Qed.
Lemma U_s n : pairs n++[true;false;true] = U (S n).
Proof.
  change (pairs n++(T++[true]) = U (S n)).
  rewrite app_assoc, pairs_s. reflexivity.
Qed.

Lemma zeros_s d p : zeros d++false::p = zeros (S d)++p.
Proof. induction d; cbn in *; congruence. Qed.
(* A script need only give a D reply for all continuations. We run that
   very reply on the short active row, without assuming its target row. *)
Lemma first_free n d s t :
  reply 1 0 0 s t ->
  go (B0 (S (S d)) s [U n]) (C0 2 t [zeros d++U n]).
Proof.
  intro D. rewrite U_head at 1.
  eapply go_trans; [apply B_one|].
  eapply go_trans; [apply (D (zeros (S d)++tail n) [])|].
  destruct n as [|n].
  - cbn [tail]. rewrite app_nil_r.
    eapply go_trans; [apply (B_zeros 0 _ d)|]. apply (B_full d 0).
  - change (go
      (B0 0 t [false::zeros d++(false::pairs n)++[true]])
      (C0 2 t [zeros d++U (S n)])).
    rewrite app_assoc, zeros_s.
    eapply go_trans; [apply (B_last 0 _ (zeros (S d)++pairs n) 0)|].
    rewrite <-U_s, app_assoc. apply (B_empty 1 1 (zeros d++pairs n)).
Qed.
Lemma terminal4 n x s :
  go (B0 4 (x::s) [U n]) (C0 3 (D12 x::s) [U n]).
Proof.
  eapply go_trans; [apply (first_free n 2 _ _ (reply_D 1 x s))|].
  eapply go_trans; [apply (C_add 2 _ _ (false::U n) [])|].
  eapply go_trans; [apply (B_last 0 _ (pairs n) 0)|].
  destruct n as [|n].
  - apply (B_full 0 1).
  - rewrite <-U_s. apply (B_empty 1 2 (pairs n)).
Qed.
Lemma terminal_last x s :
  go (B0 4 (x::s) [[true]]) (B0 1 (D123 x::s) []).
Proof.
  eapply go_trans; [apply (terminal4 0 x s)|]. apply C_term.
Qed.
Definition standard k q := match q with 0 => 0 | 1 => S (S k) | _ => 1 end.
Fixpoint normal (calls:list (nat*nat)) (s t:stack) : Prop :=
  match calls with
  | [] => s=t
  | (k,q)::rest => exists u, reply k q (standard k q) s u /\ normal rest u t
  end.
End Contracts.
Import Contracts.

Module Replay.

Inductive phase := Ask (k:nat) | Back (h:nat).
Definition stage p :=
  match p with Ask k => C0 k | Back h => B0 h end.

(* A log reads only the old part of the row. Every child reply can be
   nonstandard, provided it is valid on the actual child stack. *)
Inductive walk : phase -> word -> stack -> phase -> word -> stack -> Prop :=
| pause p x s : walk p x s p x s
| ask k q h x s u p z t :
    reply k q h s u ->
    walk (Back h) x u p z t ->
    walk (Ask k) (ones q++false::x) s p z t
| back_one h x s p z t :
    walk (Ask 1) (zeros h++x) s p z t ->
    walk (Back h) (true::x) s p z t.

Definition pending x s p z t :=
  exists a w, x=ones a++false::w /\ walk (Ask (S a)) w s p z t.
Definition done x s y t :=
  exists h v, pending x s (Back h) (false::v) t /\ y=zeros h++true::v.

Lemma walk_more f p x s v z t :
  walk p x s v z t -> walk p (x++f) s v (z++f) t.
Proof.
  induction 1.
  - constructor.
  - rewrite <-app_assoc. eapply ask; eauto.
  - constructor. rewrite app_assoc. assumption.
Qed.
Lemma pending_more f x s p z t :
  pending x s p z t -> pending (x++f) s p (z++f) t.
Proof.
  intros [a [w [-> H]]]. exists a,(w++f). rewrite <-app_assoc. split.
  - reflexivity.
  - apply walk_more, H.
Qed.
Lemma done_more f x s y t :
  done x s y t -> done (x++f) s (y++f) t.
Proof.
  intros [h [v [H ->]]]. exists h,(v++f). rewrite <-app_assoc. split.
  - apply (pending_more f _ _ _ (false::v)), H.
  - reflexivity.
Qed.
Lemma walk_run f r p x s v z t :
  walk p x s v z t ->
  stage p s ((x++f)::r) -[tm]->* stage v t ((z++f)::r).
Proof.
  induction 1; [apply evstep_refl| |].
  - rewrite <-app_assoc. apply progress_evstep. eapply progress_evstep_trans; [apply (H (x++f) r)|].
    apply IHwalk.
  - apply progress_evstep. eapply progress_evstep_trans; [apply (B_one h s (x++f) r)|].
    rewrite app_assoc. apply IHwalk.
Qed.

Lemma pending_hit k q y r x s p z t :
  pending x s p z t ->
  go (C0 k (x::s) ((ones (S q)++false::y)::r))
     (stage p t ((z++true::zeros (S k)++ones q)::y::r)).
Proof.
  intros [a [w [-> H]]].
  eapply progress_evstep_trans; [apply (C_hit k a w s q y r)|].
  apply (walk_run _ _ _ _ _ _ _ _ H).
Qed.
Lemma pending_empty {x s p z t} :
  pending x s p z t ->
  go (B0 1 (x::s) []) (stage p t [z++[true;false;true]]).
Proof.
  intros [a [w [-> H]]].
  eapply progress_evstep_trans; [apply (B_empty 1 a w s)|].
  apply (walk_run [true;false;true] [] _ _ _ _ _ _ H).
Qed.
Lemma done_single k x s y t :
  done x s y t -> reply k 1 (S (S k)) (x::s) (y::t).
Proof.
  intros [h [v [P ->]]] z r.
  eapply go_trans; [apply (pending_hit k 0 z r _ _ _ _ _ P)|].
  cbn [ones stage repeat]. rewrite app_nil_r. apply (B_last h _ v (S k)).
Qed.
Lemma done_empty {x s y t} :
  done x s y t -> go (B0 1 (x::s) []) (B0 1 ((y++T)::t) []).
Proof.
  intros [h [v [P ->]]].
  eapply go_trans; [apply (pending_empty P)|].
  rewrite <-app_assoc. cbn [app].
  change (go (B0 h t [false::v++T++[true]]) (B0 1 ((zeros h++true::v++T)::t) [])).
  rewrite app_assoc. apply (B_last h _ (v++T) 0).
Qed.

Fixpoint records n x s y t : Prop :=
  match n with
  | 0 => x=y /\ s=t
  | S m => exists z u, done x s z u /\ records m z u y t
  end.
Lemma records_more f n x s y t :
  records n x s y t -> records n (x++f) s (y++f) t.
Proof.
  revert x s; induction n as [|n IH]; intros x s H.
  - destruct H as [-> ->]. split; reflexivity.
  - destruct H as [z [u [P Q]]].
    exists (z++f),u. split; [apply done_more, P|apply IH, Q].
Qed.
Lemma records_tail {n x s y t} :
  records n x s y t ->
  B0 1 (x::s) [] -[tm]->* B0 1 ((y++pairs n)::t) [].
Proof.
  revert x s y; induction n as [|n IH]; intros x s y H.
  - destruct H as [-> ->]. cbn [pairs]. rewrite app_nil_r. apply evstep_refl.
  - destruct H as [z [u [P Q]]].
    apply progress_evstep. eapply progress_evstep_trans; [apply (done_empty P)|].
    change (B0 1 ((z++T)::u) [] -[tm]->* B0 1 ((y++T++pairs n)::t) []).
    rewrite app_assoc. apply IH, records_more, Q.
Qed.
Lemma pending_tail {n x s y u p t} :
  records n x s y u -> pending y u p [] t ->
  go (B0 1 (x::s) []) (stage p t [U (S n)]).
Proof.
  intros H P.
  eapply evstep_progress_trans; [apply (records_tail H)|].
  rewrite <-U_s. apply (pending_empty (pending_more (pairs n) _ _ _ _ _ P)).
Qed.
Lemma tail6 n x s t :
  records (S n) x s [true] t ->
  go (B0 1 (x::s) []) (C0 3 t [U (S n)]).
Proof.
  intro H. eapply evstep_progress_trans; [apply (records_tail H)|].
  rewrite <-U_s. apply (B_empty 1 2 (pairs n)).
Qed.
End Replay.
Import Replay.

Module Cursor.

Inductive spot := Idle | Busy (p:Replay.phase).
Definition active (p:spot) := match p with Idle => 0 | Busy _ => 1 end.

(* x::s is physical. w is the work queue at the front end; t is the
   physical suffix as it will look when the unclaimed log is replayed.
   The count n includes a started but not yet finished entry. *)
Definition cursor x s p n w t :=
  match p with
  | Idle => records n x s w t
  | Busy i => exists m y u, n=S m /\ records m x s y u /\ pending y u i w t
  end.
Lemma cursor_new x s : cursor x s Idle 0 x s.
Proof. split; reflexivity. Qed.
Lemma cursor_more f x s p n w t :
  cursor x s p n w t -> cursor (x++f) s p n (w++f) t.
Proof.
  destruct p.
  - apply records_more.
  - intros [m [y [u [-> [R P]]]]]. exists m,(y++f),u.
    split; [reflexivity|]. split; [apply records_more, R|apply pending_more, P].
Qed.
Lemma walk_link a x s b y u c z t :
  walk a x s b y u -> walk b y u c z t -> walk a x s c z t.
Proof. induction 1; intro H'; [assumption|eapply ask|apply back_one]; eauto. Qed.
Lemma pending_link x s b y u c z t :
  pending x s b y u -> walk b y u c z t -> pending x s c z t.
Proof.
  intros [a [w [-> P]]] H. exists a,w. split; [reflexivity|].
  eapply walk_link; eauto.
Qed.
Lemma records_link m x s z u y t :
  records m x s z u -> done z u y t -> records (S m) x s y t.
Proof.
  revert x s; induction m as [|m IH]; intros x s H Q.
  - destruct H as [-> ->]. exists y,t. split; [assumption|split; reflexivity].
  - destruct H as [w [r [D G]]]. exists w,r. split; [assumption|]. eapply IH; eauto.
Qed.

Lemma begin_record {x s} n a w t :
  cursor x s Idle n (ones a++false::w) t ->
  cursor x s (Busy (Ask (S a))) (S n) w t.
Proof.
  intro H. exists n,(ones a++false::w),t. split; [reflexivity|].
  split; [assumption|]. exists a,w. split; [reflexivity|constructor].
Qed.
Lemma issue {x s n} k q h w t u :
  cursor x s (Busy (Ask k)) n (ones q++false::w) t ->
  reply k q h t u -> cursor x s (Busy (Back h)) n w u.
Proof.
  intros [m [y [l [-> [R P]]]]] H.
  exists m,y,l. split; [reflexivity|]. split; [assumption|].
  eapply pending_link; [exact P|]. eapply ask; [exact H|constructor].
Qed.
Lemma continue_record {x s n} h w t :
  cursor x s (Busy (Back h)) n (true::w) t ->
  cursor x s (Busy (Ask 1)) n (zeros h++w) t.
Proof.
  intros [m [y [l [-> [R P]]]]].
  exists m,y,l. split; [reflexivity|]. split; [assumption|].
  eapply pending_link; [exact P|]. apply back_one, pause.
Qed.
Lemma finish_record {x s n} h w t :
  cursor x s (Busy (Back h)) n (false::w) t ->
  cursor x s Idle n (zeros h++true::w) t.
Proof.
  intros [m [y [l [-> [R P]]]]].
  eapply records_link; [exact R|]. exists h,w. split; [assumption|reflexivity].
Qed.
Lemma collect {x s p n w t} :
  cursor x s p (S n) w t -> active p <= n ->
  exists y u, done x s y u /\ cursor y u p n w t.
Proof.
  destruct p.
  - intros [y [u [D G]]] _. exists y,u. auto.
  - intros [m [z [r [K [R P]]]]] L. injection K as K. subst m.
    destruct n; [inversion L|].
    destruct R as [y [u [D G]]]. exists y,u. split; [assumption|].
    exists n,z,r. auto.
Qed.

Lemma decomp (x:word) :
  (exists a, x=ones a) \/ (exists a u, x=ones a++false::u).
Proof.
  induction x as [|[] x IH].
  - left. exists 0. reflexivity.
  - destruct IH as [[a ->]|[a [u ->]]].
    + left. exists (S a). reflexivity.
    + right. exists (S a),u. reflexivity.
  - right. exists 0,x. reflexivity.
Qed.
Lemma ones_s n p : ones n++true::p = ones (S n)++p.
Proof. induction n; cbn in *; congruence. Qed.

Lemma ones_unique a b x y :
  ones a++false::x = ones b++false::y -> a=b /\ x=y.
Proof.
  revert b; induction a; intros [|b] H; cbn in *; try discriminate.
  - injection H as H. auto.
  - injection H as H. apply IHa in H as [-> ->]. auto.
Qed.

(* The first completion may use the supply created by this double
   request. Even when x itself has no zero the shifted rule agrees. *)
Lemma double_start {k x a w} y r s :
  x++true::zeros (S (S k)) = ones a++false::w ->
  go (C0 (S k) (x::s) ((ones 2++false::y)::r))
     (C0 (S a) s ((w++[true])::y::r)).
Proof.
  destruct (decomp x) as [[d ->]|[d [u ->]]].
  - rewrite ones_s. intro H.
    change (ones (S d)++false::zeros (S k) = ones a++false::w) in H.
    apply ones_unique in H as [<- <-].
    apply (C_hit_full k d s 1 y r).
  - rewrite <-app_assoc.
    intro H. apply ones_unique in H as [-> <-].
    cbn [app]. rewrite <-app_assoc. apply (C_hit (S k) a u s 1 y r).
Qed.

Lemma double_supply k x s z t :
  done (x++true::zeros (S (S k))) s z t ->
  reply (S k) 2 1 (x::s) (z::t).
Proof.
  intros [h [v [[a [w [H P]]] ->]]] y r.
  eapply go_trans; [apply (double_start y r s H)|].
  eapply evstep_progress_trans; [apply (walk_run [true] (y::r) _ _ _ _ _ _ P)|].
  apply (B_last h _ v 0).
Qed.

Lemma short_idle k d extra s t :
  reply (S (S d)) 0 extra s t ->
  reply (S (S k)) 1 (S k) (ones d::s) (zeros extra::t).
Proof.
  intros H y r.
  eapply go_trans; [apply (C_hit_full (S k) d s 0 y r)|].
  rewrite app_nil_r.
  eapply go_trans; [apply (H (zeros (S k)) (y::r))|].
  apply (B_zeros extra _ k).
Qed.
Lemma short_ask k d i extra x s u t :
  pending x s (Ask i) (ones d) u ->
  reply i (S d) extra u t ->
  reply (S k) 1 (S k) (x::s) (zeros extra::t).
Proof.
  intros P H y r.
  eapply go_trans; [apply (pending_hit (S k) 0 y r _ _ _ _ _ P)|].
  rewrite app_nil_r, ones_s.
  eapply go_trans; [apply (H (zeros (S k)) (y::r))|].
  apply (B_zeros extra _ k).
Qed.
Lemma short_back k d h extra x s u t :
  pending x s (Back h) (ones d) u ->
  (h=0 \/ d=0) ->
  reply 1 d extra u t ->
  reply (S k) 1 (S (h+k)) (x::s) (zeros extra::t).
Proof.
  intros P H G y r.
  eapply go_trans; [apply (pending_hit (S k) 0 y r _ _ _ _ _ P)|].
  rewrite app_nil_r, ones_s.
  eapply go_trans; [apply (B_one h _ (ones d++zeros (S (S k))))|].
  destruct H as [-> | ->].
  - eapply go_trans; [apply (G (zeros (S k)) (y::r))|].
    apply (B_zeros extra _ k).
  - change (go (C0 1 u ((zeros h++zeros (S (S k)))::y::r)) (B0 (S (h+k)) (zeros extra::t) (y::r))).
    unfold zeros. rewrite <-repeat_app.
    replace (h+S (S k)) with (S (S (h+k))) by (rewrite !PeanoNat.Nat.add_succ_r; reflexivity).
    eapply go_trans; [apply (G (zeros (S (h+k))) (y::r))|].
    apply (B_zeros extra _ (h+k)).
Qed.

Definition nine := Busy (Ask 3).
Definition awakeO := push (push seedO 2) 1.

Lemma after_one_record x s t :
  done x s [true;true;false] t -> cursor x s nine 2 [] t.
Proof.
  intro D. apply (begin_record 1 2 [] t).
  exists [true;true;false],t. split; [assumption|split; reflexivity].
Qed.
Lemma seed_E m :
  cursor seedE (seedO::newborn m) nine 2 [] (awakeO::newborn m).
Proof.
  apply after_one_record.
  exists 0,T. split; [|reflexivity].
  exists 1,[false;true;false;false;true;false]. split; [reflexivity|].
  eapply (ask 2 0 0 (T++false::T)); [apply reply_D|].
  apply back_one. eapply (ask 1 0 0 (false::T)); [apply reply_D|constructor].
Qed.
Lemma seed_O m :
  cursor awakeO (newborn m) nine 2 [] [pairs 3;root m].
Proof.
  apply after_one_record.
  exists 0,T. split; [|reflexivity].
  exists 0,(false::T++T++false::T). split; [reflexivity|].
  eapply (ask 1 0 0 (T++T++false::T)); [apply reply_D|].
  apply back_one. eapply (ask 1 0 0 (T++false::T)); [apply reply_D|].
  apply back_one. eapply (ask 1 0 0 (false::T)); [apply reply_D|constructor].
Qed.
End Cursor.
Import Cursor.

Module Actor.

Inductive tree (X : Type) : Type :=
| reject
| pure (a:X)
| send (k q:nat) (more:nat -> tree X).
Arguments reject {X}.
Arguments pure {X}.
Arguments send {X} k q more.

Fixpoint chain {X Y} (v:tree X) (g:X -> tree Y) : tree Y :=
  match v with
  | reject => reject
  | pure a => g a
  | send k q more => send k q (fun j => chain (more j) g)
  end.
Inductive eval {X} : tree X -> stack -> X -> stack -> Prop :=
| ePure a s : eval (pure a) s a s
| eSend k q more j a s u t :
    reply k q j s u -> eval (more j) u a t -> eval (send k q more) s a t.
Lemma chain_eval {X Y} (v:tree X) (g:X -> tree Y) s a t :
  eval (chain v g) s a t -> exists b u, eval v s b u /\ eval (g b) u a t.
Proof.
  revert s; induction v as [|b|k q f IH]; intros s E; cbn in E.
  - inversion E.
  - exists b,s. split; [constructor|assumption].
  - inversion E; subst.
    match goal with H : eval (chain (f ?j) g) ?u a t |- _ =>
      destruct (IH j u H) as [b [r [F G]]] end.
    exists b,r. split; [eapply eSend; eauto|exact G].
Qed.

Record control := ctl { pos:spot; num:nat; carry:nat }.
Definition view x s c t := cursor x s (pos c) (num c) (ones (carry c)) t.
Definition start := ctl nine 2 0.
Fixpoint split_digit (w:word) : nat * option word :=
  match w with
  | [] => (0,None)
  | false::v => (0,Some v)
  | true::v => let '(a,r) := split_digit v in (S a,r)
  end.
Lemma split_spec w :
  let '(a,r) := split_digit w in
  w=match r with None => ones a | Some v => ones a++false::v end.
Proof.
  induction w as [|[] w IH]; cbn; try reflexivity.
  destruct (split_digit w) as [a [v|]]; cbn in *; subst; reflexivity.
Qed.

Fixpoint feed (fuel:nat) p n w : tree control :=
  match fuel with
  | 0 => reject
  | S f =>
    match split_digit w with
    | (a,None) => pure (ctl p n a)
    | (a,Some v) =>
      match p with
      | Idle => feed f (Busy (Ask (S a))) (S n) v
      | Busy (Ask k) => send k a (fun j => feed f (Busy (Back j)) n v)
      | Busy (Back h) =>
        match a with
        | 0 => feed f Idle n (zeros h++true::v)
        | S b => feed f (Busy (Ask 1)) n (zeros h++ones b++false::v)
        end
      end
    end
  end.

Lemma feed_ok fuel x s p n w t c u :
  cursor x s p n w t -> eval (feed fuel p n w) t c u -> view x s c u.
Proof.
  revert p n w t; induction fuel as [|f IH]; intros p n w t V G; [inversion G|].
  cbn [feed] in G. pose proof (split_spec w) as D.
  destruct (split_digit w) as [a [v|]]; subst w.
  - destruct p as [|[k|h]].
    + eapply IH; [|exact G]. apply (begin_record _ a); exact V.
    + inversion G; subst. eapply IH; [|eassumption]. eapply (issue k a); [exact V|eassumption].
    + destruct a as [|b].
      * eapply IH; [|exact G]. apply (finish_record h); exact V.
      * eapply IH; [|exact G]. apply (continue_record h (ones b++false::v)); exact V.
  - inversion G; subst. exact V.
Qed.
Definition supply f c w :=
  feed f (pos c) (num c) (ones (carry c)++w).
Lemma supply_ok f c w x s t b u :
  view x s c t -> eval (supply f c w) t b u -> view (x++w) s b u.
Proof. intros V H. eapply feed_ok; [|exact H]. apply cursor_more, V. Qed.

Definition drop c := ctl (pos c) (Nat.pred (num c)) (carry c).
Definition full c := Nat.ltb (active (pos c)) (num c).
Definition answer := (control*nat)%type.
Definition reset f h m : tree answer :=
  chain (feed f Idle 0 (zeros m)) (fun b => pure (b,h)).
Definition short f k p d : tree answer :=
  match p with
  | Idle =>
    match k with
    | 0 => reject
    | S _ => send (S (S d)) 0 (reset f k)
    end
  | Busy (Ask i) => send i (S d) (reset f (S k))
  | Busy (Back h) =>
    if Nat.eqb h 0 || Nat.eqb d 0
    then send 1 d (reset f (S (h+k)))
    else reject
  end.
Definition request f c k q : tree answer :=
  match k with
  | 0 => reject
  | S i =>
    match q with
    | 0 => chain (supply f c (true::zeros k)) (fun b => pure (b,0))
    | 1 => if full c then pure (drop c,S (S k)) else short f i (pos c) (carry c)
    | 2 => chain (supply f c (true::zeros (S k)))
                  (fun b => if full b then pure (drop b,1) else reject)
    | _ => reject
    end
  end.
Lemma view_full {x s c t} :
  view x s c t -> full c=true ->
  exists y u, done x s y u /\ view y u (drop c) t.
Proof.
  destruct c as [p [|n] d]; unfold full,view,drop; cbn [num pos carry Nat.pred].
  - intros V H. discriminate H.
  - intros V H. apply PeanoNat.Nat.ltb_lt in H. apply (collect V).
    apply PeanoNat.Nat.succ_le_mono. exact H.
Qed.
Lemma view_short {x s c t} :
  view x s c t -> full c=false ->
  match pos c with
  | Idle => x=ones (carry c) /\ s=t
  | Busy p => pending x s p (ones (carry c)) t
  end.
Proof.
  destruct c as [[|p] n d]; unfold full,view; cbn [num pos carry active cursor].
  - destruct n; [auto|intros _ H; discriminate].
  - intros [m [y [u [-> [R P]]]]] H. destruct m; [|discriminate].
    destruct R as [-> ->]. exact P.
Qed.
Lemma reset_ok f h m s b j t :
  eval (reset f h m) s (b,j) t -> j=h /\ view (zeros m) s b t.
Proof.
  intros G. apply chain_eval in G as [a [u [F E]]].
  inversion E; subst. split; [reflexivity|]. eapply feed_ok; [|exact F]. apply cursor_new.
Qed.

Definition contract k q x s b h t :=
  exists y u, reply k q h (x::s) (y::u) /\ view y u b t.
Lemma short_ok f k x s c t b h u :
  view x s c t -> full c=false ->
  eval (short f k (pos c) (carry c)) t (b,h) u ->
  contract (S k) 1 x s b h u.
Proof.
  intros V N E. pose proof (view_short V N) as P.
  destruct (pos c) as [|[i|j]].
  - destruct k as [|k]; [inversion E|]. destruct P as [-> ->].
    cbn [short] in E. inversion E; subst.
    match goal with G : eval (reset _ _ _) _ _ _ |- _ =>
      apply reset_ok in G as [-> G]; eexists; eexists; split; [|exact G] end.
    apply short_idle; assumption.
  - cbn [short] in E. inversion E; subst.
    match goal with G : eval (reset _ _ _) _ _ _ |- _ =>
      apply reset_ok in G as [-> G]; eexists; eexists; split; [|exact G] end.
    eapply short_ask; eassumption.
  - cbn [short] in E. destruct (Nat.eqb j 0 || Nat.eqb (carry c) 0) eqn:J; [|inversion E].
    apply orb_true_iff in J. rewrite !Nat.eqb_eq in J.
    inversion E; subst.
    match goal with G : eval (reset _ _ _) _ _ _ |- _ =>
      apply reset_ok in G as [-> G]; eexists; eexists; split; [|exact G] end.
    eapply short_back; eassumption.
Qed.
Theorem request_ok {f k q x s c t b h u} :
  view x s c t -> eval (request f c k q) t (b,h) u ->
  contract k q x s b h u.
Proof.
  intros V E. destruct k as [|k]; [inversion E|].
  destruct q as [|[|[|q]]]; cbn [request] in E; [| | |inversion E].
  - apply chain_eval in E as [d [l [G I]]]. inversion I; subst.
    exists (push x (S k)),s. split; [apply reply_D|].
    eapply supply_ok; eassumption.
  - destruct (full c) eqn:H.
    + inversion E; subst.
      destruct (view_full V H) as [y [r [P Q]]]. exists y,r.
      split; [apply done_single, P|exact Q].
    + eapply short_ok; eassumption.
  - apply chain_eval in E as [d [l [G I]]]. destruct (full d) eqn:H; [|inversion I].
    inversion I; subst. pose proof (supply_ok _ _ _ _ _ _ _ _ V G) as M.
    destruct (view_full M H) as [y [r [P Q]]]. exists y,r.
    split; [apply double_supply, P|exact Q].
Qed.
End Actor.
Import Actor.

Module Network.

Inductive gate := g0 | g1 | g2 | g3 | g4 | g5.
Inductive net := sleep (p:gate) | live (c:control) (l:net).
Definition newpair := live start (live start (sleep g0)).
Definition handshake p k q : option (net*nat) :=
  match p,k,q with
  | g0,3,1 => Some (sleep g1,5)
  | g1,1,0 => Some (sleep g2,0)
  | g2,2,0 => Some (sleep g3,0)
  | g3,2,0 => Some (sleep g4,0)
  | g4,1,0 => Some (sleep g5,0)
  | g5,3,1 => Some (newpair,5)
  | _,_,_ => None
  end.

Definition gate_top p :=
  match p with
  | g0 => pairs 3
  | g1 => T
  | g2 => push T 1
  | g3 => push (push T 1) 2
  | g4 => push (push (push T 1) 2) 2
  | g5 => T++T++seedE
  end.
Definition rest p m := match p with g0 => [root m] | _ => [T;root m] end.
Inductive holds : net -> stack -> Prop :=
| base p m : holds (sleep p) (gate_top p::rest p m)
| row c n x s t : view x s c t -> holds n t -> holds (live c n) (x::s).
Lemma holds_pair m : holds newpair (born m).
Proof.
  eapply row; [apply seed_E|]. eapply row; [apply seed_O|]. apply (base g0 m).
Qed.

Lemma gate_ok {p k q} m n h :
  handshake p k q=Some (n,h) ->
  exists t, reply k q h (gate_top p::rest p m) t /\ holds n t.
Proof.
  destruct p, k as [|[|[|[|k]]]], q as [|[|q]]; intro E; try discriminate;
  inversion E; subst.
  - eexists. split; [apply (birth_1 m)|apply (base g1 (S m))].
  - eexists. split; [apply reply_D|apply (base g2 m)].
  - eexists. split; [apply reply_D|apply (base g3 m)].
  - eexists. split; [apply reply_D|apply (base g4 m)].
  - eexists. split; [apply reply_D|apply (base g5 m)].
  - eexists. split; [apply (birth_2 m)|apply holds_pair].
Qed.

End Network.
Import Network.

Module Entry.
(* The initial state is reached after 5000*5570+2305 ordinary steps.
   Expose 22 left blanks so that the last row terminator is explicit. *)
Definition blank := (A ;; (repeat S0 22 *> 0inf) {{S0}} 0inf).
Fixpoint run n c :=
  match n with
  | O => multistep_c tm 2305 c
  | S k => match multistep_c tm 5570 c with
           | Some d => run k d | None => None end
  end.
Lemma run_ok n c d : run n c=Some d -> go c d.
Proof.
  induction n in c|-*; cbn [run].
  - intro H; apply multistep_c_spec in H. exact (multistep_progress _ 2304 _ _ H).
  - destruct (multistep_c tm 5570 c) eqn:E; [|discriminate].
    apply multistep_c_spec in E. intro H.
    eapply evstep_progress_trans; [apply (without_counter _ _ _ _ E)|now apply IHn].
Qed.

(* Decode only the eight outer rows, nearest first. This just suggests
   a witness; [entry] checks the entire tape, including the birth rows. *)
Fixpoint read n k (p:word) (l:side) : stack :=
  match n,k,l with
  | S m,S j,S1 >> S0 >> s => read m k (true::p) s
  | S m,S j,S1 >> S1 >> s => read m k (false::p) s
  | S m,S j,S0 >> s => p::read m j [] s
  | _,_,_ => []
  end.
Definition outside := Eval native_compute in
  match run 5000 blank with
  | Some (_, (S1 >> S1 >> S0 >> s,_,_)) => read 6000 8 [] s
  | _ => []
  end.
Theorem entry :
  go c0 (B0 1 (outside++born 18) []).
Proof.
  replace c0 with blank by (unfold blank; cbn; repeat rewrite <-const_unfold; reflexivity).
  apply (run_ok 5000). Helper.native_check_eq.
Qed.
End Entry.
Import Entry.

Module Script.

Definition event := (nat*nat)%type.
Definition events := list event.
Definition blocks := list (events*nat).
Fixpoint copies (n:nat) (e:events) : events :=
  match n with 0 => [] | S m => e++copies m e end.
Fixpoint expand (w:blocks) : events :=
  match w with [] => [] | (e,n)::r => copies n e++expand r end.
Lemma normal_app e g s t :
  normal (e++g) s t <-> exists u, normal e s u /\ normal g u t.
Proof.
  revert s; induction e as [|[k q] e IH]; intro s; cbn.
  - split; [intro G; exists s; auto|intros [u [-> H]]; assumption].
  - split.
    + intros [r [P H]]. apply IH in H as [u [V W]].
      exists u. split; [exists r; auto|assumption].
    + intros [u [[r [P V]] W]]. exists r. split; [assumption|].
      apply IH. exists u. auto.
Qed.
Lemma expand_app a b : expand (a++b) = expand a++expand b.
Proof. induction a as [|[e n] a IH]; cbn; [reflexivity|]. rewrite IH,app_assoc. reflexivity. Qed.

Fixpoint ideal {X} (v:tree X) : option (X*events) :=
  match v with
  | reject => None
  | pure a => Some (a,[])
  | send k q g =>
    match ideal (g (standard k q)) with
    | None => None
    | Some (a,e) => Some (a,(k,q)::e)
    end
  end.
Lemma ideal_ok {X} (v:tree X) a e s t :
  ideal v=Some (a,e) -> normal e s t -> Actor.eval v s a t.
Proof.
  revert e s. induction v as [|b|k q g IH]; intros e s H V; cbn in H.
  - discriminate.
  - inversion H; subst. cbn in V. subst. constructor.
  - destruct (ideal (g (standard k q))) as [[b w]|] eqn:F; [|discriminate].
    inversion H; subst. destruct V as [u [P Q]].
    eapply eSend; [exact P|]. eapply IH; eauto.
Qed.
Definition grow i c := ctl (pos c) (i+num c) (carry c).
Lemma grow_0 c : grow 0 c=c.
Proof. destruct c; reflexivity. Qed.
Lemma grow_add i j c : grow i (grow j c)=grow (i+j) c.
Proof. unfold grow. cbn. rewrite Nat.add_assoc. reflexivity. Qed.
Lemma full_grow i c : full c=true -> full (grow i c)=true.
Proof. unfold full,grow. cbn [pos num]. rewrite !Nat.ltb_lt. lia. Qed.

Lemma drop_grow i c : full c=true -> drop (grow i c)=grow i (drop c).
Proof.
  unfold full,grow,drop; cbn [pos num carry]. rewrite Nat.ltb_lt. intro H.
  f_equal. lia.
Qed.
Lemma feed_grow i f p n w s b t :
  eval (feed f p n w) s b t -> eval (feed f p (i+n) w) s (grow i b) t.
Proof.
  revert p n w s; induction f; intros p n w s E; [inversion E|].
  cbn [feed] in *. destruct (split_digit w) as [a [v|]].
  - destruct p as [|[k|h]].
    + rewrite <-Nat.add_succ_r. apply IHf, E.
    + inversion E; subst. eapply eSend; [eassumption|apply IHf; assumption].
    + destruct a; apply IHf,E.
  - inversion E; subst. constructor.
Qed.
Lemma chain_make {X Y} (v:tree X) (g:X -> tree Y) s b u a t :
  eval v s b u -> eval (g b) u a t -> eval (chain v g) s a t.
Proof. induction 1; intro P; cbn; [assumption|eapply eSend; eauto]. Qed.
Definition checked f c k q :=
  if andb (q =? 1) (negb (full c)) then reject else request f c k q.
Lemma checked_grow i f c k q s b h t :
  eval (checked f c k q) s (b,h) t ->
  eval (request f (grow i c) k q) s (grow i b,h) t.
Proof.
  unfold checked. destruct k as [|k].
  - destruct (andb (q =? 1) (negb (full c))); intro H; inversion H.
  - destruct q as [|[|[|q]]]; cbn [Nat.eqb andb request]; intro H; [| | |inversion H].
    + apply chain_eval in H as [a [u [E J]]]. inversion J; subst.
      eapply chain_make; [apply (feed_grow i _ _ _ _ _ _ _ E)|constructor].
    + destruct (full c) eqn:F; [|inversion H].
      inversion H; subst. rewrite (full_grow _ _ F), (drop_grow _ _ F). constructor.
    + apply chain_eval in H as [a [u [E J]]]. destruct (full a) eqn:F; [|inversion J].
      inversion J; subst.
      eapply chain_make; [apply (feed_grow i _ _ _ _ _ _ _ E)|].
      rewrite (full_grow _ _ F), (drop_grow _ _ F). constructor.
Qed.

Definition maps c e b g :=
  forall i x s t u, view x s (grow i c) t -> normal g t u ->
  exists y r, normal e (x::s) (y::r) /\ view y r (grow i b) u.
Lemma maps_nil c : maps c [] c [].
Proof. intros i x s t u V ->. exists x,s. split; [reflexivity|assumption]. Qed.
Lemma maps_app {c e b g d p q} :
  maps c e b g -> maps b p d q -> maps c (e++p) d (g++q).
Proof.
  intros H J i x s t u V N. apply normal_app in N as [v [A B]].
  destruct (H _ _ _ _ _ V A) as [y [r [M Y]]].
  destruct (J _ _ _ _ _ Y B) as [z [l [P Z]]].
  exists z,l. split; [apply normal_app; exists (y::r); auto|assumption].
Qed.
Lemma maps_pow c e b g delta n :
  b=grow delta c -> maps c e b g ->
  maps c (copies n e) (grow (n*delta) c) (copies n g).
Proof.
  intros -> H. induction n as [|n IH].
  - cbn [copies Nat.mul]. rewrite grow_0. apply maps_nil.
  - cbn [copies Nat.mul]. eapply maps_app; [exact H|].
    intros i x s t u V N. rewrite grow_add in V.
    destruct (IH _ _ _ _ _ V N) as [y [r [M Y]]].
    exists y,r. split; [assumption|].
    rewrite grow_add in Y. rewrite grow_add, Nat.add_assoc. exact Y.
Qed.

Definition atom c k q : option (control*events) :=
  match ideal (checked 40 c k q) with
  | None => None
  | Some ((b,h),p) => if h =? standard k q then Some (b,p) else None
  end.
Lemma atom_ok {c k q b g} :
  atom c k q=Some (b,g) -> maps c [(k,q)] b g.
Proof.
  unfold atom. destruct (ideal _) as [[[a h] p]|] eqn:E; [|discriminate].
  destruct (h =? standard k q) eqn:J; [|discriminate].
  intro H. inversion H; subst. apply Nat.eqb_eq in J. subst h.
  intros i x s t u V N.
  pose proof (checked_grow i _ _ _ _ _ _ _ _ (ideal_ok _ _ _ _ _ E N)) as G.
  destruct (request_ok V G) as [y [r [P Y]]].
  exists y,r. split; [exists (y::r); split; [exact P|reflexivity]|assumption].
Qed.

Fixpoint project c e : option (control*events) :=
  match e with
  | [] => Some (c,[])
  | (k,q)::p =>
    match atom c k q with
    | None => None
    | Some (a,g) =>
      match project a p with
      | None => None
      | Some (b,r) => Some (b,g++r)
      end
    end
  end.
Lemma project_ok c e b g : project c e=Some (b,g) -> maps c e b g.
Proof.
  revert c g; induction e as [|[k q] e IH]; intros c g H; cbn [project] in H.
  - inversion H. apply maps_nil.
  - destruct (atom c k q) as [[a p]|] eqn:F; [|discriminate].
    destruct (project a e) as [[d r]|] eqn:G; [|discriminate].
    inversion H; subst. exact (maps_app (atom_ok F) (IH _ _ G)).
Qed.

Definition spot_eq (a b:spot) : {a=b}+{a<>b}.
Proof. decide equality. decide equality; apply Nat.eq_dec. Defined.
Definition stable c b : option nat :=
  if spot_eq (pos c) (pos b) then
    if andb (carry c =? carry b) (num c <=? num b)
    then Some (num b-num c)
    else None
  else None.
Lemma stable_ok c b d : stable c b=Some d -> b=grow d c.
Proof.
  destruct c as [p n a], b as [q m z]. unfold stable,grow. cbn [pos num carry].
  destruct (spot_eq p q); [subst q|discriminate].
  destruct (andb _ _) eqn:H; [|discriminate].
  apply Bool.andb_true_iff in H as [H Q]. apply Nat.eqb_eq in H. apply Nat.leb_le in Q.
  intro E. inversion E; subst. f_equal; lia.
Qed.
(* Continue on the remaining copies until a single pass restores
   the control up to growth. Then maps_pow handles the entire rest. *)
Fixpoint project_power c e n : option (control*blocks) :=
  match n with
  | 0 => Some (c,[])
  | S j =>
    match project c e with
    | None => None
    | Some (b,g) =>
      match stable c b with
      | Some d => Some (grow (n*d) c,[(g,n)])
      | None => option_map (fun v=>(fst v,(g,1)::snd v)) (project_power b e j)
      end
    end
  end.

Lemma project_power_ok {c e n b g} :
  project_power c e n=Some (b,g) -> maps c (copies n e) b (expand g).
Proof.
  revert c b g. induction n as [|n IH]; intros c b g H; cbn [project_power] in H.
  - inversion H; apply maps_nil.
  - destruct (project c e) as [[a p]|] eqn:F; [|discriminate].
    destruct (stable c a) as [d|] eqn:D.
    + inversion H; subst. change (maps c (copies (S n) e)
        (grow (S n*d) c) (copies (S n) p++[])).
      rewrite app_nil_r. eapply maps_pow; [eapply stable_ok; exact D|apply project_ok,F].
    + destruct (project_power a e n) as [[v u]|] eqn:G; [|discriminate].
      inversion H; subst. cbn [expand copies fst snd]. rewrite app_nil_r.
      exact (maps_app (project_ok _ _ _ _ F) (IH _ _ _ G)).
Qed.

Fixpoint compile c (a:blocks) : option (control*blocks) :=
  match a with
  | [] => Some (c,[])
  | (e,n)::l =>
    match project_power c e n with
    | None => None
    | Some (d,w) =>
      match compile d l with
      | None => None
      | Some (b,g) => Some (b,w++g)
      end
    end
  end.
Lemma compile_ok {c e b g} :
  compile c e=Some (b,g) -> maps c (expand e) b (expand g).
Proof.
  revert c g; induction e as [|[p n] e IH]; intros c g H; cbn [compile] in H.
  - inversion H. apply maps_nil.
  - destruct (project_power c p n) as [[a q]|] eqn:F; [|discriminate].
    destruct (compile a e) as [[d r]|] eqn:G; [|discriminate].
    inversion H; subst. rewrite expand_app.
    exact (maps_app (project_power_ok F) (IH _ _ G)).
Qed.
Lemma consume {c e b g x s t u} :
  compile c e=Some (b,g) -> view x s c t -> normal (expand g) t u ->
  exists y r, normal (expand e) (x::s) (y::r) /\ view y r b u.
Proof.
  intros C H G. pose proof (compile_ok C 0 x s t u) as P.
  rewrite !grow_0 in P. apply P; assumption.
Qed.
End Script.
Import Script.

Module Outer.

Definition pc (k:nat) : events := [(1,0);(2,0);(k,1)].
Definition endscript n : blocks := [(pc 2++pc 3,n);(pc 2,1)].
Definition boundary (pad:bool) s := if pad then edge s else B0 1 s [].

Lemma pulse_free2 {n s t} :
  normal (pc 2) s t -> go (B0 5 s [U n]) (B0 4 t [U n]).
Proof.
  intros [u [A [v [B [w [C ->]]]]]].
  eapply go_trans; [apply (first_free n 3 _ _ A)|].
  eapply go_trans; [apply (B (false::false::U n) [])|].
  eapply go_trans; [apply (B_last 0 _ (false::pairs n) 0)|].
  eapply go_trans; [apply (B_empty 1 1 (pairs n))|].
  change (go (C0 2 v [pairs n++[true;false;true]]) (B0 4 t [U n])).
  rewrite U_s. apply (C (U n) []).
Qed.
Lemma pulse_free3 {n s t} :
  normal (pc 3) s t -> go (B0 4 s [U (S n)]) (B0 5 t [U n]).
Proof.
  intros [u [A [v [B [w [C ->]]]]]].
  eapply go_trans; [apply (first_free (S n) 2 _ _ A)|].
  eapply go_trans; [apply (B (false::U (S n)) [])|].
  eapply go_trans; [apply (B_last 0 _ (pairs (S n)) 0)|].
  eapply go_trans; [apply (B_empty 1 2 (pairs n))|].
  change (go (C0 3 v [pairs n++[true;false;true]]) (B0 5 t [U n])).
  rewrite U_s. apply (C (U n) []).
Qed.

Lemma end_run n s t :
  normal (expand (endscript n)) s t -> go (B0 5 s [U n]) (edge t).
Proof.
  revert s; induction n as [|n IH]; intros s H.
  - apply (@pulse_free2 0 _ _ H).
  - change (normal (pc 2++pc 3++expand (endscript n)) s t) in H.
    apply normal_app in H as [u [P Q]].
    apply normal_app in Q as [v [R G]].
    eapply go_trans; [apply (pulse_free2 P)|].
    eapply go_trans; [apply (pulse_free3 R)|]. apply IH,G.
Qed.

Definition finish_script c : option blocks :=
  match c with
  | ctl Idle (S n) 1 => Some (([(3,1)],1)::endscript n)
  | ctl (Busy (Ask 2)) (S (S n)) 0 =>
      Some (([(2,1)]++pc 3,1)::endscript n)
  | _ => None
  end.
Lemma exit_6 n x s t u :
  view x s (ctl Idle (S n) 1) t ->
  normal (expand (([(3,1)],1)::endscript n)) t u ->
  go (B0 1 (x::s) []) (edge u).
Proof.
  intros V [l [P Q]]. eapply go_trans; [apply (tail6 n x s t V)|].
  eapply go_trans; [apply (P (U n) [])|]. apply end_run,Q.
Qed.
Lemma exit_2 n x s t u :
  view x s (ctl (Busy (Ask 2)) (S (S n)) 0) t ->
  normal (expand (([(2,1)]++pc 3,1)::endscript n)) t u ->
  go (B0 1 (x::s) []) (edge u).
Proof.
  intros [m [y [l [K [R J]]]]] [v [P Q]]. injection K as K. subst m.
  change (normal (pc 3++expand (endscript n)) v u) in Q.
  apply normal_app in Q as [w [H W]].
  eapply go_trans; [apply (pending_tail R J)|].
  eapply go_trans; [apply (P (U (S n)) [])|].
  eapply go_trans; [apply (pulse_free3 H)|]. apply end_run,W.
Qed.
Lemma finish_ok c x s t u g :
  finish_script c=Some g -> view x s c t ->
  normal (expand g) t u -> go (B0 1 (x::s) []) (edge u).
Proof.
  destruct c as [p n d]. destruct p as [|[k|h]]; [| |discriminate].
  - destruct n as [|n], d as [|[|d]]; intro E; try discriminate.
    inversion E; subst. apply exit_6.
  - destruct k as [|[|[|k]]], n as [|[|n]], d; intro E; try discriminate.
    inversion E; subst. apply exit_2.
Qed.

Definition addon (pad:bool) := if pad then D123 [] else [].
Lemma add_on pad x s :
  boundary pad (x::s) -[tm]->* B0 1 ((x++addon pad)::s) [].
Proof.
  destruct pad; cbn [boundary addon].
  - replace (x++D123 []) with (D123 x).
    + apply progress_evstep,terminal_last.
    + unfold D123,D12,push. rewrite !app_assoc. rewrite app_nil_r. reflexivity.
  - rewrite app_nil_r. apply evstep_refl.
Qed.
Definition outer (pad:bool) x a :=
  match ideal (feed 8000 Idle 0 x) with
  | None => None
  | Some (c,p) =>
    match compile c a with
    | None => None
    | Some (b,g) =>
      match ideal (supply 60 b (addon pad)) with
      | None => None
      | Some (d,q) =>
        match finish_script d with
        | None => None
        | Some h => Some ((p,1)::g++(q,1)::h)
        end
      end
    end
  end.
Lemma split_literal e g s t :
  normal (expand ((e,1)::g)) s t ->
  exists u, normal e s u /\ normal (expand g) u t.
Proof. cbn [expand copies]. rewrite app_nil_r. apply normal_app. Qed.
Lemma outer_ok pad x a b s t :
  outer pad x a=Some b -> normal (expand b) s t ->
  exists v, normal (expand a) (x::s) v /\ go (boundary pad v) (edge t).
Proof.
  unfold outer.
  destruct (ideal (feed _ _ _ _)) as [[c p]|] eqn:I; [|discriminate].
  destruct (compile c a) as [[z g]|] eqn:J; [|discriminate].
  destruct (ideal (supply _ _ _)) as [[d q]|] eqn:K; [|discriminate].
  destruct (finish_script d) as [h|] eqn:L; [|discriminate].
  intro E. inversion E; subst b. intro G.
  apply split_literal in G as [r [P R]]. rewrite expand_app in R.
  apply normal_app in R as [u [A B]]. apply split_literal in B as [w [Q W]].
  pose proof (feed_ok _ _ _ _ _ _ _ _ _ (cursor_new x s) (ideal_ok _ _ _ _ _ I P)) as M.
  destruct (consume J M A) as [y [l [Y U]]].
  exists (y::l). split; [assumption|].
  eapply evstep_progress_trans; [apply add_on|].
  eapply finish_ok; [exact L| |exact W].
  eapply supply_ok; [exact U|]. eapply ideal_ok; eauto.
Qed.

Fixpoint retire_rows pad (l:stack) a :=
  match l with
  | [] => None
  | x::r =>
    match outer pad x a with
    | None => None
    | Some b => match r with [] => Some b | _ => retire_rows true r b end
    end
  end.
Local Opaque outer.
Lemma rows_ok pad l a b s t :
  retire_rows pad l a=Some b -> normal (expand b) s t ->
  exists v, normal (expand a) (l++s) v /\ go (boundary pad v) (edge t).
Proof.
  revert pad a; induction l as [|x r IH]; intros pad a E G; [discriminate|].
  cbn [retire_rows] in E. destruct (outer pad x a) as [g|] eqn:H; [|discriminate].
  destruct r as [|y r].
  - inversion E; subst. exact (outer_ok pad x a b s t H G).
  - change (retire_rows true (y::r) g=Some b) in E.
    destruct (IH true g E G) as [u [N U]].
    destruct (outer_ok pad x a g ((y::r)++s) u H N) as [v [V P]].
    exists v. split; [exact V|]. exact (go_trans _ _ _ P U).
Qed.
Definition plan := retire_rows false outside [].
Definition script := match plan with None => [] | Some w => w end.
Local Opaque outside script.
Lemma entrance t :
  plan=Some script -> normal (expand script) (born 18) t -> go c0 (edge t).
Proof.
  intros E G. destruct (rows_ok false outside [] script (born 18) t E G) as [v [V P]].
  change (outside++born 18=v) in V. subst v.
  exact (go_trans _ _ _ entry P).
Qed.
End Outer.
Import Outer.

Module Launch.

Definition present {A} (x:option A) := match x with Some _ => true | None => false end.
Lemma planned : present plan = true.
Proof. Helper.vm_check_eq. Qed.
Lemma plan_ok : plan=Some script.
Proof. unfold script. pose proof planned as P. destruct plan; [reflexivity|discriminate]. Qed.
Theorem launch t : normal (expand script) (born 18) t -> go c0 (edge t).
Proof. exact (entrance t plan_ok). Qed.
End Launch.
Import Launch.

Module Margin.

(* The child heights accepted by the local finite relation. No assumption
   that the most economical height is the standard one. *)
Definition heights k q :=
  match q,k with
  | 0,_ => [0]
  | 2,_ => [1]
  | 1,1 => [1;3]
  | 1,2 => [2;4;6;7;8]
  | 1,3 => [3;5;7]
  | 1,4 => [4;5;6;8]
  | _,_ => []
  end.
Fixpoint choices {X} (v:tree X) : list X :=
  match v with
  | reject => []
  | pure a => [a]
  | send k q g => flat_map (fun j => choices (g j)) (heights k q)
  end.
Definition digit (z:bool) : word := if z then T else [false].
Definition clear c := ctl (pos c) 0 (carry c).
Definition variants c z := choices (supply 40 (clear c) (digit z)).
Lemma variants_grow i c z : variants (grow i c) z=variants c z.
Proof.
  assert (E:clear (grow i c)=clear c) by reflexivity.
  unfold variants. rewrite E. reflexivity.
Qed.
Local Opaque variants.
Definition update c z := map (grow (num c)) (variants c z).
Fixpoint updates c (w:word) :=
  match w with [] => [c] | z::v => flat_map (fun b => updates b v) (update c z) end.
Definition give (e:event) :=
  let '(k,q) := e in
  match q with 0 => true::zeros (Nat.pred k) | 2 => true::zeros k | _ => [] end.
Definition afforded (e:event) c := match snd e with 0 => true | _ => full c end.
Definition commit (e:event) c := match snd e with 0 => c | _ => drop c end.
Lemma update_more i c z b :
  In b (update (grow i c) z) ->
  exists a, In a (update c z) /\ b=grow i a.
Proof.
  unfold update. rewrite !in_map_iff. intros [w [<- H]].
  rewrite variants_grow in H. exists (grow (num c) w). split; [apply in_map; exact H|].
  rewrite grow_add. reflexivity.
Qed.
Lemma updates_more i c w b :
  In b (updates (grow i c) w) ->
  exists a, In a (updates c w) /\ b=grow i a.
Proof.
  revert c; induction w as [|z w IH]; intros c H.
  - destruct H as [<-|[]]. exists c. split; [left|]; reflexivity.
  - apply in_flat_map in H as [d [A B]]. apply update_more in A as [v [Q ->]].
    apply IH in B as [a [J ->]]. exists a. split; [apply in_flat_map; exists v; auto|reflexivity].
Qed.
Lemma afford_more {e c} i :
  afforded e c=true -> afforded e (grow i c)=true /\ commit e (grow i c)=grow i (commit e c).
Proof.
  unfold afforded,commit. destruct (snd e); [auto|].
  intro H. split; [apply full_grow|apply drop_grow]; exact H.
Qed.

Definition below a b := exists i, b=grow i a.
Definition covered (l:list control) c := exists a, In a l /\ below a c.
Lemma below_refl c : below c c.
Proof. exists 0. rewrite grow_0. reflexivity. Qed.
Lemma below_trans a b c : below a b -> below b c -> below a c.
Proof. intros [i ->] [j ->]. exists (j+i). apply grow_add. Qed.
Lemma cover_in c l : In c l -> covered l c.
Proof. intro E. exists c. split; [exact E|apply below_refl]. Qed.
Definition seen a b := match stable a b with Some _ => true | None => false end.
Lemma seen_ok a b : seen a b=true -> below a b.
Proof. unfold seen. destruct (stable a b) eqn:E; [exists n; apply stable_ok,E|discriminate]. Qed.
Definition contains l r := forallb (fun x => existsb (fun y => seen y x) l) r.
Lemma contains_ok l r c : contains l r=true -> covered r c -> covered l c.
Proof.
  unfold contains. intros H [a [I J]].
  apply forallb_forall with (x:=a) in H; [|assumption].
  apply existsb_exists in H as [b [K E]]. exists b. split; [assumption|].
  eapply below_trans; [apply seen_ok,E|exact J].
Qed.
Definition clipped c := ctl (pos c) (Nat.min 8 (num c)) (carry c).
Fixpoint insert c (l:list control) : list control :=
  match l with
  | [] => [c]
  | a::r => if seen a c then l else if seen c a then c::r else a::insert c r
  end.
Fixpoint compact l :=
  match l with [] => [] | a::r => insert (clipped a) (compact r) end.

(* Only inclusion is needed. [compact] is an untrusted proposal. *)
Definition advance e l : option (list control) :=
  let v := flat_map (fun c => updates c (give e)) l in
  let w := map (commit e) v in
  let r := compact w in
  if andb (forallb (afforded e) v) (contains r w) then Some r else None.
Lemma advance_ok {e l r c b} :
  advance e l=Some r -> covered l c -> In b (updates c (give e)) ->
  afforded e b=true /\ covered r (commit e b).
Proof.
  unfold advance.
  destruct (andb _ _) eqn:F; [|discriminate]. intro E; inversion E; subst r.
  apply Bool.andb_true_iff in F as [F K].
  intros [a [I [i ->]]] H. apply updates_more in H as [d [G ->]].
  assert (J:In d (flat_map (fun c => updates c (give e)) l)).
  { apply in_flat_map. exists a. auto. }
  apply forallb_forall with (x:=d) in F; [|exact J].
  apply (afford_more i) in F as [A B]. split; [exact A|].
  rewrite B. eapply contains_ok; [exact K|]. exists (commit e d). split; [apply in_map,J|exists i; reflexivity].
Qed.

Fixpoint safe (a:events) (post:control -> Prop) c : Prop :=
  match a with
  | [] => post c
  | e::v => forall b, In b (updates c (give e)) ->
      afforded e b=true /\ safe v post (commit e b)
  end.
Definition protects a l r := forall c, covered l c -> safe a (covered r) c.
Lemma safe_app a b (P Q:control -> Prop) c :
  safe a P c -> (forall d, P d -> safe b Q d) -> safe (a++b) Q c.
Proof.
  revert c; induction a; intros c A B; [apply B,A|].
  intros d I. destruct (A _ I) as [H G]. split; [exact H|]. eapply IHa; eauto.
Qed.
Lemma protect_app a b l m r :
  protects a l m -> protects b m r -> protects (a++b) l r.
Proof. intros A B c H. eapply safe_app; [apply A,H|apply B]. Qed.
Fixpoint scan a l :=
  match a with
  | [] => Some l
  | e::v => match advance e l with None => None | Some m => scan v m end
  end.
Lemma scan_ok a l r : scan a l=Some r -> protects a l r.
Proof.
  revert l; induction a as [|e a IH]; intros l E c V; cbn [scan] in E.
  - inversion E; subst r. exact V.
  - destruct (advance e l) eqn:G; [|discriminate].
    intros b H. destruct (advance_ok G V H) as [A B].
    split; [assumption|]. eapply IH; eauto.
Qed.

Lemma protect_loop a l r n :
  protects a l r -> contains l r=true -> protects (copies n a) l l.
Proof.
  intros V C. induction n.
  - intros x H. exact H.
  - cbn [copies]. eapply protect_app; [exact V|].
    intros x P. apply IHn. eapply contains_ok; eauto.
Qed.
Fixpoint many f a n l :=
  match n,f with
  | 0,_ => Some l
  | _,0 => None
  | S i,S j =>
    match scan a l with
    | None => None
    | Some r => if contains l r then Some l else many j a i r
    end
  end.
Lemma many_ok f a n l r :
  many f a n l=Some r -> protects (copies n a) l r.
Proof.
  revert n l. induction f as [|f IH]; intros [|n] l E; cbn [many] in E;
    try discriminate; try solve [inversion E; subst; intros c H; exact H].
  destruct (scan a l) as [u|] eqn:J; [|discriminate].
  destruct (contains l u) eqn:C.
  - inversion E; subst. eapply protect_loop; [apply scan_ok,J|exact C].
  - cbn [copies]. eapply protect_app; [apply scan_ok,J|eapply IH; eauto].
Qed.
Fixpoint schedule (a:blocks) l :=
  match a with
  | [] => Some l
  | (p,n)::v => match many 10 p n l with None => None | Some m => schedule v m end
  end.
Lemma schedule_ok {a l r} : schedule a l=Some r -> protects (expand a) l r.
Proof.
  revert l; induction a as [|[p n] a IH]; intros l E; cbn [schedule] in E.
  - inversion E; subst. intros c H. exact H.
  - destruct (many 10 p n l) as [m|] eqn:F; [|discriminate].
    cbn [expand]. eapply protect_app; [eapply many_ok; exact F|apply IH,E].
Qed.
Definition funded (l:list control) := forallb (fun c => 4 <=? num c) l.
Lemma funded_ok {l c} : funded l=true -> covered l c -> 4 <= num c.
Proof.
  unfold funded. intros H [a [A [i ->]]]. apply forallb_forall with (x:=a) in H; [|exact A].
  apply Nat.leb_le in H. cbn [grow num]. lia.
Qed.
Definition checked_script s :=
  match schedule s [start] with Some l => funded l | None => false end.
Lemma checked_ok s :
  checked_script s=true -> safe (expand s) (fun c => 4 <= num c) start.
Proof.
  unfold checked_script. destruct (schedule s [start]) as [r|] eqn:E; [|discriminate].
  intro H. rewrite <-app_nil_r with (l:=expand s). eapply safe_app.
  - apply (schedule_ok E), cover_in. left. reflexivity.
  - intros c G. exact (funded_ok H G).
Qed.
End Margin.
Import Margin.

Module Source.

Fixpoint parts (w:blocks) : blocks*nat :=
  match w with
  | [(_,n);_] => ([],n)
  | a::v => let '(p,n) := parts v in (a::p,n)
  | [] => ([],0)
  end.
Definition opening := fst (parts script).
Definition count := snd (parts script).
Lemma initial_margin : checked_script opening=true.
Proof. Helper.vm_check_eq. Qed.
Lemma initial_margin_ok :
  safe (expand opening) (fun c => 4 <= num c) start.
Proof. exact (checked_ok opening initial_margin). Qed.
Lemma initial_size : 1000 <= count.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.

Lemma shape : script=opening++endscript count.
Proof. Helper.vm_check_eq. Qed.
End Source.
Import Source.

Module Grammar.

(* h=1 is a sentinel. Keep six digits and the leading sentinel thereafter. *)
Definition next (h:nat) (z:bool) : option nat :=
  let u := h+h+(if z then 1 else 0) in
  if h <? 64 then
    match u with 3|7|14|29|59|118|119 => Some u | _ => None end
  else
    let w := if h <? 96 then u-128 else u-192 in
    match w with 0|1|2|3|5|8|10|16|21|32|33|48|56 => None | _ => Some (64+w) end.
Fixpoint consume h w :=
  match w with
  | [] => Some h
  | z::v => match next h z with Some j => consume j v | None => None end
  end.
Definition permitted h e :=
  match e with
  | (S _,0) | (S _,1) | (S _,2) => consume h (give e)
  | _ => None
  end.
Fixpoint follow h e :=
  match e with
  | [] => Some h
  | a::w => match permitted h a with Some j => follow j w | None => None end
  end.
Lemma follow_app h i j a b :
  follow h a=Some i -> follow i b=Some j -> follow h (a++b)=Some j.
Proof.
  revert h; induction a; intros h H G; cbn [follow app] in *.
  - inversion H; subst. exact G.
  - destruct (permitted h a); [eapply IHa; eassumption|discriminate].
Qed.
Lemma follow_loop h a n : follow h a=Some h -> follow h (copies n a)=Some h.
Proof. intro H. induction n; [reflexivity|eapply follow_app; eauto]. Qed.
Fixpoint iterate f a n h :=
  match n,f with
  | 0,_ => Some h
  | _,0 => None
  | S i,S j =>
    match follow h a with
    | None => None
    | Some u => if u=?h then Some h else iterate j a i u
    end
  end.
Lemma iterate_ok f a n h j : iterate f a n h=Some j -> follow h (copies n a)=Some j.
Proof.
  revert h n; induction f; intros h [|n] H; cbn [iterate] in H; try exact H; try discriminate.
  destruct (follow h a) as [u|] eqn:E; [|discriminate].
  destruct (u=?h) eqn:K.
  - apply Nat.eqb_eq in K. inversion H; subst. apply follow_loop, E.
  - eapply follow_app; [apply E|apply IHf,H].
Qed.
Fixpoint read_blocks h a :=
  match a with
  | [] => Some h
  | (p,n)::r =>
    match iterate 8 p n h with None => None | Some j => read_blocks j r end
  end.
Lemma read_ok h a j : read_blocks h a=Some j -> follow h (expand a)=Some j.
Proof.
  revert h; induction a as [|[p n] a IH]; intros h H; [exact H|].
  cbn [read_blocks] in H. destruct (iterate 8 p n h) eqn:G; [|discriminate].
  eapply follow_app; [eapply iterate_ok; exact G|apply IH,H].
Qed.
Lemma opening_read : read_blocks 1 opening=Some 116.
Proof. Helper.vm_check_eq. Qed.
End Grammar.
Import Grammar.

Module Interface.

Definition permission := nat -> control -> stack -> Prop.
Definition lawful (R:permission) :=
  forall h c t z j, R h c t -> next h z=Some j ->
    exists b u, eval (supply 40 c (digit z)) t b u /\
                In b (variants c z) /\ R j (clear b) u.

Fixpoint bits (w:word) : word :=
  match w with [] => [] | z::v => digit z++bits v end.
Lemma bits_zeros n : bits (zeros n)=zeros n.
Proof. induction n; [reflexivity|]. cbn in *. congruence. Qed.
Lemma clear_grow c i : clear (grow i c)=clear c.
Proof. reflexivity. Qed.
Lemma clear_commit c e : clear (commit e c)=clear c.
Proof. unfold commit; destruct (snd e); reflexivity. Qed.
Lemma supply_use f c w x s t b u :
  view x s c t -> eval (supply f (clear c) w) t b u ->
  view (x++w) s (grow (num c) b) u.
Proof.
  intros V E. eapply supply_ok; [exact V|].
  pose proof (feed_grow (num c) _ _ _ _ _ _ _ E) as P.
  unfold supply. cbn [clear pos num carry] in P.
  rewrite Nat.add_0_r in P. exact P.
Qed.

Lemma variants_clear c z : variants (clear c) z=variants c z.
Proof.
  assert (E:clear (clear c)=clear c) by reflexivity.
  unfold variants. rewrite E. reflexivity.
Qed.
Local Opaque variants.
Lemma supply_line (R:permission) (H:lawful R) h j c x s t w :
  R h (clear c) t -> view x s c t -> consume h w=Some j ->
  exists b u, In b (updates c w) /\ R j (clear b) u /\ view (x++bits w) s b u.
Proof.
  revert h c x t; induction w as [|z w IH]; intros h c x t G V E.
  - cbn in E. inversion E; subst. exists c,t. cbn [bits]. rewrite app_nil_r.
    split; [left; reflexivity|auto].
  - cbn [consume] in E. destruct (next h z) as [i|] eqn:P; [|discriminate].
    destruct (H _ _ _ _ _ G P) as [d [l [D [Y Z]]]].
    pose proof (supply_use 40 c (digit z) x s t d l V D) as K.
    rewrite <-(clear_grow d (num c)) in Z.
    destruct (IH _ _ _ _ Z K E) as [b [u [B [F Tt]]]].
    exists b,u. cbn [bits]. rewrite app_assoc. split; [|auto].
    apply in_flat_map. exists (grow (num c) d). split; [|exact B].
    apply in_map. rewrite variants_clear in Y. exact Y.
Qed.

Lemma permit_consume {h k q j} :
  permitted h (k,q)=Some j -> 1<=k /\ q<=2 /\ consume h (give (k,q))=Some j.
Proof. destruct k as [|k], q as [|[|[|q]]]; intro H; try discriminate;repeat split;auto;lia. Qed.
Lemma commit_ok {k q x s b u} :
  1<=k -> q<=2 ->
  view (x++bits (give (k,q))) s b u -> afforded (k,q) b=true ->
  exists y r, reply k q (standard k q) (x::s) (y::r) /\ view y r (commit (k,q) b) u.
Proof.
  destruct k as [|k], q as [|[|[|q]]]; intros K L; try lia; intros V G.
  - change (view (x++digit true++bits (zeros k)) s b u) in V.
    rewrite bits_zeros in V. exists (push x (S k)),s. split; [apply reply_D|exact V].
  - change (view (x++[]) s b u) in V. rewrite app_nil_r in V.
    destruct (view_full V G) as [y [r [P Q]]].
    exists y,r. split; [apply done_single,P|exact Q].
  - change (view (x++digit true++bits (zeros (S k))) s b u) in V.
    rewrite bits_zeros in V.
    destruct (view_full V G) as [y [r [P Q]]].
    exists y,r. split; [apply double_supply,P|exact Q].
Qed.
Lemma source_run (R:permission) (H:lawful R) e h j x s c t post :
  R h (clear c) t -> view x s c t -> follow h e=Some j -> safe e post c ->
  exists y r b u, normal e (x::s) (y::r) /\ view y r b u /\ R j (clear b) u /\ post b.
Proof.
  revert h x s c t; induction e as [|[k q] e IH]; intros h x s c t A V F G.
  - cbn in F. inversion F; subst. exists x,s,c,t. split; [reflexivity|auto].
  - cbn [follow] in F. destruct (permitted h (k,q)) as [i|] eqn:E; [|discriminate].
    destruct (permit_consume E) as [K [Q' U]].
    destruct (supply_line R H _ _ _ _ _ _ _ A V U)
      as [b [u [B [J D]]]].
    destruct (G b B) as [P Q].
    destruct (commit_ok K Q' D P) as [y [l [Y L]]].
    rewrite <-(clear_commit b (k,q)) in J.
    destruct (IH _ _ _ _ _ J L F Q) as [z [r [d [w [Z W]]]]].
    exists z,r,d,w. split; [exists (y::l); auto|exact W].
Qed.
Local Opaque opening script.
Theorem opening_run (R:permission) :
  lawful R -> R 1 (clear start) (awakeO::newborn 18) ->
  exists y r b u, normal (expand opening) (born 18) (y::r) /\
    view y r b u /\ R 116 (clear b) u /\ 4 <= num b.
Proof.
  intros H M.
  exact (source_run R H _ _ _ _ _ _ _ _ M (seed_E 18)
    (read_ok 1 opening 116 opening_read) initial_margin_ok).
Qed.
End Interface.
Import Interface.

Module Joint.

Definition idle d := ctl Idle 0 d.
Definition ask k := ctl (Busy (Ask k)) 0 0.
Definition back h := ctl (Busy (Back h)) 0 0.
Definition fronts :=
  [idle 0;ask 1;ask 2;back 0;back 3;back 4;idle 1;idle 2;
   ctl (Busy (Ask 2)) 0 1;ask 3;ask 4;back 1;back 5;back 6;
   ctl (Busy (Ask 1)) 0 1;ctl (Busy (Back 0)) 0 1;back 2;back 7;back 8].
Definition same x y :=
  if spot_eq (pos x) (pos y) then carry x =? carry y else false.
Definition equal x y := andb (same x y) (num x =? num y).
Lemma equal_ok x y : equal x y=true <-> x=y.
Proof.
  destruct x as [a b c],y as [d e f]. unfold equal,same. cbn [pos num carry].
  rewrite andb_true_iff. destruct (spot_eq a d); rewrite !Nat.eqb_eq.
  - split; [intros [-> ->]; congruence|intro H; inversion H; auto].
  - split; [intros [H _]; discriminate|congruence].
Qed.
Definition setnum n c := ctl (pos c) n (carry c).
Definition children :=
  flat_map (fun c => map (fun n => setnum n c)
    (seq (active (pos c)) (10-active (pos c)))) fronts.

(* Up to nine child credits are retained. A right-end state with nine
   denotes any larger count; for a decrease allow both eight and nine. *)
Definition raised c b :=
  let n := Nat.min 9 (num b+(num c-3)) in
  let v := setnum n b in
  if andb (num c=?9) (n<?9) then [v;setnum 9 b] else [v].
Definition child_step c k q :=
  if andb (1<=?k) (andb (k<=?4) (if q=?2 then k<=?2 else q<=?1)) then
    flat_map
      (fun bh =>
        let '(b,h) := bh in
        if andb (existsb (same b) fronts) (existsb (Nat.eqb h) (heights k q))
        then map (fun d => (d,h)) (raised c b) else [])
      (choices (request 40 (setnum (Nat.min 3 (num c)) c) k q))
  else [].
Fixpoint pair_choices {X} (v:tree X) y : list (X*control) :=
  match v with
  | reject => []
  | pure b => [(b,y)]
  | send k q g => flat_map (fun dh => pair_choices (g (snd dh)) (fst dh))
                                  (child_step y k q)
  end.
Definition joint_bit z (p:control*control) :=
  pair_choices (supply 40 (fst p) (digit z)) (snd p).
Definition joint x y :=
  flat_map (joint_bit false)
   (flat_map (joint_bit true) (joint_bit true (x,y))).
Fixpoint index c l :=
  match l with [] => 0 | a::r => if same c a then 0 else S (index c r) end.

Definition good x :=
  existsb (same x) [ask 2; idle 2; idle 1; ctl (Busy (Back 0)) 0 1].
Definition credit x := if same x (ctl (Busy (Back 0)) 0 1) then 1 else 0.
(* A zero rank requires sufficient credit now and at every successor.
   Otherwise one pays a round. Start from zero; the checker below,
   not convergence or the number of iterations, certifies the result. *)
Definition bounds := list (list nat).
Definition pair_entry (t:bounds) x y :=
  nth (index y fronts*10+num y) (nth (index x fronts) t []) 0.
Definition constraints :=
  let cost x p:=let '(b,u):=p in
    (index b fronts,index u fronts*10+num u,2+credit b<=?num b+credit x) in
  let entry x y := (andb (good x) (8<=?num y),map (cost x) (joint x y)) in
  map (fun x=>flat_map (fun z=>map (fun n=>
    if n <? active (pos z) then (false,[]) else entry x (setnum n z)) (seq 0 10)) fronts) fronts.
Definition relax (t:bounds) :=
  let visit p:=let '(free,l):=p in
    fold_left (fun r triple=>let '(i,j,paid):=triple in
      let q:=nth j (nth i t []) 0 in
      if andb paid (q=?0) then r else Nat.max r (S q))
      l (if (free:bool) then 0 else 1) in
  map (map visit) constraints.
Definition ranks := Nat.iter 35 relax [].
Definition rank := pair_entry ranks.
Definition progress_test x r (p:control*control) :=
  let '(b,u) := p in
  andb (existsb (equal (clear b)) fronts)
  (andb (existsb (equal u) children)
  (andb (rank (clear b) u<=?Nat.pred r)
    (if r=?0 then 2+credit b<=?num b+credit x else true))).
Definition test x y :=
  let r := rank x y in
  andb (r<=?34)
  (andb (if r=?0 then andb (good x) (8<=?num y) else true)
        (forallb (progress_test x r) (joint x y))).
Lemma checked : forallb (fun x => forallb (test x) children) fronts=true.
Proof. Helper.vm_check_eq. Qed.

Local Opaque fronts children rank good credit joint.
Definition pair_valid x y := In x fronts /\ In y children.
Lemma test_ok {x y} : pair_valid x y -> test x y=true.
Proof.
  intros [X Y]. pose proof checked as H.
  apply forallb_forall with (x:=x) in H; [|exact X].
  apply forallb_forall with (x:=y) in H; [|exact Y]. exact H.
Qed.
Lemma membership c l : existsb (equal c) l=true -> In c l.
Proof.
  intros H. apply existsb_exists in H as [a [A E]]. apply equal_ok in E. subst. exact A.
Qed.
Lemma rank_bound {x y} :
  pair_valid x y -> rank x y <= 34.
Proof.
  intro V. pose proof (test_ok V) as H. unfold test in H.
  apply andb_true_iff in H as [P _]. apply Nat.leb_le,P.
Qed.
Lemma rank_end {x y} :
  pair_valid x y -> rank x y=0 -> good x=true /\ 8 <= num y.
Proof.
  intros V E. pose proof (test_ok V) as H. unfold test in H. rewrite E in H.
  cbn [Nat.eqb] in H. rewrite !andb_true_iff in H.
  destruct H as [_ [[A B] _]]. split; [assumption|apply Nat.leb_le,B].
Qed.
Lemma rank_step x y b u :
  pair_valid x y -> In (b,u) (joint x y) ->
  pair_valid (clear b) u /\
  rank (clear b) u <= Nat.pred (rank x y) /\
  (rank x y=0 -> 2+credit b <= num b+credit x).
Proof.
  intros V P. pose proof (test_ok V) as H. unfold test in H.
  rewrite !andb_true_iff in H. destruct H as [_ [_ H]].
  apply forallb_forall with (x:=(b,u)) in H; [|exact P].
  unfold progress_test in H. rewrite !andb_true_iff in H.
  destruct H as [A [B [J K]]].
  split; [split; apply membership; assumption|]. split.
  - apply Nat.leb_le,J.
  - intro E. rewrite E in K. apply Nat.leb_le,K.
Qed.
End Joint.
Import Joint.

Module Pulse.

Definition payment c :=
  match pos c with
  | Busy (Ask 1) | Busy (Ask 2) | Busy (Back 0) | Busy (Back 1) => 1
  | _ => 0
  end.
Definition unit := [true;true;false].
Definition compensated c b :=
  andb (existsb (equal (clear b)) fronts)
       (1+payment b <=? num b+payment c).
Lemma verified :
  forallb (fun c => forallb (compensated c) (updates c unit)) fronts=true.
Proof. Helper.vm_check_eq. Qed.
Local Opaque fronts variants.
Lemma compensation {c b} :
  In c fronts -> In b (updates c unit) ->
  In (clear b) fronts /\ 1+payment b <= num b+payment c.
Proof.
  intros C B. pose proof verified as H.
  apply forallb_forall with (x:=c) in H; [|assumption].
  apply forallb_forall with (x:=b) in H; [|assumption].
  apply andb_true_iff in H as [F G]. split; [apply membership,F|apply Nat.leb_le,G].
Qed.

Inductive path : control -> stack -> word -> control -> stack -> Prop :=
| stop c t : path c t [] c t
| letter c t z b u w d v :
    eval (supply 40 (clear c) (digit z)) t b u ->
    In b (variants c z) ->
    path (grow (num c) b) u w d v ->
    path c t (z::w) d v.

Lemma path_in {c t w d v} : path c t w d v -> In d (updates c w).
Proof.
  induction 1; [left; reflexivity|]. apply in_flat_map.
  exists (grow (num c) b). split; [apply in_map|]; assumption.
Qed.
Lemma path_offset {c t w d v} :
  path c t w d v ->
  forall i x s, view x s (grow i c) t -> view (x++bits w) s (grow i d) v.
Proof.
  induction 1; intros i x s V.
  - cbn [bits]. rewrite app_nil_r. assumption.
  - cbn [bits]. rewrite app_assoc. apply IHpath.
    assert (E:clear (grow i c)=clear c) by reflexivity.
    assert (G:eval (supply 40 (clear (grow i c)) (digit z)) t b u).
    { rewrite E. exact H. }
    rewrite grow_add. exact (supply_use 40 (grow i c) (digit z) x s t b u V G).
Qed.
Lemma clear_end c : grow (num c) (clear c)=c.
Proof. unfold grow,clear. cbn. rewrite Nat.add_0_r. destruct c. reflexivity. Qed.
Lemma path_use {c t w d v x s} :
  path (clear c) t w d v -> view x s c t -> view (x++bits w) s (grow (num c) d) v.
Proof.
  intros P H. apply (path_offset P). rewrite clear_end. exact H.
Qed.

Definition enough c := 3+payment c <= num c.
Definition after c b := drop (grow (num c) b).
Lemma after_pos c b : clear (after c b)=clear b.
Proof. reflexivity. Qed.
Lemma after_count c b : enough c -> S (num (after c b))=num c+num b.
Proof. unfold enough,after,drop,grow. cbn [num]. lia. Qed.
Lemma after_enough c b :
  enough c -> 1+payment b <= num b+payment (clear c) -> enough (after c b).
Proof.
  unfold enough,after,drop,grow,payment,clear. cbn [num pos]. lia.
Qed.
Lemma pc_use {x s c t b u} k :
  enough c -> view x s c t -> path (clear c) t unit b u ->
  exists y r, normal (pc k) (x::s) (y::r) /\ view y r (after c b) u.
Proof.
  intros H V P. pose proof (path_use P V) as M.
  replace (x++bits unit) with (D12 x) in M by
    (unfold D12,push; rewrite <-app_assoc; reflexivity).
  assert (F:full (grow (num c) b)=true).
  { apply Nat.ltb_lt. cbn [grow num pos]. unfold enough in H.
    destruct (pos b); cbn [active]; lia. }
  destruct (view_full M F) as [y [r [G Y]]].
  exists y,r. split; [|exact Y].
  eexists; split; [apply reply_D|]. eexists; split; [apply reply_D|].
  exists (y::r). split; [apply done_single,G|reflexivity].
Qed.
End Pulse.
Import Pulse.

Module Long.

(* A child may still be waiting for the end of its initial handshake.
   In that case each incoming 110 must eat at least one handshake symbol. *)
Inductive mark := waiting (left:nat) | running (child:control).
Definition proper m :=
  match m with waiting n => 1<=n<=6 | running y => In y children end.
Definition lag x m :=
  match m with waiting n => 34+n | running y => rank x y end.
Definition transition x m b j :=
  match m,j with
  | waiting n,waiting k => k<n
  | waiting _,running _ => True
  | running y,running u => In (b,u) (joint x y)
  | running _,waiting _ => False
  end.
Definition system := nat -> control -> stack -> mark -> Prop.
Definition engine (P:system) :=
  forall i x t m, P i x t m -> In x fronts /\ proper m /\
    exists b u j, path x t unit b u /\ transition x m b j /\ P (S i) (clear b) u j.
Definition reset_point (P:system) c t := exists m, P 0 c t m.
Definition mature i c m :=
  enough c /\ lag (clear c) m <= 40-i /\ i+credit (clear c)<=num c+41.
Local Opaque children fronts rank joint.
Lemma lag_bound {x m} : In x fronts -> proper m -> lag x m <= 40.
Proof.
  intros X H. destruct m as [n|y]; unfold lag.
  - cbn [proper] in H. lia.
  - pose proof (@rank_bound x y (conj X H)). lia.
Qed.
Lemma lag_step {x m b j} :
  In x fronts -> proper m -> In (clear b) fronts -> proper j ->
  transition x m b j ->
  lag (clear b) j <= Nat.pred (lag x m) /\
  (lag x m=0 -> 2+credit (clear b) <= num b+credit x).
Proof.
  intros X M B J H.
  destruct m as [n|y],j as [k|u]; cbn [lag transition proper] in *.
  - lia.
  - pose proof (rank_bound (conj B J)). lia.
  - contradiction.
  - destruct (rank_step x y b u (conj X M) H) as [_ [Q C]].
    split; [assumption|].
    replace (credit (clear b)) with (credit b) by reflexivity. exact C.
Qed.
Lemma credit_bound x : credit x <= 1.
Proof. unfold credit. destruct (same _ _); lia. Qed.
Lemma pay_bound x : payment x <= 1.
Proof. unfold payment. destruct (pos x) as [|[[|[|[|k]]]|[|[|k]]]]; lia. Qed.
Lemma mature_init x m :
  4<=num x -> In (clear x) fronts -> proper m -> mature 0 x m.
Proof.
  intros N F M. pose proof (lag_bound F M).
  pose proof (credit_bound (clear x)). pose proof (pay_bound x).
  unfold mature,enough. lia.
Qed.

Lemma mature_progress i c t b u m j :
  In (clear c) fronts -> proper m -> proper j ->
  path (clear c) t unit b u -> transition (clear c) m b j ->
  mature i c m -> mature (S i) (after c b) j.
Proof.
  intros X M J G H [E [L V]].
  destruct (compensation X (path_in G)) as [Y W].
  destruct (lag_step X M Y J H) as [D F].
  pose proof (after_count _ b E) as K.
  unfold mature. rewrite after_pos. split; [apply after_enough; assumption|].
  pose proof (credit_bound (clear b)).
  destruct (Nat.le_gt_cases 40 i).
  - assert (L0:lag (clear c) m=0) by lia. specialize (F L0). lia.
  - lia.
Qed.
Section Bound.
Variable P:system.
Hypothesis progress : engine P.
Definition sustain i c t := exists m, P i (clear c) t m /\ mature i c m.
Lemma start_run c t :
  4<=num c -> reset_point P (clear c) t -> sustain 0 c t.
Proof.
  intros C [m H]. exists m. split; [exact H|].
  destruct (progress _ _ _ _ H) as [Y [M _]]. apply mature_init; assumption.
Qed.
Lemma next_run i k x s c t :
  sustain i c t -> view x s c t ->
  exists y r b u, normal (pc k) (x::s) (y::r) /\ view y r b u /\ sustain (S i) b u.
Proof.
  intros [m [F D]] V. destruct (progress _ _ _ _ F) as [X [M [b [u [j [G [H B]]]]]]].
  destruct (progress _ _ _ _ B) as [_ [J _]].
  destruct (pc_use k (proj1 D) V G) as [y [r [Tt W]]].
  exists y,r,(after c b),u. split; [exact Tt|]. split; [exact W|].
  exists j. split; [rewrite after_pos; assumption|].
  exact (mature_progress i c t b u m j X M J G H D).
Qed.
Lemma long_run n i x s c t :
  sustain i c t -> view x s c t ->
  exists y r b u, normal (expand (endscript n)) (x::s) (y::r) /\
    view y r b u /\ sustain (i+(2*n+1)) b u.
Proof.
  revert i x s c t. induction n as [|n IH]; intros i x s c t H V.
  - replace (i+(2*0+1)) with (S i) by lia. apply (next_run i 2 x s c t H V).
  - destruct (next_run i 2 x s c t H V) as [y [r [b [u [H1 [V1 M1]]]]]].
    destruct (next_run _ 3 _ _ _ _ M1 V1) as [z [l [d [w [H2 [V2 M2]]]]]].
    destruct (IH _ _ _ _ _ M2 V2) as [a [v [g [q [H3 [V3 M3]]]]]].
    exists a,v,g,q. split.
    + change (normal (pc 2++pc 3++expand (endscript n)) (x::s) (a::v)).
      apply normal_app. exists (y::r). split; [assumption|].
      apply normal_app. exists (z::l). auto.
    + replace (i+(2*S n+1)) with (S (S i)+(2*n+1)) by lia. auto.
Qed.
End Bound.

Definition settled (P:system) s :=
  exists x l c t y n, s=x::l /\ view x l c t /\
    P (2*n+1) (clear c) t (running y) /\ 1000<=n /\
    good (clear c)=true /\ 8<=num y /\ 1001<=num c.

Lemma complete_round (P:system) n x s c t :
  engine P -> 1000<=n -> 4<=num c ->
  reset_point P (clear c) t -> view x s c t ->
  exists v, normal (expand (endscript n)) (x::s) v /\ settled P v.
Proof.
  intros G N C R V.
  pose proof (start_run P G _ _ C R) as H.
  destruct (long_run P G n 0 _ _ _ _ H V)
    as [a [r [b [u [A [B [m [D [E [L K]]]]]]]]]].
  exists (a::r). split; [exact A|].
  replace (0+(2*n+1)) with (2*n+1) in * by lia.
  destruct (G _ _ _ _ D) as [X [M _]].
  destruct m as [j|y]; [cbn [lag] in L; lia|].
  assert (Z:rank (clear b) y=0) by (cbn [lag] in L; lia).
  destruct (rank_end (conj X M) Z) as [Q W].
  exists a,r,b,u,y,n. split; [reflexivity|]. split; [exact B|].
  split; [exact D|]. split; [exact N|]. split; [exact Q|]. split; [exact W|]. lia.
Qed.
End Long.
Import Long.

Module Change.

Fixpoint cost (w:events) :=
  match w with
  | [] => 0
  | (_,q)::r => match q with 0 => cost r | _ => S (cost r) end
  end.

(* One can retire X after the remaining fixed source prefix has
   determined the child traces within Y. Y's counter is accounted for
   separately; its readiness is proved, not stipulated. *)
Inductive pieces (P:system) : control -> stack -> events -> Prop :=
| terminal c t : reset_point P c t -> pieces P c t []
| part c t k q b u w :
    1<=k -> q<=2 -> path c t (give (k,q)) b u ->
    pieces P (clear b) u w -> pieces P c t ((k,q)::w).

Definition prepared (P:system) t w :=
  exists x s c u, t=x::s /\ view x s c u /\
    8<=num c /\ pieces P (clear c) u w.
Definition launched (P:system) t :=
  exists x s c u, t=x::s /\ view x s c u /\
    4<=num c /\ reset_point P (clear c) u.

Lemma pieces_ok P w x s c t :
  view x s c t -> pieces P (clear c) t w -> 4+cost w <= num c ->
  exists v, normal w (x::s) v /\ launched P v.
Proof.
  revert x s c t; induction w as [|[k q] w IH]; intros x s c t V H N.
  - inversion H; subst. exists (x::s). split; [reflexivity|].
    exists x,s,c,t. split; [reflexivity|]. split; [exact V|]. split; [exact N|assumption].
  - inversion H as [|a v i j b u l K Q G J]; subst.
    pose proof (path_use G V) as F.
    assert (M:4<=num (grow (num c) b)) by (cbn [grow num]; lia).
    assert (P':afforded (k,q) (grow (num c) b)=true).
    { destruct q; [reflexivity|]. apply Nat.ltb_lt. destruct (pos (grow (num c) b)); cbn [active]; lia. }
    destruct (commit_ok K Q F P') as [y [r [E Y]]].
    rewrite <-(clear_grow b (num c)), <-(clear_commit _ (k,q)) in J.
    assert (D:4+cost w<=num (commit (k,q) (grow (num c) b))).
    { destruct q; cbn [cost commit drop grow snd num] in *; lia. }
    destruct (IH _ _ _ _ Y J D) as [v [Z W]].
    exists v. split; [exists (y::r); auto|assumption].
Qed.
Lemma prepared_ok {P t w} :
  prepared P t w -> cost w<=4 ->
  exists v, normal w t v /\ launched P v.
Proof.
  intros [x [s [c [u [-> [V [M H]]]]]]] G.
  eapply pieces_ok; [exact V|exact H|lia].
Qed.

Definition extra b :=
  match pos b with Busy (Back _) => pc 3 | _ => [(3,1)] end.
Definition legal_end b :=
  match b with
  | ctl Idle _ 1 | ctl (Busy (Back 4)) _ 0 | ctl (Busy (Ask 3)) _ 0 => true
  | _ => false
  end.
Definition fee x :=
  match ideal (supply 40 x (D123 [])) with
  | None => []
  | Some (b,g) => g++extra b
  end.
Definition fee_ok x :=
  if good x then
    match ideal (supply 40 x (D123 [])) with
    | None => false
    | Some (b,g) => andb (legal_end b) (cost (g++extra b) <=? 4)
    end
  else true.
Lemma fee_check : forallb fee_ok fronts=true.
Proof. Helper.vm_check_eq. Qed.

Lemma swing b x s t u n :
  legal_end b=true -> num b=S n -> view x s b t -> normal (extra b) t u ->
  go (B0 1 (x::s) []) (B0 5 u [U n]).
Proof.
  destruct b as [[|[k|h]] m d]; cbn [num]; intros H E; subst m.
  - destruct d as [|[|d]]; try discriminate.
    intros G [v [P ->]]. eapply go_trans; [apply (tail6 n _ _ t G)|apply (P (U n) [])].
  - destruct d,k as [|[|[|[|k]]]]; try discriminate.
    intros [j [y [l [F [D V]]]]] [v [P ->]]. injection F as F. subst j.
    eapply go_trans; [apply (pending_tail D V)|apply (P (U n) [])].
  - destruct d,h as [|[|[|[|[|h]]]]]; try discriminate.
    intros [j [y [l [F [D V]]]]] G. injection F as F. subst j.
    eapply go_trans; [apply (pending_tail D V)|apply (pulse_free3 G)].
Qed.
Lemma retire_fee {P x s c t} :
  In (clear c) fronts -> good (clear c)=true -> 1001<=num c ->
  view x s c t -> prepared P t (fee (clear c)) ->
  exists n u, 1000<=n /\ launched P u /\ go (edge (x::s)) (B0 5 u [U n]).
Proof.
  intros I G N V H.
  pose proof fee_check as K. apply forallb_forall with (x:=clear c) in K; [|exact I].
  unfold fee_ok in K. rewrite G in K. unfold fee in H.
  destruct (ideal (supply 40 (clear c) (D123 []))) as [[b g]|] eqn:E; [|discriminate].
  apply andb_true_iff in K as [L C]. apply Nat.leb_le in C.
  destruct (prepared_ok H C) as [u [W Tt]].
  apply normal_app in W as [v [A B]].
  pose proof (supply_use 40 c (D123 []) x s t b v V (ideal_ok _ _ _ _ _ E A)) as M.
  replace (x++D123 []) with (D123 x) in M by
    (unfold D123,D12,push; rewrite !app_assoc,app_nil_r; reflexivity).
  exists (num c+num b-1),u. split; [lia|]. split; [assumption|].
  eapply go_trans; [apply terminal_last|].
  eapply swing; [| |exact M|exact B].
  - destruct b as [[|[i|j]] n d]; exact L.
  - cbn [grow num]. lia.
Qed.
End Change.
Import Change.

Module Goal.

Definition promotion (P:system) :=
  forall n x t y,
    1000<=n -> P (2*n+1) x t (running y) -> good x=true -> 8<=num y ->
    prepared P t (fee x).

Lemma next_edge (P:system) s :
  engine P -> promotion P -> settled P s ->
  exists t, go (edge s) (edge t) /\ settled P t.
Proof.
  intros G F [x [l [c [t [y [n [-> [V [A [N [H [W K]]]]]]]]]]]].
  destruct (G _ _ _ _ A) as [X _].
  destruct (retire_fee X H K V (F _ _ _ _ N A H W)) as [i [u [I [L D]]]].
  destruct L as [z [r [b [v [-> [Y [B R]]]]]]].
  destruct (complete_round _ _ _ _ _ _ G I B R Y) as [w [Q J]].
  exists w. split; [eapply go_trans; [exact D|apply end_run,Q]|assumption].
Qed.
Definition seed (R:permission) := R 1 (clear start) (awakeO::newborn 18).
Definition begin (R:permission) (P:system) :=
  forall c t, R 116 c t -> reset_point P c t.

Local Opaque count script opening.
Lemma first_edge (R:permission) (P:system) :
  seed R -> lawful R -> begin R P -> engine P ->
  exists s, go c0 (edge s) /\ settled P s.
Proof.
  intros S F B G.
  destruct (opening_run R F S) as [y [r [b [u [Y [V [H N]]]]]]].
  destruct (complete_round _ _ _ _ _ _ G initial_size N (B _ _ H) V)
    as [w [Q J]].
  exists w. split; [apply launch|assumption].
  rewrite shape,expand_app.
  exact (proj2 (normal_app (expand opening) (expand (endscript count)) (born 18) w)
      (ex_intro _ (y::r) (conj Y Q))).
Qed.

Theorem reduction R P :
  seed R -> lawful R -> begin R P -> engine P -> promotion P ->
  ~halts tm c0.
Proof.
  intros A B C D E. destruct (first_edge _ _ A B C D) as [w [W H]].
  eapply multistep_nonhalt; [apply progress_evstep,W|].
  exact (progress_nonhalt_cond tm stack w edge (settled P)
            (fun s => next_edge P s D E) H).
Qed.
End Goal.
Import Goal.

Module Credit.

Definition store p := match p with Idle => 0 | Busy (Ask k | Back k) => k end.
Definition cell c := store (pos c) + carry c.
Definition prize (a:answer) := cell (fst a) + snd a.
Definition sendcost k q := k+q+1.

(* Debit before entering a child; a child returns h units of change.
   This also bounds unfinished requests, not just complete paths. *)
Fixpoint priced {X} (w:X->nat) (v:tree X) (b:nat) : Prop :=
  match v with
  | reject => True
  | pure x => w x <= b
  | send k q g => sendcost k q <= b /\
      forall h, priced w (g h) (b-sendcost k q+h)
  end.
Lemma higher {X} w (v:tree X) a b :
  priced w v a -> a<=b -> priced w v b.
Proof.
  revert a b; induction v as [|x|k q f IH]; cbn; intros a b P L; [trivial|lia|].
  destruct P as [? G]. split; [lia|]. intros. eapply IH; [apply G|lia].
Qed.
Lemma priced_chain {X Y} (w:X->nat) (u:Y->nat) (v:tree X) g a m :
  priced w v a -> (forall x, priced u (g x) (w x + m)) ->
  priced u (chain v g) (a+m).
Proof.
  revert a; induction v as [|x|k q f IH]; cbn; intros a V G; auto.
  - eapply higher; [apply G|lia].
  - destruct V as [P Q]. split; [lia|]. intro h.
    eapply higher; [eapply IH; [apply Q|assumption]|lia].
Qed.
Lemma priced_feed fuel p n w :
  priced cell (feed fuel p n w) (store p + length w).
Proof.
  revert p n w. induction fuel as [|f IH]; intros; cbn [feed]; [exact I|].
  pose proof (split_spec w) as D.
  destruct (split_digit w) as [a [v|]]; subst w; unfold ones;
    rewrite ?app_length, repeat_length; cbn [length].
  - destruct p as [|[k|h]]; cbn [store priced].
    + eapply higher; [eapply IH|cbn [store]; lia].
    + unfold sendcost. split; [lia|]. intro j.
      eapply higher; [eapply IH|cbn [store]; lia].
    + destruct a as [|b]; eapply higher; [apply IH| |apply IH|];
      cbn [store]; unfold zeros,ones; rewrite !app_length, !repeat_length;
      cbn [length]; lia.
  - cbn. unfold cell; cbn; lia.
Qed.
Lemma priced_supply f c w :
  priced cell (supply f c w) (cell c + length w).
Proof.
  eapply higher; [apply priced_feed|].
  unfold cell,ones. rewrite app_length,repeat_length. lia.
Qed.
Lemma priced_reset f k m : priced prize (reset f k m) (m+k).
Proof.
  apply priced_chain with (w:=cell).
  - eapply higher; [apply priced_feed|]. unfold zeros. rewrite repeat_length. reflexivity.
  - intro; apply Nat.le_refl.
Qed.
Lemma priced_short f k p d :
  priced prize (short f k p d) (store p+d+sendcost (S k) 1).
Proof.
  unfold sendcost. destruct p as [|[i|h]]; cbn [short store].
  - destruct k; [exact I|]. cbn [priced]. unfold sendcost.
    split; [lia|]. intro. eapply higher; [apply priced_reset|lia].
  - cbn [priced]. unfold sendcost.
    split; [lia|]. intro. eapply higher; [apply priced_reset|lia].
  - destruct (orb _ _); [|exact I]. cbn [priced]. unfold sendcost.
    split; [lia|]. intro. eapply higher; [apply priced_reset|lia].
Qed.
Lemma priced_request {f c k q} :
  priced prize (request f c k q) (cell c+sendcost k q).
Proof.
  destruct k as [|k]; [exact I|]. destruct q as [|[|[|q]]]; [| | |exact I];
    cbn [request].
  - eapply higher; [eapply priced_chain with (m:=0); [apply priced_supply|intro; apply Nat.le_refl]|].
    unfold sendcost,zeros; cbn [length]; rewrite repeat_length; lia.
  - destruct (full c); [|apply priced_short]. cbn [priced]. unfold prize,cell,drop,sendcost.
    cbn [fst snd pos carry]. lia.
  - eapply higher; [eapply priced_chain with (m:=1); [apply priced_supply|]|].
    + intro x. destruct (full x); [|exact I]. apply Nat.le_refl.
    + unfold sendcost,zeros; cbn [length]; rewrite repeat_length; lia.
Qed.

Fixpoint mass n :=
  match n with
  | sleep p =>
    match p with g0 | g1 => 0 | g2 => 2 | g3 => 5 | g4 => 8 | g5 => 10 end
  | live c t => S (cell c + mass t)
  end.
Lemma gate_mass p k q n h :
  handshake p k q=Some (n,h) -> mass n+h<=mass (sleep p)+sendcost k q.
Proof.
  destruct p, k as [|[|[|[|k]]]], q as [|[|q]]; intro E; try discriminate;
  inversion E; subst; cbv; lia.
Qed.
End Credit.

Module Oracle.
Import Credit.

(* A protocol describes legal requests and possible responses at an
   annotated suffix of the stack. The annotation may depend on several
   following rows. Different proofs may annotate the same physical net
   with different states. *)
Record protocol (A:Type) := oracle {
  fits : A -> net -> Prop;
  allow : A -> nat -> nat -> Prop;
  offer : A -> nat -> nat -> nat -> A -> Prop
}.
Arguments oracle {A}.
Arguments fits {A}.
Arguments allow {A}.
Arguments offer {A}.

Section Proof.
Context {A:Type} (p:protocol A).
Fixpoint safe {X} (v:tree X) (a:A) (post:X->A->Prop) : Prop :=
  match v with
  | reject => False
  | pure x => post x a
  | send k q g => allow p a k q /\
    forall h b, offer p a k q h b -> safe (g h) b post
  end.

Definition responds a k q l h := exists b, offer p a k q h b /\ fits p b l.
Definition local a k q (l:net) :=
  match l with
  | sleep g => exists u h, handshake g k q=Some (u,h) /\ responds a k q u h
  | live c s => exists i, fits p i s /\
      safe (request 40 c k q) i
        (fun x j => forall t, fits p j t -> responds a k q (live (fst x) t) (snd x))
  end.
Definition consistent := forall a k q l, fits p a l -> allow p a k q -> local a k q l.
End Proof.
End Oracle.
Import Oracle.

Module Tower.
Import Credit.

Definition line := list (event*nat).
Record tri (X:Type) := corner { first:X; second:X; third:X }.
Arguments corner {X}.
Arguments first {X}.
Arguments second {X}.
Arguments third {X}.
Record point (G X:Type) := label { code:G; region:tri X }.
Arguments label {G X}.
Arguments code {G X}.
Arguments region {G X}.
Definition head {G X} (a:point G X) := first (region a).

(* G is the single-row contract index. X is the projected local
   configuration, with a slightly larger counter cap but no history. *)
Record outline (G X:Type) := shape {
  partner : G -> G -> Prop;
  accepts : G -> event -> Prop;
  change : G -> event -> nat -> G -> Prop;
  active_row : G -> control -> X -> Prop;
  pending_row : point G X -> gate -> Prop;
  represents : G -> X -> Prop;
  danger : X -> X -> event -> Prop;
  neighbors : X -> X -> Prop;
  recipe : X -> event -> nat -> X -> line -> Prop;
  permit : G -> line -> event -> Prop;
  finished : G -> line -> G -> Prop;
  protect : G -> tri X -> Prop
}.
Arguments partner {G X}.
Arguments accepts {G X}.
Arguments change {G X}.
Arguments active_row {G X}.
Arguments pending_row {G X}.
Arguments represents {G X}.
Arguments danger {G X}.
Arguments neighbors {G X}.
Arguments recipe {G X}.
Arguments permit {G X}.
Arguments finished {G X}.
Arguments protect {G X}.

(* Prefixes are recorded after each successful return. *)
Inductive trace {X:Type} (R:X->event->nat->X->Prop) (x:X) : line -> X -> Prop :=
| empty : trace R x [] x
| extend p y e h z : trace R x p y -> R y e h z -> trace R x (p++[(e,h)]) z.

Section Description.
Context {G X:Type} (o:outline G X).
Definition move1 x e h y := exists p, recipe o x e h y p.
Definition move2 (s:X*X) e h (u:X*X) :=
  neighbors o (fst u) (snd u) /\
  exists p, recipe o (fst s) e h (fst u) p /\ trace move1 (snd s) p (snd u).
Definition leftside (s:tri X) := (first s,second s).
Definition rightside (s:tri X) := (second s,third s).
Definition move3 (s:tri X) e h (u:tri X) :=
  neighbors o (first u) (second u) /\
  exists p, recipe o (first s) e h (first u) p /\
    trace move2 (rightside s) p (rightside u).
Lemma trace_left {s p t} :
  trace move2 s p t -> trace move1 (fst s) p (fst t).
Proof.
  induction 1 as [|p y e h z H IH [_ [w [F _]]]].
  - constructor.
  - eapply extend; [exact IH|exists w; assumption].
Qed.
Lemma trace_upper s p t :
  trace move3 s p t -> trace move2 (leftside s) p (leftside t).
Proof.
  induction 1 as [|p y e h z H IH [J [w [F D]]]].
  - constructor.
  - eapply extend; [exact IH|split; [exact J|exists w; split; [exact F|]]].
    exact (trace_left D).
Qed.

Definition prefix x a w e :=
  exists h y r s, recipe o x a h y (w++(e,r)::s).
Definition safe1 (s:X*X) a :=
  forall w e y, prefix (fst s) a w e -> trace move1 (snd s) w y ->
    ~danger o (fst s) y e.
Definition safe2 (s:tri X) a :=
  forall w e t, prefix (first s) a w e -> trace move2 (rightside s) w t ->
    safe1 t e.
Definition avoidance :=
  forall i s w e t, protect o i s -> permit o i w e -> trace move3 s w t ->
    safe2 t e.
Definition stability :=
  forall i s w j t, protect o i s -> finished o i w j -> trace move3 s w t ->
    protect o j t.

Inductive carries : point G X -> net -> Prop :=
| dormant a p :
    pending_row o a p -> represents o (code a) (head a) ->
    neighbors o (first (region a)) (second (region a)) ->
    carries a (sleep p)
| on a c x b n :
    active_row o a c x -> represents o a x ->
    partner o a (code b) -> neighbors o x (head b) ->
    protect o a (region b) -> carries b n ->
    carries (label a (corner x (head b) (second (region b)))) (live c n).
Lemma profile a n : carries a n -> represents o (code a) (head a).
Proof. destruct 1; assumption. Qed.

Definition allowed (a:point G X) k q :=
  accepts o (code a) (k,q) /\
  safe1 (leftside (region a)) (k,q) /\ safe2 (region a) (k,q).
Definition offered (a:point G X) k q h b :=
  represents o (code b) (head b) /\
  change o (code a) (k,q) h (code b) /\ move3 (region a) (k,q) h (region b).
Definition rules := oracle carries allowed offered.

(* The single-row calculation may freeze at a blocked send, before
   checking the input alphabet of its child. No hypothesis is made
   about the eventual answer at such a prefix. *)
Fixpoint cover (i:G) (x:X) (a:event) (v:tree answer) (j:G) (w:line) : Prop :=
  match v with
  | reject => False
  | pure (b,h) =>
    exists i' x', active_row o i' b x' /\ represents o i' x' /\
      partner o i' j /\ (forall y, represents o j y -> neighbors o x' y) /\
      change o i a h i' /\ recipe o x a h x' w /\ finished o i w i'
  | send k q g =>
    prefix x a w (k,q) /\ permit o i w (k,q) /\
    ((forall y, represents o j y -> danger o x y (k,q)) \/
     (accepts o j (k,q) /\
      forall h j', change o j (k,q) h j' ->
        cover i x a (g h) j' (w++[((k,q),h)])))
  end.

Definition checked :=
  forall i c x j k q, active_row o i c x -> partner o i j -> accepts o i (k,q) ->
    cover i x (k,q) (request 40 c k q) j [].
Definition sleepers :=
  forall a p k q, pending_row o a p -> allowed a k q ->
    local rules a k q (sleep p).
Definition parent (i:G) x (b:point G X) :=
  label i (corner x (head b) (second (region b))).

Lemma relay i x b k q v :
  avoidance -> stability -> protect o i (region b) -> allowed (parent i x b) k q ->
  forall w t, trace move3 (region b) w (region t) -> represents o (code t) (head t) ->
  cover i x (k,q) v (code t) w ->
  safe rules v t (fun u j => forall n, carries j n ->
      responds rules (parent i x b) k q (live (fst u) n) (snd u)).
Proof.
  intros A B P [E [U V]]. induction v as [|[c h]|m p g IH];
     intros w t H Y F; cbn [cover safe] in *.
  - contradiction.
  - destruct F as (u & z & D & Z & J & N & L & R & I).
    specialize (N _ Y). intros n W. exists (parent u z t). split.
    + split; [exact Z|]. split; [exact L|]. split; [exact N|].
      exists w. split; [exact R|apply trace_upper; assumption].
    + apply on; try assumption. eapply B; eassumption.
  - destruct F as [X0 [Q [F|[D R]]]].
    + exfalso. apply (U w (m,p) (head t) X0 (trace_left (trace_upper _ _ _ H))).
      exact (F _ Y).
    + split.
      * split; [exact D|]. split.
        -- apply (V w (m,p) _ X0 (trace_upper _ _ _ H)).
        -- eapply A; eassumption.
      * intros h u [J [L M]]. eapply IH; [eapply extend; [exact H|exact M]|exact J|].
        apply R,L.
Qed.
Theorem synthesis : checked -> sleepers -> avoidance -> stability -> consistent rules.
Proof.
  intros C D A B a k q n F E.
  change (carries a n) in F; change (allowed a k q) in E.
  destruct F as [a p J Y N|i c x b n R Y N J P W].
  - apply D; assumption.
  - exists b. split; [exact W|]. eapply relay; [exact A|exact B|exact P|exact E|constructor| |].
    + eapply profile; exact W.
    + apply C; [exact R|exact N|exact (proj1 E)].
Qed.
End Description.
End Tower.
Import Tower.

Module Compare.

Section Alignment.
Context {X Y:Type} (R:X->event->nat->X->Prop) (S:Y->event->nat->Y->Prop).
Lemma last_cell {A:Type} (w v:list A) a b :
  w++[a]=v++[b] -> w=v /\ a=b.
Proof.
  revert v. induction w as [|c w IH]; intros [|d v] E; cbn in E.
  - injection E as F. auto.
  - injection E as _ F. symmetry in F. apply app_eq_nil in F as [_ J]. discriminate.
  - injection E as _ F. apply app_eq_nil in F as [_ J]. discriminate.
  - injection E as F J. apply IH in J as [-> ->]. subst; auto.
Qed.
Lemma trace_last y w e h v :
  trace S y (w++[(e,h)]) v -> exists t, trace S y w t /\ S t e h v.
Proof.
  intro H. remember (w++[(e,h)]) as u eqn:E.
  destruct H as [|p t a r z G J].
  - symmetry in E. apply app_eq_nil in E as [_ K]. discriminate.
  - apply last_cell in E as [F K]. injection K as L M. subst. eauto.
Qed.
Lemma together (invariant:X->Y->Prop)
  (step:forall x y e h u v, invariant x y -> R x e h u -> S y e h v -> invariant u v)
  x y w u v :
  invariant x y -> trace R x w u -> trace S y w v -> invariant u v.
Proof.
  intros I H. revert v; induction H as [|p t a r z G IH J]; intros v K.
  - inversion K; [subst;exact I|]. match goal with L : _++[_]=[] |- _ =>
      apply app_eq_nil in L as [_ F]; discriminate end.
  - apply trace_last in K as [b [L M]]. exact (step _ _ _ _ _ _ (IH _ L) J M).
Qed.
End Alignment.

Section Markers.
Context {G X D:Type} (o:outline G X).
Variable cursor : G -> D.
Variable edge : D -> event -> nat -> D -> Prop.
Variable guard : D -> tri X -> Prop.
Hypothesis start : forall g s, protect o g s <-> guard (cursor g) s.
Hypothesis pre : forall g p e, permit o g p e ->
  exists d r f, trace edge (cursor g) p d /\ edge d e r f.
Hypothesis post : forall g p j, finished o g p j ->
  exists d, trace edge (cursor g) p d /\ (forall t, guard d t -> guard (cursor j) t).
Hypothesis pending : forall d s e h f, guard d s -> edge d e h f -> safe2 o s e.
Hypothesis update : forall d s e h f t, guard d s -> edge d e h f -> move3 o s e h t -> guard f t.

End Markers.
End Compare.

Module Reverse.
Import Compare.

Section Laws.
Context {X:Type}.
Definition signal := (event*nat)%type.
Variable back : signal -> X -> list X.
Variable risk : event -> list X.
Fixpoint before (w:line) (v:list X) :=
  match w with
  | [] => v
  | a::p => flat_map (back a) (before p v)
  end.
Fixpoint alarm (w:line) :=
  match w with
  | [] => []
  | a::p => risk (fst a) ++ flat_map (back a) (alarm p)
  end.
Lemma before_app u w v : before (u++w) v=before u (before w v).
Proof. induction u; cbn; congruence. Qed.
Lemma alarm_ext u a r v x :
  In x (before u (risk a)) -> In x (alarm (u++(a,r)::v)).
Proof.
  revert x; induction u as [|b u IH]; intros x H; cbn in *.
  - apply in_or_app; auto.
  - apply in_or_app; right. apply in_flat_map in H as [y [J K]].
    apply in_flat_map; exists y; split; auto.
Qed.

Variable R:X->event->nat->X->Prop.
Variable valid:X->Prop.
Hypothesis preserved : forall x a h y, R x a h y -> valid y.
Hypothesis previous : forall x a h y, valid x -> R x a h y -> In x (back (a,h) y).
Lemma back_ok x w y :
  valid x -> trace R x w y -> valid y /\
    forall v, In y v -> In x (before w v).
Proof.
  intros H T. induction T as [|p y e h z J [V K] M].
  - split; auto.
  - split; [eapply preserved; eassumption|]. intros v F. rewrite before_app.
    apply K. cbn. apply in_flat_map. exists z. split; auto.
Qed.
End Laws.

Section Search.
Context {G X:Type} (o:outline G X).
(* The two finite lists may conservatively overapproximate recipes.
   Completeness is required in both directions. *)
Variable xs : list X.
Variable out : X -> event -> list (nat*X*line).
Variable inv : signal -> X -> list (X*line).
Variable hot : X -> event -> list X.
Variable near : X -> X -> bool.
Hypothesis known : forall x y, neighbors o x y -> In x xs /\ near x y=true.
Hypothesis direct : forall x e h y p, recipe o x e h y p -> In (h,y,p) (out x e).
Hypothesis inverse : forall x e h y p, recipe o x e h y p -> In (x,p) (inv (e,h) y).
Hypothesis dangers : forall x a y, danger o x y a -> In y (hot x a).

Definition prev1 a y := map fst (inv a y).
Definition draw x l := map (fun y=>(x,y)) (filter (near x) l).
Definition prev2 a (u:X*X) :=
  flat_map (fun t => draw (fst t) (before prev1 (snd t) [snd u]))
    (inv a (fst u)).
Definition alert a :=
  flat_map (fun x =>
    flat_map (fun t => draw x (alarm prev1 (hot x) (snd t))) (out x a)) xs.

Lemma prev1_ok x w y :
  trace (move1 o) x w y ->
  forall v, In y v -> In x (before prev1 w v).
Proof.
  intro T. refine (proj2 (back_ok prev1 (move1 o) (fun _=>True) _ _ _ _ _ I T)).
  - intros; trivial.
  - intros s a h t _ [p J]. unfold prev1. apply in_map_iff. exists (s,p).
    split; [reflexivity|apply inverse; assumption].
Qed.
Definition compatible (v:X*X) := neighbors o (fst v) (snd v).
Lemma prev2_ok {u w v} :
  compatible u -> trace (move2 o) u w v ->
  compatible v /\ forall l, In v l -> In u (before prev2 w l).
Proof.
  intros C T. refine (back_ok prev2 (move2 o) compatible _ _ _ _ _ C T).
  - intros t e h z [H _]. exact H.
  - intros [x y] a h z D [_ [p [J K]]]. apply in_flat_map.
    exists (x,p). split; [apply inverse; exact J|].
    apply in_map_iff. exists y. split; [reflexivity|].
    apply filter_In. split.
    + eapply prev1_ok; [exact K|left; reflexivity].
    + exact (proj2 (known _ _ D)).
Qed.
Lemma alert_ok u a : compatible u -> ~ In u (alert a) -> safe1 o u a.
Proof.
  destruct u as [x y]. intros C N w e t (h & z & r & v & H) P D.
  destruct (known _ _ C) as [X0 E].
  apply N. apply in_flat_map. exists x. split; [exact X0|].
  apply in_flat_map. exists (h,z,w++(e,r)::v). split; [apply direct; exact H|].
  apply in_map_iff. exists y. split; [reflexivity|].
  apply filter_In. split; [|exact E]. cbn [snd]. apply alarm_ext.
  eapply prev1_ok; [exact P|apply dangers; exact D].
Qed.

Variable cache : event -> list (X*X).
Hypothesis cache_ok : forall e, cache e=alert e.
Lemma alarm_ok s e :
  compatible (rightside s) ->
  (forall h y p, recipe o (first s) e h y p ->
       ~In (rightside s) (alarm prev2 cache p)) ->
  safe2 o s e.
Proof.
  intros C N w a t (h & y & r & v & R) T.
  destruct (prev2_ok C T) as [D J].
  apply alert_ok; [exact D|].
  intro H. apply (N _ _ _ R). apply alarm_ext. apply J. rewrite cache_ok. exact H.
Qed.
Context {D:Type}.
Variable masks : D -> X -> option (list (X*X)).
Variable listed : (X*X) -> list (X*X) -> bool.
Hypothesis located : forall p c, listed p c=true -> In p c.
Definition guard d s :=
  neighbors o (first s) (second s) /\ compatible (rightside s) /\
  exists c, masks d (first s)=Some c /\ ~In (rightside s) c.
Definition trapped x c :=
  forallb (fun p => if near x (fst p) then listed p c else true).
Definition edge_ok d e h f x :=
  match masks d x with
  | None => true
  | Some c =>
    forallb (fun t =>
      let '(r,y,p):=t in
      andb (trapped x c (alarm prev2 cache p))
        (if Nat.eqb r h then
           match masks f y with
           | None => false
           | Some b => trapped x c (before prev2 p b)
           end
         else true)) (out x e)
  end.
Definition verify d e h f := forallb (edge_ok d e h f) xs.
Lemma trapped_ok x t c l :
  neighbors o x (fst t) -> ~ In t c -> trapped x c l=true -> ~In t l.
Proof.
  intros N B F H. apply B. apply forallb_forall with (x:=t) in F; [|exact H].
  rewrite (proj2 (known _ _ N)) in F. apply located; exact F.
Qed.
Lemma verify_alarm d e h f s :
  verify d e h f=true -> guard d s -> safe2 o s e.
Proof.
  intros V [N [C [c [M J]]]]. apply alarm_ok; [exact C|].
  intros r y p F.
  apply forallb_forall with (x:=first s) in V; [|apply (proj1 (known _ _ N))].
  unfold edge_ok in V. rewrite M in V.
  apply forallb_forall with (x:=(r,y,p)) in V; [|apply direct; exact F].
  apply andb_true_iff in V as [H _].
  eapply trapped_ok; [exact N|exact J|exact H].
Qed.
Lemma verify_next d e h f s t :
  verify d e h f=true -> guard d s -> move3 o s e h t -> guard f t.
Proof.
  intros V [N [C [c [M J]]]] [F [p [R H]]]. split; [exact F|].
  destruct (prev2_ok C H) as [B K]. split; [exact B|].
  apply forallb_forall with (x:=first s) in V; [|exact (proj1 (known _ _ N))].
  unfold edge_ok in V. rewrite M in V.
  apply forallb_forall with (x:=(h,first t,p)) in V; [|apply direct; exact R].
  apply andb_true_iff in V as [_ U].
  rewrite PeanoNat.Nat.eqb_refl in U.
  destruct (masks f (first t)) as [l|]; [|discriminate].
  exists l. split; [reflexivity|]. intro I.
  exact (trapped_ok _ (rightside s) _ _ N J U (K l I)).
Qed.
End Search.
End Reverse.

Module Pack.

Module U := PrimInt63.
Module A := PArray.
Definition id := positive.
(* These functions only read candidate certificates. They are not used
   for proving identities about the primitive operations. *)
Fixpoint number (n:nat) : U.int :=
  match n with 0 => 0%uint63 | S m => U.add (number m) 1 end.
Fixpoint index (p:id) : U.int :=
  match p with
  | xH => 0%uint63
  | xO q => U.lsl (index q) 1
  | xI q => U.add (U.lsl (index q) 1) 1
  end.
Fixpoint key (n:nat) (v:U.int) : id :=
  match n with
  | 0 => xH
  | S k => let i:=key k (U.lsr v 1) in
           if U.eqb (U.land v 1) 0 then xO i else xI i
  end.
Fixpoint low (n:nat) (v:U.int) : nat :=
  match n with
  | 0 => 0
  | S k => let i:=low k (U.lsr v 1) in
           if U.eqb (U.land v 1) 0 then i+i else S (i+i)
  end.
Definition ids n m := map (fun i => key n (number i)) (seq 0 m).

Definition get {X} (a:A.array X) k := A.get a (index k).
Definition add {X} (a:A.array (list X)) i x := A.set a i (x::A.get a i).
Definition byte (v:U.int) := U.land v 255.
Definition event_of (i:nat) : event :=
  match i with
  | 0 => (0,3)
  | 1|2|3|4 => (i,0)
  | 5|6|7|8 => (i-4,1)
  | 9|10 => (i-8,2)
  | _ => (0,i-11)
  end.
Definition event_int (a:event) :=
  match a with (0,3) => 0%uint63 | (0,q) => number (11+q)
    | (k,q) => number (k+4*q)
  end.
Definition signal_of v := (event_of (low 4 v),low 4 (U.lsr v 4)).
Definition signal_int a := U.add (event_int (fst a)) (U.lsl (number (snd a)) 4).
Definition line_of v :=
  let fix go n t :=
    match n with
    | 0 => []
    | S m => if U.eqb t 0 then [] else signal_of t :: go m (U.lsr t 8)
    end
  in go 8 v.
Definition shop := A.array (list (nat*id*line)).
Definition sales := A.array (list (id*line)).
Definition out (a:shop) x e := A.get a (U.add (index x) (U.lsl (event_int e) 7)).
Definition inv (a:sales) s y := A.get a (U.add (signal_int s) (U.lsl (index y) 8)).
Definition near (a:A.array bool) x y := A.get a (U.add (index x) (U.lsl (index y) 7)).
(* One control table for both the search and the checker. The first
   six slots stand for the fixed handshake, 6..90 for live counters
   (clamped at five) and the final 17 for the bit source. *)
Definition faces : list (spot*nat) :=
  [(Busy (Ask 2),0);(Busy (Ask 3),0);(Busy (Ask 4),0)] ++
  map (fun n => (Busy (Back n),0)) (seq 0 9) ++
  [(Idle,2);(Idle,1);(Busy (Ask 1),1);(Busy (Ask 2),1);(Busy (Back 0),1)].
Definition group f :=
  let '(p,d):=f in
  let a:=match p,d with Idle,1=>0 | Idle,_ | Busy (Ask 4),_=>2 | _,_=>1 end in
  map (fun i=>ctl p i d) (seq a (6-a)).
Definition controls :=
  repeat start 6 ++ ctl Idle 0 0 :: flat_map group faces ++
    map (fun f=>ctl (fst f) 0 (snd f)) faces.
Definition actors :=
  snd (fold_left (fun b c=>let '(i,v):=b in (U.add i 1,A.set v i c))
    controls (0%uint63,A.make 128 start)).
Definition active_id (src:bool) c :=
  let p:=match pos c with Idle=>0 | Busy (Ask n)=>S n | Busy (Back n)=>6+n end in
  number ((if src then 512 else 0)+24*p+6*Actor.carry c+Nat.min 5 (num c)).
Definition slots :=
  fold_left (fun b i=>let x:=number i in
    A.set b (active_id (Nat.leb 91 i) (A.get actors x)) x)
    (seq 6 102) (A.make 1024 127%uint63).
Definition locate src c := A.get slots (active_id src c).
Definition danger_zone := map (fun n=>key 7 (number n)) [7;12;21;76;81;86].

Definition danger (l:list id) (x:id) (e:event) :=
  match e with (2,1) => if Pos.eqb x (key 7 7) then l else [] | _ => [] end.
Definition pair_eq (a b:id*id) := andb (Pos.eqb (fst a) (fst b)) (Pos.eqb (snd a) (snd b)).
Definition present a := existsb (pair_eq a).
Lemma present_ok a c : present a c=true -> In a c.
Proof.
  intros H. apply existsb_exists in H as [[x y] [J K]].
  destruct a as [p q]. apply andb_true_iff in K as [F G].
  apply Pos.eqb_eq in F. apply Pos.eqb_eq in G. cbn in F,G; subst; exact J.
Qed.
End Pack.
Import Pack.

Module Explore.
(* Reconstruct the certificate instead of listing the forbidden triples.
   The final inclusion check does not rely on the search or its fuel. *)
Section Iterate.
Context {X:Type} (done:X->bool) (next:X->X).
Fixpoint drain n (z:X) : X :=
  if done z then z else
  match n with O => next z | S k => drain k (drain k z) end.
End Iterate.

End Explore.

(* Finite row protocols. Keep the starting word up to length six, then
   the last four requests; mark an unexpected reply by the letter 13.
   The driver sees the six most recent bits instead (with an initial 1).
   As with the backward search, we verify the resulting relation from
   scratch: no meta-theorem about the solver or encoding is needed. *)
Module Learn.
Local Open Scope uint63_scope.

Definition tag x u w := U.add x (U.lsl (U.add u (U.lsl w 4)) 7).
Definition label k := U.land k 127.
Definition role k := U.land (U.lsr k 7) 15.
Definition hist k := U.lsr k 11.
Definition append w e :=
  let z:=U.add (U.lsl w 4) e in
  if U.ltb z 16777216 then z else U.add 16777216 (U.land z 65535).
Definition usual a := if U.leb a 4 then 0 else if U.leb a 8 then U.sub a 2 else 1.
Definition advance k e y h :=
  let u:=role k in let w:=hist k in
  if U.ltb u 6 then tag y (U.add u 1) 0 else
  if U.eqb u 8 then
    let v:=U.add (U.lsl w 1) (U.sub e 11) in
    tag y u (if U.ltb v 128 then v else U.add 64 (U.land v 63))
  else let v:=append w e in tag y u (if U.eqb h (usual e) then v else append v 13).
Definition hash k := U.lsr (U.mul k 7046029254386353131) 47.
Record book := Book {
  size : U.int; labels : A.array U.int;
  keys : A.array (list (U.int*U.int)) }.
Definition fresh := Book 0 (A.make 8192 0) (A.make 65536 []).
Definition lookup n l := find (fun p:U.int*U.int=>U.eqb n (fst p)) l.
Definition insert k b :=
  let r:=hash k in
  match lookup k (A.get (keys b) r) with
  | Some p=>(snd p,b)
  | None=>let n:=size b in
          (n,Book (U.add n 1) (A.set (labels b) n k) (add (keys b) r (k,n)))
  end.

(* Replay requests in parallel with discovery. The path stored in a
   waiting call is the prefix already seen, not a predicted response. *)
Definition call i a := U.add i (U.lsl a 13).
Definition who n := U.land n 8191.
Definition message n := U.lsr n 13.
Definition execute x e : tree answer :=
  let c:=A.get actors x in
  if U.ltb x 6 then pure (start,low 4 (usual e)) else
  if U.leb 91 x then
    chain (supply 40 c (if U.eqb e 11 then [false] else [true;false]))
      (fun b=>pure (Joint.setnum 0 b,0%nat))
  else let '(k,q):=event_of (low 4 e) in request 40 c k q.
Definition clamp3 y :=
  U.sub y (number (Nat.sub (num (A.get actors y)) 3)).
Definition extra x y :=
  andb (Nat.eqb (num (A.get actors x)) 3) (Nat.eqb (num (A.get actors y)) 2).
Definition code x e := U.add x (U.lsl e 7).
Definition traces := A.array (list (U.int*U.int*U.int)).
Record ticket := waiting {
  sender:U.int; prefix:U.int; offset:U.int;
  action:tree answer }.
Inductive task := begin (m j:U.int) | resume (p:ticket) (j:U.int).
Record state := State {
  catalog:book;
  todo:list task;
  links:A.array (list U.int);
  goals:A.array (list U.int);
  answers:A.array (list (U.int*U.int));
  paused:A.array (list ticket); recipes:traces }.
Definition ask s i a :=
  if existsb (U.eqb a) (A.get (goals s) i) then s else
  let l:=fold_left (fun jobs j=>begin (call i a) j::jobs) (A.get (links s) i) (todo s) in
  State (catalog s) l (links s) (add (goals s) i a) (answers s) (paused s) (recipes s).
Definition pair s i j :=
  if existsb (U.eqb j) (A.get (links s) i) then s else
  let l:=fold_left (fun jobs a=>begin (call i a) j::jobs) (A.get (goals s) i) (todo s) in
  State (catalog s) l (add (links s) i j) (goals s) (answers s) (paused s) (recipes s).
Definition offer i z s :=
  if U.eqb (role z) 8 then
    let step r b:=match Grammar.next (low 7 (hist z)) b with
      | Some _=>ask r i (if b then 12 else 11) | None=>r end in
    step (step s false) true
  else s.
Definition wake p (v:U.int*U.int) l :=
  match action p with
  | send k q f =>
    let d:=U.add (event_int (k,q)) (U.lsl (snd v) 4) in
    let w:=U.add (prefix p) (U.lsl d (offset p)) in
    resume (waiting (sender p) w (U.add 8 (offset p)) (f (low 4 (snd v)))) (fst v)::l
  | _=>l
  end.
Definition at_row s i := A.get (labels (catalog s)) i.
Definition remember a n v :=
  let same t := let '(y,h,p):=t in let '(z,j,q):=v in
    if U.eqb y z then if U.eqb h j then U.eqb p q else false else false in
  if existsb same (A.get a n) then a else add a n v.
Definition finish p j c h s :=
  let n:=sender p in
  let t:=at_row s (who n) in let x:=label t in let e:=message n in
  let y:=if U.ltb x 6 then if U.eqb x 5 then 13 else U.add x 1
         else locate (U.leb 91 x) c in
  let r:=number h in
  let emit w s:=
  let z:=advance t e (clamp3 w) r in
  let '(i,b):=insert z (catalog s) in
  let paths:=remember (recipes s) (code x e) (y,r,prefix p) in
  let s:=pair (State b (todo s) (links s) (goals s) (answers s) (paused s) paths) i j in
  let v:=(i,r) in
  if existsb (fun q=>if U.eqb i (fst q) then U.eqb r (snd q) else false)
             (A.get (answers s) n) then s else
  let l:=fold_left (fun jobs q=>wake q v jobs) (A.get (paused s) n) (todo s) in
  offer i z (State b l (links s) (goals s) (add (answers s) n v) (paused s) paths) in
  let s:=emit y s in if extra x y then emit (U.add y 1) s else s.
Definition issue p j e s :=
  let i:=who (sender p) in
  if (if U.eqb e 6 then
        if U.eqb (label (at_row s i)) 7 then
          existsb (fun y=>U.eqb (label (at_row s j)) (index y)) danger_zone
        else false
      else false) then s else
  let s:=ask s j e in let n:=call j e in
  let l:=fold_left (fun jobs v=>wake p v jobs) (A.get (answers s) n) (todo s) in
  State (catalog s) l (links s) (goals s) (answers s) (add (paused s) n p) (recipes s).
Definition eval s :=
  match todo s with
  | []=>s
  | z::l=>
    let s:=State (catalog s) l (links s) (goals s) (answers s) (paused s) (recipes s) in
    let '(p,j):=match z with
      | begin m j=>(waiting m 0 0 (execute (label (at_row s (who m))) (message m)),j)
      | resume p j=>(p,j)
      end in
    match action p with
    | reject=>s
    | pure (c,h)=>finish p j c h s
    | send k q _=>issue p j (event_int (k,q)) s
    end
  end.
Definition initial :=
  let root:=tag 92 8 1 in
  let b:=fold_left (fun b k=>snd (insert k b))
   [root;tag 13 7 0;tag 0 0 0;tag 1 1 0;tag 2 2 0;tag 3 3 0;tag 4 4 0;tag 5 5 0;tag 13 6 0] fresh in
  let s:=State b [] (A.make 8192 []) (A.make 8192 []) (A.make 131072 []) (A.make 131072 []) (A.make 2048 []) in
  offer 0 root (pair (pair (pair s 0 1) 1 2) 2 1).
Definition closed := Explore.drain (fun s=>match todo s with []=>true | _=>false end)
  eval 22 initial.
End Learn.

(* The projection of high counters has three representatives, with
   5 denoting any larger value.  Forget all but the last three labels
   of the request history.  Vertices 1..127 are reserved for the
   grammar, then row endpoints and intermediate vertices of the NFA
   are interned while constructing the graph. *)
Module Project.
Import Learn.
Local Open Scope uint63_scope.
Definition cfg := closed.
Definition raw i := label (at_row cfg i).
Definition count x := Actor.num (A.get actors x).
Definition variants x := if Nat.eqb (count x) 3 then [x;U.add x 1;U.add x 2] else [x].
Definition paths x e := A.get (recipes cfg) (Learn.code x e).
Definition direct {X:Type} (f:U.int->X->X) (acc:X) :=
  fold_left (fun a i=>f (index i) a) (ids 13 5182) acc.
Definition layout :=
  let put i a :=
    fold_left (fun a j=>
      fold_left (fun a x=>
        fold_left (fun a y=>A.set a (U.add x (U.lsl y 7)) true) (variants (raw j)) a)
        (variants (raw i)) a) (A.get (links cfg) i) a in
  direct put (A.make 16384 false).
Definition code i :=
  let z:=at_row cfg i in let w:=hist z in
  let suffix:=if U.eqb (role z) 8 then
      (if U.ltb w 8 then w else U.add 8 (U.land w 7))
    else U.land w 4095 in
  U.add (label z) (U.lsl suffix 7).
Definition graph := A.array (list U.int).
Definition edge (d a f:U.int) (g:graph) :=
  let v:=U.add a (U.lsl f 8) in
  if existsb (U.eqb v) (A.get g d) then g else add g d v.
Definition grammar h b g :=
  match Grammar.next h b with
  | Some j=>edge (number h) (if b then 12 else 11) (number j) g
  | None=>g end.
Definition empty := fold_left (fun a h=>grammar h true (grammar h false a))
  (seq 1 127) (A.make 4096 []).
Definition lookup_id b k :=
  match lookup k (A.get (keys b) (hash k)) with
  | Some p=>snd p | None=>0 end.
Definition limit := Book 128 (labels fresh) (keys fresh).
Definition roots := direct (fun i b=>snd (insert (code i) b)) limit.
Definition at_root i := lookup_id roots (code i).
Fixpoint chain n d p f b g :=
  let a:=byte p in let q:=U.lsr p 8 in
  match n with
  | O=>(b,g)
  | S k =>
    if U.eqb q 0 then (b,edge d a f g)
    else let '(r,b):=insert (U.add 524288 (U.add (U.lsl d 8) a)) b in
         chain k r q f b (edge d a r g)
  end.
Definition emit i b :=
  if U.ltb (role (at_row cfg i)) 6 then b else
  let d:=at_root i in
  let same e a '(j,h) :=
    let y:=raw j in let f:=at_root j in
    fold_left (fun a q=>let '(z,r,p):=q in
      if (if orb (U.eqb y (clamp3 z)) (andb (extra (raw i) z) (U.eqb y (U.add z 1))) then U.eqb h r else false)
      then chain 8 d p f (fst a) (snd a) else a) (paths (raw i) e) a in
  fold_left (fun a e=>fold_left (same e) (A.get (answers cfg) (call i e)) a)
    (A.get (goals cfg) i) b.
Definition network := direct emit (roots,empty).
Definition edges :=
  let decode a n :=
    let d:=number n in
    A.set a d (map (fun r=>(signal_of (byte r),key 12 (U.lsr r 8)))
                  (A.get (snd network) d)) in
  fold_left decode (seq 0 2480) (A.make 4096 []).
(* Replay a saturated count at 3, 4 and 5. The high case admits
   both 4 and 5 after subtraction; all other increments clamp. *)
Definition expand x e y h p (t:shop*sales) :=
  let w:=line_of p in
  let store a b t :=
    let k:=U.add (U.add e (U.lsl h 4)) (U.lsl b 8) in
    (add (fst t) (Learn.code a e) (low 4 h,key 7 b,w),
     add (snd t) k (key 7 a,w)) in
  fold_left (fun t a=>
    let b:=U.add y (number (Nat.min (Nat.sub 5 (count y)) (Nat.sub (count a) (count x)))) in
    let t:=store a b t in
    if andb (Nat.eqb (count a) 5) (Nat.eqb (count b) 4)
    then store a (U.add b 1) t else t) (variants x) t.
Definition tables :=
  let row t i :=
    let x:=number i in
    if Nat.ltb 3 (count x) then t else
    fold_left (fun t j=>let e:=number j in
      fold_left (fun t q=>let '(y,h,p):=q in expand x e y h p t) (paths x e) t)
      (seq 1 12) (expand x 0 x 0 0 t) in
  fold_left row (seq 0 108) (A.make 2048 [],A.make 32768 []).
End Project.

Module Tables.
Import Reverse.

Definition sales164 := snd Project.tables.
Definition calls164 := fst Project.tables.
(* Keep tabulation opaque to unification until a row is known. *)
Definition at_id {X:Type} (i:id) (x:X) := match i with xH|xO _|xI _=>x end.
Definition out164 x e := at_id x (out calls164 x e).
Definition inv164 e y := at_id y (inv sales164 e y).
Definition near164 := near Project.layout.
Definition dangerous := danger danger_zone.
Definition edges164 := Project.edges.
End Tables.
Import Tables.

Module Check.
Import Reverse.

Definition values := ids 7 108.
Definition alerts := alert values out164 inv164 dangerous near164.
Definition risk1 := alerts (event_of 1).
Definition risk2 := alerts (event_of 2).
Definition risk3 := alerts (event_of 3).
Definition risk4 := alerts (event_of 4).
Definition risk5 := alerts (event_of 5).
Definition risk6 := alerts (event_of 6).
Definition risk7 := alerts (event_of 7).
Definition risk8 := alerts (event_of 8).
Definition risk9 := alerts (event_of 9).
Definition risk10 := alerts (event_of 10).
Definition fast (e:event) :=
  match e with
  | (1,0) => risk1
  | (2,0) => risk2
  | (3,0) => risk3
  | (4,0) => risk4
  | (1,1) => risk5
  | (2,1) => risk6
  | (3,1) => risk7
  | (4,1) => risk8
  | (1,2) => risk9
  | (2,2) => risk10
  | _ => alerts e
  end.
Definition backstep := prev2 inv164 near164.
End Check.
Import Check.
Module Masks.
Import Reverse.
Import Explore.
Definition address d x := U.add (index d) (U.lsl (index x) 12).
Definition point k := (key 12 k, key 7 (U.lsr k 12)).
Definition pending := (U.int * line)%type.
Record search := {
  todo : list U.int;
  parents : A.array (option (list pending));
  start : list (U.int * list (id*id))
}.
Definition arrive d x (l:list pending) s :=
  let k:=address d x in
  match A.get (parents s) k with
  | None => Build_search (k::todo s) (A.set (parents s) k (Some l)) (start s)
  | Some ps => Build_search (todo s) (A.set (parents s) k (Some (l++ps))) (start s)
  end.
Definition visit k f h s (t:nat*id*line) :=
  let '(r,y,p):=t in
  let s:=if Nat.eqb r h then arrive f y [(k,p)] s else s in
  match alarm backstep fast p with
  | [] => s
  | a => Build_search (todo s) (parents s) ((k,a)::start s)
  end.
Definition grow x k s (t:signal*id) :=
  let '((e,h),f):=t in
  fold_left (visit k f h) (out164 x e) s.
Definition forward s :=
  match todo s with
  | [] => s
  | k::l => let '(d,x):=point k in
    fold_left (grow x k) (get edges164 d) (Build_search l (parents s) (start s))
  end.
Definition seed d x := arrive (key 12 d) (key 7 x) [].
Definition reach := drain (fun s=>match todo s with []=>true|_=>false end)
  forward 18 (seed (Project.at_root 1) 0 (seed (Project.at_root 1) 13
    (seed (Project.at_root 0) 13 (seed 1 92
    (Build_search [] (A.make 524288 None) []))))).

Definition queue := (list (U.int * list (id*id)) * A.array (list (id*id)))%type.
Definition previous (z:id*id) l (p:pending) :=
  match before backstep (snd p) [z] with
  | []=>l | v=>(fst p,v)::l
  end.
Definition backward (s:queue) :=
  match fst s with
  | [] => s
  | (k,v)::l =>
    let old:=A.get (snd s) k in
    let x:=snd (point k) in
    let ps:=match A.get (parents reach) k with Some p=>p|None=>[] end in
    let step '(r,b) z :=
      if near164 x (fst z) then
        if present z b then (r,b) else (fold_left (previous z) ps r,z::b)
      else (r,b) in
    let '(r,b):=fold_left step v (l,old) in
    (r,A.set (snd s) k b)
  end.
Definition result := drain (fun s:queue=>match fst s with []=>true|_=>false end)
  backward 24 (start reach,A.make 524288 []).
Definition delay {X:Type} (i:id) (x:X) := match i with xH|xO _|xI _ => x end.
Definition masks164 d x := delay d (delay x (
  let k:=address d x in
  match A.get (parents reach) k with None => None | Some _ => Some (A.get (snd result) k) end)).
End Masks.
Global Opaque Project.tables Learn.closed Project.cfg Project.network Project.layout Masks.reach Masks.result.
Module CheckAll.
Import Reverse Masks.
Definition ok d (j:signal*id) :=
  let '(s,f):=j in verify values out164 inv164 near164 fast masks164 present d (fst s) (snd s) f.
Definition test d := forallb (ok d) (get edges164 d).

Definition states := ids 12 2480.
Lemma pass : forallb test states=true.
Proof. Helper.vm_check_eq. Qed.
End CheckAll.
Import CheckAll.

Module Lift.
Import Compare Reverse Masks.

Definition jump d e h f := In d states /\ In ((e,h),f) (get edges164 d).
Definition linked x y := In x values /\ near164 x y=true.
Definition alarmed x y e := In y (dangerous x e).
Definition acts x e h y p :=
  In (h,y,p) (out164 x e) /\ In (x,p) (inv164 (e,h) y).
Definition refuge d (s:tri id) :=
  linked (first s) (second s) /\ linked (second s) (third s) /\
  exists c, masks164 d (first s)=Some c /\ ~In (rightside s) c.
Definition may_start i w e :=
  exists d h f, trace jump i w d /\ jump d e h f.
Definition complete i w j :=
  trace jump i w j \/ (w=[] /\ jump i (0,3) 0 j).

Lemma fast_exact e : fast e=alerts e.
Proof.
  destruct e as [[|[|[|[|[|k]]]]][|[|[|q]]]]; reflexivity.
Qed.
Local Opaque masks164 near164 out164 inv164 dangerous values states edges164.
Lemma check_ok {d e h f} :
  jump d e h f -> verify values out164 inv164 near164 fast masks164 present d e h f=true.
Proof.
  intros [D J].
  pose proof (proj1 (forallb_forall test states) pass d D) as T.
  exact (proj1 (forallb_forall (ok d) _) T ((e,h),f) J).
Qed.

Section Alignment.
Context {G:Type} (o:outline G id).
Hypothesis nbr : forall x y, neighbors o x y <-> linked x y.
Hypothesis rec : forall x a h y p, recipe o x a h y p <-> acts x a h y p.
Hypothesis blk : forall x y a, Tower.danger o x y a -> alarmed x y a.
Hypothesis eps : forall x y, neighbors o x y -> acts x (0,3) 0 x [].
Lemma guarded {d s} : guard o masks164 d s <-> refuge d s.
Proof.
  split; intros [H [I J]].
  - exact (conj (proj1 (nbr _ _) H) (conj (proj1 (nbr _ _) I) J)).
  - exact (conj (proj2 (nbr _ _) H) (conj (proj2 (nbr _ _) I) J)).
Qed.
Lemma safe_jump d s e h f :
  refuge d s -> jump d e h f -> safe2 o s e.
Proof.
  intros H E.
  refine (@verify_alarm G id o values out164 inv164 dangerous near164 _ _ _ _ fast fast_exact id masks164
      present present_ok d e h f s (check_ok E) ((proj2 (guarded)) H)).
  - intros; apply nbr; assumption.
  - intros x a r y p V. exact (proj1 (proj1 (rec _ _ _ _ _) V)).
  - intros x a r y p V. exact (proj2 (proj1 (rec _ _ _ _ _) V)).
  - exact (fun x a y => blk x y a).
Qed.
Lemma after_jump d s e h f t :
  refuge d s -> jump d e h f -> move3 o s e h t -> refuge f t.
Proof.
  intros H E T. apply guarded.
  refine (@verify_next G id o values out164 inv164 near164 _ _ _ fast id masks164
      present present_ok d e h f s t (check_ok E) ((proj2 (guarded)) H) T).
  - intros; apply nbr; assumption.
  - intros x a r y p V. exact (proj1 (proj1 (rec _ _ _ _ _) V)).
  - intros x a r y p V. exact (proj2 (proj1 (rec _ _ _ _ _) V)).
Qed.
Lemma skip d s f : refuge d s -> jump d (0,3) 0 f -> refuge f s.
Proof.
  intros H E. apply (after_jump _ _ _ _ _ _ H E).
  destruct H as [J _]. apply nbr in J. split; [exact J|].
  exists ([]:line). split; [apply rec; eapply eps; exact J|constructor].
Qed.

Variable origin : G -> id.
Hypothesis init : forall i s, protect o i s <-> refuge (origin i) s.
Hypothesis comm : forall i w e, permit o i w e -> may_start (origin i) w e.
Hypothesis done : forall i w j, finished o i w j -> complete (origin i) w (origin j).
Lemma no_block : avoidance o.
Proof.
  intros i s w e t P E T. apply init in P.
  destruct (comm _ _ _ E) as [d [h [f [R J]]]].
  eapply safe_jump; [|exact J]. exact (together _ _ refuge after_jump _ _ _ _ _ P R T).
Qed.
Lemma no_loss : stability o.
Proof.
  intros i s w j t P E T. apply init in P. apply init.
  destruct (done _ _ _ E) as [R|[-> J]].
  - exact (together _ _ refuge after_jump _ _ _ _ _ P R T).
  - eapply skip; [|exact J]. eapply (together _ _ refuge after_jump); [exact P|constructor|exact T].
Qed.
End Alignment.
End Lift.
Import Lift.

Module Direct.
Import Reverse.

Module PS := MSetPositive.PositiveSet.
Definition compile_set (l:list id) : PS.t := fold_right PS.add PS.empty l.
Record group := bundle {
  items:list id; indexer:PS.t; sound:indexer=compile_set items
}.
Definition index_list l := bundle l (compile_set l) eq_refl.
Definition has b (x:id) := at_id x (PS.mem x (indexer b)).
Lemma has_list l x : has (index_list l) x=true -> In x l.
Proof.
  unfold has. cbn [indexer index_list].
  replace (at_id x (PS.mem x (compile_set l))) with (PS.mem x (compile_set l)) by (destruct x; reflexivity).
  rewrite PS.mem_spec.
  induction l as [|a l IH]; intro H.
  - exact (PS.empty_spec H).
  - apply PS.add_spec in H. cbn. intuition congruence.
Qed.
Lemma included b x : has b x=true -> In x (items b).
Proof. destruct b as [l t ->]. apply has_list. Qed.
Definition vertex := index_list states.
Definition raw := index_list values.

Record meta := row { base:id; node:id; role:nat; phase:nat }.
Definition row_ids := ids 13 5182.
Definition compile {X:Type} (d:X) (f:U.int->X) :=
  fold_left (fun v j=>let i:=index j in A.set v i (f i)) row_ids (A.make 8192 d).
Definition rows :=
  let decode i :=
    let k:=Learn.at_row Learn.closed i in
    let x:=Learn.label k in let u:=Learn.role k in let w:=Learn.hist k in
    row (key 7 x) (key 12 (Project.at_root i)) (low 4 u) (low 7 w) in
  compile (row xH xH 9 0) decode.
Definition rels :=
  compile (index_list []) (fun i=>index_list (map (key 13) (A.get (Learn.links Learn.closed) i))).
Definition all_choices :=
  let collect t j :=
    let i:=index j in
    fold_left (fun b e=>
      let n:=Learn.call i e in
      let xs:=A.get (Learn.answers Learn.closed) n in
      A.set b n (map (fun r=>(low 4 (snd r),key 13 (fst r),([]:line))) xs))
      (A.get (Learn.goals Learn.closed) i) t in
  fold_left collect row_ids (A.make 131072 []).
Global Opaque Learn.closed rows rels all_choices.
(* Lookup tables only after the row number is known. *)
Definition responses i a := at_id i (A.get all_choices (U.add (index i) (U.lsl (event_int a) 13))).
Definition meta_at i := at_id i (get rows i).
Definition origin i := node (meta_at i).
Definition relation i := at_id i (get rels i).
Definition nonce i := base (meta_at i).
Definition machine_at := get actors.
Definition repr i := machine_at (nonce i).
Definition ordinary i :=
  match role (meta_at i) with 6|7 => true | _ => false end.
Definition source i := Nat.eqb (role (meta_at i)) 8.
Definition directory := index_list row_ids.
Definition alphabet := map event_of (seq 1 10).
Definition event_eq (a b:event) :=
  andb (Nat.eqb (fst a) (fst b)) (Nat.eqb (snd a) (snd b)).
Definition nonempty {T:Type} (l:list T) := match l with [] => false | _ => true end.
Definition inputs i := filter (fun a => nonempty (responses i a)) alphabet.
Definition samples i :=
  let x:=nonce i in let c:=machine_at x in let y:=Pos.succ x in let z:=Pos.succ y in
  if Nat.eqb (num c) 3 then [(c,x);(setnum 4 c,y);(setnum 5 c,z)] else [(c,x)].
Definition high i := if Nat.eqb (num (repr i)) 3 then
  [(setnum 6 (repr i),Pos.succ (Pos.succ (nonce i)))] else [].
Definition clip n c := setnum (Nat.min n (num c)) c.
Definition projects i x := In x (map snd (samples i)).
Definition depicts i c x :=
  In i row_ids /\ ordinary i=true /\ In (clip 5 c,x) (samples i).
Definition client i a := In a (inputs i).
Definition adjacent i j := In j (items (relation i)).
Definition updates i e h j := exists p, In (h,j,p) (responses i e).
End Direct.
Import Direct.

Module Clamp.
Import Reverse.

Inductive parallel {X Y:Type} (R:X->Y->Prop) : Actor.tree X -> Actor.tree Y -> Prop :=
| mismatch : parallel R reject reject
| ends x y : R x y -> parallel R (pure x) (pure y)
| both k q f g : (forall j, parallel R (f j) (g j)) -> parallel R (send k q f) (send k q g).
Lemma bind_parallel {X Y Z U} (R:X->Y->Prop) (Q:Z->U->Prop) f g s t :
  parallel R s t -> (forall x y, R x y -> parallel Q (f x) (g y)) ->
  parallel Q (chain s f) (chain t g).
Proof. induction 1; intro; cbn[chain]; [constructor|auto|constructor; auto]. Qed.
Definition raises n i c d := d=grow i c /\ n<=num c.
Lemma feed_bound n i f p m w : n<=m ->
  parallel (raises n i) (feed f p m w) (feed f p (i+m) w).
Proof.
  revert p m w; induction f as [|f IH]; intros p m w H; [constructor|].
  cbn [feed]. destruct (split_digit w) as [a [u|]].
  - destruct p as [|[k|h]].
    + rewrite <-Nat.add_succ_r. apply IH; lia.
    + constructor; auto.
    + destruct a; auto.
  - constructor. split; [reflexivity|exact H].
Qed.
Lemma supply_bound c f i w :
  parallel (raises (num c) i) (supply f c w) (supply f (grow i c) w).
Proof. unfold supply; apply feed_bound; lia. Qed.
Definition matches n (x y:answer) :=
  snd x=snd y /\ clip n (fst x)=clip n (fst y).
Lemma clip_raise n c i : n<=num c -> clip n c=clip n (grow i c).
Proof.
  intros H. unfold clip,grow,setnum; cbn [pos num carry].
  rewrite !Nat.min_l by lia. reflexivity.
Qed.
Lemma request_bound n c f k q i : 5<=n -> S n<=num c ->
  parallel (matches n) (request f c k q) (request f (grow i c) k q).
Proof.
  intros T M. destruct k as [|k]; [constructor|].
  destruct q as [|[|[|q]]]; cbn [request]; [| | |constructor].
  - eapply bind_parallel; [apply supply_bound|]. intros x y [-> N]. constructor.
    split; [reflexivity|apply clip_raise; lia].
  - assert (B:full c=true).
    { apply Nat.ltb_lt. destruct (pos c); cbn [active]; lia. }
    rewrite B,(full_grow i _ B),(drop_grow i _ B).
    constructor. split; [reflexivity|]. apply clip_raise. cbn [drop num]; lia.
  - eapply bind_parallel; [apply supply_bound|]. intros x y [-> N].
    assert (B:full x=true).
    { apply Nat.ltb_lt. destruct (pos x); cbn [active]; lia. }
    rewrite B,(full_grow i _ B),(drop_grow i _ B).
    constructor. split; [reflexivity|]. apply clip_raise. cbn [drop num]; lia.
Qed.
Section Proof.
Variable o:outline id id.
Hypothesis update : forall i c d x,
  active_row o i c x -> clip 5 c=clip 5 d -> active_row o i d x.
Lemma cover_raise i x e v w :
  parallel (matches 5) v w ->
  forall j p, cover o i x e v j p -> cover o i x e w j p.
Proof.
  induction 1 as [|[c h][d k] [E Q]|m r f g P IH]; intros j p C; cbn [cover] in *.
  - exact C.
  - cbn [fst snd] in E,Q. subst k.
    destruct C as [u [y [J R]]]. exists u,y. split; [exact (update u c d y J Q)|exact R].
  - destruct C as [D [F C]]. split; [exact D|]. split; [exact F|]. destruct C as [J|[A B]].
    + left; assumption.
    + right. split; [exact A|]. intros. apply IH,B; assumption.
Qed.
End Proof.
End Clamp.

Module Witness.
Import Reverse.

Local Opaque states values out164 inv164 near164 edges164 dangerous vertex raw directory relation
             responses repr samples meta_at ordinary inputs origin.
Lemma eq_event a b : event_eq a b=true -> a=b.
Proof.
  destruct a as [k q],b as [i j]. unfold event_eq; cbn. rewrite andb_true_iff,!Nat.eqb_eq.
  intros [-> ->]; reflexivity.
Qed.
Definition eq_sig (a b:signal) :=
  andb (event_eq (fst a) (fst b)) (Nat.eqb (snd a) (snd b)).
Lemma eq_signal a b : eq_sig a b=true -> a=b.
Proof.
  destruct a as [e h],b as [t k]. intros H. apply andb_true_iff in H as [E K].
  apply eq_event in E. apply Nat.eqb_eq in K. cbn in *; subst; reflexivity.
Qed.
Fixpoint eq_line (u v:line) :=
  match u,v with
  | [],[] => true
  | a::p,b::q => andb (eq_sig a b) (eq_line p q)
  | _,_ => false
  end.
Lemma eq_line_ok u v : eq_line u v=true -> u=v.
Proof.
  revert v; induction u as [|a p IH]; intros [|b q] H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [H J]. apply eq_signal in H. apply IH in J. congruence.
Qed.
Fixpoint opens (w:line) e (v:line) :=
  match w,v with
  | [],b::_ => event_eq e (fst b)
  | a::p,b::q => andb (eq_sig a b) (opens p e q)
  | _,_ => false
  end.
Lemma opens_ok w e v : opens w e v=true -> exists r t, v=w++(e,r)::t.
Proof.
  revert v; induction w as [|a p IH]; intros [|[b j] q] H; try discriminate.
  - cbn [opens fst] in H. apply eq_event in H. subst; exists j,q; reflexivity.
  - apply andb_true_iff in H as [H J]. apply eq_signal in H. apply IH in J as [r [t F]].
    subst; exists r,t; reflexivity.
Qed.

Definition follow d s :=
  if has vertex d then
    map snd (filter (fun b => eq_sig (fst b) s) (get edges164 d))
  else [].
Definition reaches i p := fold_left (fun ds s => flat_map (fun d=>follow d s) ds) p [i].
Definition possible i w e :=
  existsb (fun d => andb (has vertex d)
    (existsb (fun b=>event_eq e (fst (fst b))) (get edges164 d))) (reaches i w).
Definition done i w j :=
  existsb (Pos.eqb j) (match w with
    | [] => follow i ((0,3),0)
    | _ => reaches i w
    end).
Local Transparent vertex.
Local Opaque get has.
Lemma pick_sig (l:list (signal*id)) t f :
  In f (map snd (filter (fun b => eq_sig (fst b) t) l)) -> In (t,f) l.
Proof.
  intros H. apply in_map_iff in H as [[s k] [E J]].
  apply filter_In in J as [I Q]. apply eq_signal in Q; cbn in Q,E; subst; exact I.
Qed.
Lemma follow_ok {d e h f} : In f (follow d (e,h)) -> jump d e h f.
Proof.
  unfold follow. destruct (has vertex d) eqn:D; [|contradiction].
  intros H. split; [exact (has_list states d D)|]. exact (pick_sig _ _ _ H).
Qed.
Lemma reaches_ok i w j : In j (reaches i w) -> trace jump i w j.
Proof.
  revert j; induction w as [|[e h] w IH] using rev_ind; intros j H.
  - destruct H as [<-|[]]. constructor.
  - unfold reaches in H. rewrite fold_left_app in H. cbn [fold_left] in H.
    apply in_flat_map in H as [d [K F]]. eapply extend; [apply IH,K|apply follow_ok,F].
Qed.
Lemma possible_ok {i w e} : possible i w e=true -> may_start i w e.
Proof.
  unfold possible. intro H. rewrite existsb_exists in H. destruct H as [d [D H]].
  apply andb_true_iff in H as [V L].
  apply existsb_exists in L as [[[a h] f] [J E]]. apply eq_event in E. cbn in E; subst.
  exists d,h,f. split; [apply reaches_ok,D|]. split; [exact (has_list states d V)|exact J].
Qed.
Lemma done_ok {i w j} : done i w j=true -> complete i w j.
Proof.
  intro H. apply existsb_exists in H as [d [K E]]. apply Pos.eqb_eq in E. subst.
  destruct w as [|a w].
  - right. split; [reflexivity|apply follow_ok,K].
  - left. apply reaches_ok,K.
Qed.

Definition backwards x a h y p :=
  existsb (fun z => andb (Pos.eqb x (fst z)) (eq_line p (snd z))) (inv164 (a,h) y).
Definition actual x a h y p :=
  andb (backwards x a h y p)
    (existsb (fun z => andb (Nat.eqb h (fst (fst z)))
      (andb (Pos.eqb y (snd (fst z))) (eq_line p (snd z)))) (out164 x a)).
Definition advance x a w e :=
  existsb (fun z => andb (opens w e (snd z))
    (backwards x a (fst (fst z)) (snd (fst z)) (snd z))) (out164 x a).
Lemma backwards_ok x a h y p : backwards x a h y p=true -> In (x,p) (inv164 (a,h) y).
Proof.
  intro H. apply existsb_exists in H as [[z w] [I E]]. apply andb_true_iff in E as [J K].
  apply Pos.eqb_eq in J. apply eq_line_ok in K. cbn in J,K; subst; exact I.
Qed.
Lemma actual_ok {x a h y p} : actual x a h y p=true -> acts x a h y p.
Proof.
  intro H. apply andb_true_iff in H as [E K]. split; [|apply backwards_ok,E].
  apply existsb_exists in K as [[[r z] w] [I K]]. apply andb_true_iff in K as [H K].
  apply andb_true_iff in K as [J K]. apply Nat.eqb_eq in H. apply Pos.eqb_eq in J.
  apply eq_line_ok in K. cbn in H,J,K; subst; exact I.
Qed.
Lemma advance_ok {x a w e} : advance x a w e=true ->
  exists h y r v, acts x a h y (w++(e,r)::v).
Proof.
  intro H. apply existsb_exists in H as [[[r y] p] [I K]]. apply andb_true_iff in K as [J B].
  apply opens_ok in J as [m [l E]]. cbn [snd] in E. subst.
  exists r,y,m,l. split; [exact I|apply backwards_ok,B].
Qed.
End Witness.
Import Witness.

Module Policy.
Import Reverse.

Definition fit x e p h b j :=
  map (fun u => (j,snd u)) (filter (fun u =>
    if equal (clip 5 b) (fst u) then
      andb (has raw (snd u)) (actual x e h (snd u) p)
    else false) (samples j)).
Definition endpoints i x e p b h :=
  flat_map (fun r =>
    let j:=snd (fst r) in
    if andb (h=?fst (fst r)) (andb (has directory j) (ordinary j))
    then if done (origin i) p (origin j) then fit x e p h b j else []
    else []) (responses i e).
Definition attached j (r:id*id) :=
  if has (relation (fst r)) j then
    forallb (fun u=>near164 (snd r) (snd u)) (samples j)
  else false.
Definition lock x e j :=
  forallb (fun u=>existsb (Pos.eqb (snd u)) (dangerous x e)) (samples j).
Definition allows j e := existsb (event_eq e) (inputs j).
Definition matched (l:list (nat*(id->bool))) (r:nat*id*line) :=
  existsb (fun b=>if Nat.eqb (fst b) (fst (fst r)) then snd b (snd (fst r)) else false) l.
Definition dispatch e (l:list (nat*(id->bool))) j :=
  if allows j e then forallb (matched l) (responses j e) else false.
(* Requests from an inner row and supplies from the top row use
   the same test on the intermediate child. Only the endpoint and
   the admissible early stop differ. *)
Fixpoint check_path {X} i x e (finish:line->X->list (id*id)) (stop:event->id->bool)
    (v:Actor.tree X) p : id->bool :=
  match v with
  | reject => fun _=>false
  | pure b =>
    let l:=finish p b in fun j=>existsb (attached j) l
  | send k q g =>
    let t:=(k,q) in
    if andb (advance x e p t) (possible (origin i) p t) then
      let l:=map (fun h=>(h,check_path i x e finish stop (g h) (p++[(t,h)]))) (heights k q) in
      fun j=>if stop t j then true else dispatch t l j
    else fun _=>false
  end.
Definition policy i x e :=
  check_path i x e (fun p r=>endpoints i x e p (fst r) (snd r)) (lock x).
Definition try_one i (u:control*id) (e:event) :=
  forallb (policy i (snd u) e (request 40 (fst u) (fst e) (snd e)) []) (items (relation i)).
Definition test i :=
  if ordinary i then
    forallb (fun u=>forallb (try_one i u) (inputs i)) (samples i++high i)
  else true.
Lemma checked : forallb test row_ids=true.
Proof. Helper.vm_check_eq. Qed.
End Policy.
Import Policy.

Module Model.
Import Reverse Clamp.

Definition gate_tag p :=
  key 13 (match p with g0=>2|g1=>3|g2=>4|g3=>5|g4=>6|g5=>7 end)%uint63.
Definition gate_label p :=
  let x:=key 7 (match p with g0=>0|g1=>1|g2=>2|g3=>3|g4=>4|g5=>5 end)%uint63 in
  label (gate_tag p) (corner x (key 7 13) (key 7 0)).
Definition model :=
  @shape id id Direct.adjacent Direct.client Direct.updates depicts
    (fun a p=>a=gate_label p) projects alarmed linked acts
    (fun i=>may_start (origin i)) (fun i w j=>complete (origin i) w (origin j))
    (fun i=>refuge (origin i)).
Lemma no_block : avoidance model.
Proof.
  exact (Lift.no_block model (fun x y=>iff_refl _) (fun x a h y p=>iff_refl _)
          (fun x y a H=>H) origin (fun i s=>iff_refl _) (fun i w e H=>H)).
Qed.
Lemma stutter : forallb (fun x=>actual x (0,3) 0 x []) values=true.
Proof. Helper.vm_check_eq. Qed.
Lemma no_loss : stability model.
Proof.
  refine (Lift.no_loss model (fun x y=>iff_refl _) (fun x a h y p=>iff_refl _)
          _ origin (fun i s=>iff_refl _) (fun i w e H=>H)).
  intros x y [X _]. apply actual_ok. exact (proj1 (forallb_forall _ _) stutter x X).
Qed.

Local Opaque states values out164 inv164 near164 edges164 dangerous row_ids relation
   responses repr samples meta_at ordinary inputs origin raw vertex directory.

Lemma active_ends {i x e p c h j} :
  existsb (attached j) (endpoints i x e p c h)=true ->
  cover model i x e (pure (c,h)) j p.
Proof.
  rewrite existsb_exists. intros [[f z] [F J]].
  unfold endpoints in F. rewrite in_flat_map in F.
  destruct F as [[[r u] w] [R F]]. cbn [fst snd] in F.
  destruct (andb _ _) eqn:Q; [|contradiction].
  apply andb_true_iff in Q as [B Q]. apply Nat.eqb_eq in B; subst r.
  apply andb_true_iff in Q as [D N].
  destruct (done (origin i) p (origin u)) eqn:L; [|contradiction].
  unfold fit in F. rewrite in_map_iff in F. destruct F as [[b t] [M F]].
  injection M as U Z. cbn [snd] in Z. subst f z.
  rewrite filter_In in F. destruct F as [S F]. cbn [fst snd] in F.
  destruct (equal _ _) eqn:E; [|discriminate].
  apply equal_ok in E. subst b. apply andb_true_iff in F as [V H].
  cbn [attached fst snd] in J. unfold attached in J; cbn [fst snd] in J.
  destruct (has (relation u) j) eqn:Y; [|discriminate].
  exists u,t. split.
  - split; [|split; assumption]. change (has (index_list row_ids) u=true) in D.
    apply has_list,D.
  - split; [exact (in_map snd _ _ S)|].
    split; [exact (included (relation u) j Y)|]. split.
    + intros y A. change (projects j y) in A. unfold projects in A.
      rewrite in_map_iff in A. destruct A as [v [<- W]].
      split; [change (has (index_list values) t=true) in V; apply has_list,V|].
      exact (proj1 (forallb_forall _ _) J v W).
    + split; [exists w; exact R|]. split; [exact (actual_ok H)|exact (done_ok L)].
Qed.

Lemma stuck {x e j} :
  lock x e j=true -> forall y, projects j y -> alarmed x y e.
Proof.
  intros L y A. unfold projects in A. rewrite in_map_iff in A. destruct A as [v [<- F]].
  unfold lock in L. apply forallb_forall with (x:=v) in L; [|exact F].
  apply existsb_exists in L as [z [K E]]. apply Pos.eqb_eq in E. subst z. exact K.
Qed.
Lemma lookup (f:nat->id->bool) hs h d p :
  matched (map (fun r=>(r,f r)) hs) (h,d,p)=true -> f h d=true.
Proof.
  unfold matched. rewrite existsb_exists. intros [b [I K]].
  rewrite in_map_iff in I. destruct I as [r [<- I]]. cbn [fst snd] in K.
  destruct (Nat.eqb r h) eqn:E; [|discriminate].
  apply Nat.eqb_eq in E; subst; assumption.
Qed.
Lemma answered e (f:nat->id->bool) hs j :
  dispatch e (map (fun h=>(h,f h)) hs) j=true ->
  Direct.client j e /\
    forall h d, Direct.updates j e h d -> f h d=true.
Proof.
  unfold dispatch. destruct (allows j e) eqn:A; [|discriminate]. intro J. split.
  - unfold allows in A. rewrite existsb_exists in A.
    destruct A as [y [Y E]]. apply eq_event in E; subst; exact Y.
  - intros h d [p T]. rewrite forallb_forall in J.
    exact (lookup f hs h d p (J (h,d,p) T)).
Qed.
Lemma policy_ok {i x e v} : forall p j, policy i x e v p j=true -> cover model i x e v j p.
Proof.
  induction v as [|[b h]|k q g IH]; intros p j P; cbn [policy check_path fst snd cover] in *.
  - discriminate.
  - exact (active_ends P).
  - destruct (andb _ _) eqn:A; [|discriminate]. apply andb_true_iff in A as [R B].
    split; [exact (advance_ok R)|]. split; [exact (possible_ok B)|].
    destruct (lock _ _ _) eqn:F.
    + left. exact (stuck F).
    + right.
      destruct (answered (k,q) (fun h=>policy i x e (g h) (p++[((k,q),h)]))
                  (heights k q) j P) as [L M].
      split; [exact L|]. intros h d J. exact (IH _ _ _ (M h d J)).
Qed.
End Model.
Import Model.

Module Transfer.
Import Reverse Clamp.

Lemma bound : forallb (fun i => num (repr i)<=?3) row_ids=true.
Proof. Helper.vm_check_eq. Qed.
Local Opaque row_ids relation responses nonce ordinary inputs origin raw vertex directory machine_at.

Lemma saturated {i c x} : depicts i c x -> 5<=num c ->
  (num (repr i)=?3)=true /\ clear c=clear (repr i) /\ x=Pos.succ (Pos.succ (nonce i)).
Proof.
  intros [H [U I]] L.
  pose proof (proj1 (Nat.leb_le _ _) (proj1 (forallb_forall _ _) bound i H)) as M.
  unfold samples in I. fold (repr i) in I.
  unfold clip in I. rewrite Nat.min_l in I by lia.
  destruct (num (repr i)=?3); [destruct I as [I|[I|[I|[]]]]|destruct I as [I|[]]].
  all: try solve [pose proof (f_equal (fun v:control*id=>num (fst v)) I) as F;
                  cbn [fst setnum num] in F; lia].
  split; [reflexivity|]. split.
  - symmetry;exact (f_equal (fun v:control*id=>clear (fst v)) I).
  - symmetry;exact (f_equal (@snd control id) I).
Qed.

Lemma test_cases i c x : depicts i c x ->
  exists d, In (d,x) (samples i++high i) /\
    (c=d \/ (6<=num d /\ exists k, c=grow k d)).
Proof.
  intros [H [U I]]. destruct (Nat.le_gt_cases (num c) 5) as [B|B].
  - exists c. split; [|left; reflexivity]. apply in_or_app. left.
    assert (E:clip 5 c=c).
    { unfold clip. rewrite Nat.min_r by assumption. destruct c; reflexivity. }
    rewrite E in I; exact I.
  - destruct (saturated (conj H (conj U I) : depicts i c x) ltac:(lia)) as [D [T ->]].
    exists (setnum 6 (repr i)). split.
    + apply in_or_app; right. unfold high. rewrite D. left; reflexivity.
    + right. split; [apply Nat.le_refl|]. exists (num c-6).
      change (c=grow (num c-6) (setnum 6 (clear (repr i)))).
      rewrite <-T. unfold grow,setnum,clear; cbn [num pos carry].
      replace (num c-6+6) with (num c) by lia. destruct c; reflexivity.
Qed.

Lemma finite i j d x k q :
  In i row_ids -> ordinary i=true -> In (d,x) (samples i++high i) ->
  Direct.client i (k,q) -> Direct.adjacent i j ->
  cover model i x (k,q) (request 40 d k q) j [].
Proof.
  intros H U F A J.
  pose proof (proj1 (forallb_forall _ _) Policy.checked i H) as B.
  unfold Policy.test in B. rewrite U in B.
  rewrite forallb_forall in B. specialize (B (d,x) F).
  rewrite forallb_forall in B. specialize (B (k,q) A).
  unfold try_one in B. rewrite forallb_forall in B. specialize (B j J).
  exact (policy_ok _ _ B).
Qed.
Theorem local_rows : Tower.checked model.
Proof.
  intros i c x j k q D P A.
  destruct (test_cases i c x D) as [b [F H]].
  destruct D as [X [Y _]]. pose proof (finite i j b x k q X Y F A P) as E.
  destruct H as [->|[N [u ->]]]; [exact E|].
  refine (cover_raise model _ i x (k,q) _ _ (request_bound 5 b 40 k q u (Nat.le_refl _) N) j [] E).
  intros g c d t [J [K I]] W. split; [exact J|]. split; [exact K|].
  change (In (clip 5 d,t) (samples g)). rewrite <- W; exact I.
Qed.
End Transfer.
Import Transfer.

Module Activate.
Import Reverse Clamp.

Definition kid := key 7 13.
Definition child := key 13 1.
Definition adult := key 13 8.
Definition one := live start (sleep g0).
Definition seedO := parent child kid (gate_label g0).
Definition seedE := parent adult kid seedO.
Definition connection x y := andb (has raw x) (near164 x y).
Definition secure d s :=
  andb (connection (first s) (second s))
    (andb (connection (second s) (third s))
      (match Masks.masks164 d (first s) with None=>false | Some c=>negb (present (rightside s) c) end)).
Local Opaque near164 values origin samples Masks.masks164 relation row_ids.
Lemma link {x y} : connection x y=true -> linked x y.
Proof.
  intros H. apply andb_true_iff in H as [L R].
  split; [exact (has_list values x L)|assumption].
Qed.
Lemma shelter d s : secure d s=true -> refuge d s.
Proof.
  intros H. apply andb_true_iff in H as [L H]. apply andb_true_iff in H as [R Q].
  split; [exact (link L)|]. split; [exact (link R)|].
  destruct (Masks.masks164 d (first s)) as [c|]; [|discriminate].
  exists c. split; [reflexivity|]. intro I.
  assert (P:present (rightside s) c=true).
  { apply existsb_exists. exists (rightside s). split; [exact I|].
    unfold pair_eq. rewrite !Pos.eqb_refl. reflexivity. }
  rewrite P in Q; discriminate.
Qed.
Lemma sleeping p : carries model (gate_label p) (sleep p).
Proof.
  eapply dormant; [reflexivity| |apply link].
  - change (projects (gate_tag p) (head (gate_label p))).
    unfold projects. destruct p; vm_compute; left; reflexivity.
  - destruct p; vm_compute; reflexivity.
Qed.
Definition fresh_ok i b :=
  andb (has directory i)
    (andb (ordinary i)
      (andb (has (relation i) (code b))
        (andb (connection kid (head b)) (secure (origin i) (region b))))).
Lemma fresh i b n :
  carries model b n -> fresh_ok i b=true -> samples i=[(start,kid)] ->
  carries model (parent i kid b) (live start n).
Proof.
  intros H F S. unfold fresh_ok in F.
  apply andb_true_iff in F as [J F]. apply andb_true_iff in F as [M F].
  apply andb_true_iff in F as [Y F]. apply andb_true_iff in F as [Z D].
  apply on.
  - split; [exact (has_list row_ids _ J)|]. split; [exact M|].
    change (In (clip 5 start,kid) (samples i)). rewrite S. left; reflexivity.
  - change (In kid (map snd (samples i))). rewrite S; left; reflexivity.
  - exact (included (relation i) _ Y).
  - exact (link Z).
  - exact (shelter _ _ D).
  - exact H.
Qed.
Lemma first_born : carries model seedO one.
Proof. refine (fresh child _ _ (sleeping g0) _ _); vm_compute; reflexivity. Qed.
Lemma second_born : carries model seedE newpair.
Proof. refine (fresh adult _ _ first_born _ _); vm_compute; reflexivity. Qed.

Definition accept p : event :=
  match p with g0|g5=>(3,1)|g1|g4=>(1,0)|g2|g3=>(2,0) end.
Definition later p := match p with
  | g0=>g1 | g1=>g2 | g2=>g3 | g3=>g4 | g4=>g5 | g5=>g0 end.
Definition following p := match p with g5=>seedE | _=>gate_label (later p) end.
Definition progressed p := match p with g5=>newpair | _=>sleep (later p) end.
Lemma follows p : carries model (following p) (progressed p).
Proof. destruct p; [apply sleeping|apply sleeping|apply sleeping|apply sleeping|apply sleeping|apply second_born]. Qed.
Definition return_height p := match p with g0|g5=>5 | _=>0 end.
Lemma exchange p :
  offered model (gate_label p) (fst (accept p)) (snd (accept p)) (return_height p) (following p).
Proof.
  split; [exact (profile _ _ _ (follows p))|]. split.
  - exists ([]:line). destruct p; vm_compute; left; reflexivity.
  - split; [apply link; destruct p; vm_compute; reflexivity|].
    exists ([]:line). split.
    + apply actual_ok. destruct p; vm_compute; reflexivity.
    + destruct p; constructor.
Qed.
Lemma ready_gate p :
  local (rules model) (gate_label p) (fst (accept p)) (snd (accept p)) (sleep p).
Proof.
  exists (progressed p),(return_height p). split; [destruct p; reflexivity|].
  exists (following p). split; [exact (exchange p)|exact (follows p)].
Qed.
Lemma inputs_at p : inputs (gate_tag p)=[accept p].
Proof. destruct p; vm_compute; reflexivity. Qed.
Lemma only (e:event) u l : l=[e] -> In u l -> e=u.
Proof. intros -> [H|[]]; exact H. Qed.
Lemma gate_accepts p k q :
  Direct.client (gate_tag p) (k,q) ->
  local (rules model) (gate_label p) k q (sleep p).
Proof.
  unfold Direct.client. intros A.
  pose proof (only (accept p) (k,q) (inputs (gate_tag p)) (inputs_at p) A) as D.
  exact (eq_ind (accept p)
    (fun e=>local (rules model) (gate_label p) (fst e) (snd e) (sleep p))
    (ready_gate p) (k,q) D).
Qed.
Lemma unseal (o:outline id id) u a i k q :
  accepts o=u -> code a=i -> allowed o a k q -> u i (k,q).
Proof. intros <- <- [H _]. exact H. Qed.
Lemma exposed : accepts model=Direct.client.
Proof. reflexivity. Qed.
Lemma handshake_ok : sleepers model.
Proof.
  intros a p k q P H. change (a=gate_label p) in P. subst a.
  exact (gate_accepts p k q (unseal model Direct.client
    (gate_label p) (gate_tag p) k q exposed eq_refl H)).
Qed.
Theorem consistent_model : consistent (rules model).
Proof. exact (synthesis model local_rows handshake_ok Model.no_block Model.no_loss). Qed.
End Activate.
Import Activate.

Module Drive.
Import Clamp.

Definition stamp i := phase (meta_at i).
Definition base_control i := clear (repr i).
Definition plane i :=
  if source i then nonce i else Pos.succ (Pos.succ (nonce i)).
Definition big i := andb (ordinary i) (num (repr i)=?3).
Definition virtual i := orb (source i) (big i).
Definition given e :=
  match e with (0,q) => [Nat.eqb q 1] | _ => give e end.
Definition height e := match e with (0,_)=>0 | (k,q)=>standard k q end.
Definition keeps (e:event) i j :=
  if source i then
    match next (stamp i) (Nat.eqb (snd e) 1) with
    | None=>false
    | Some f=>andb (source j) (stamp j=?f)
    end
  else big j.
Definition top_goals i :=
  filter (fun e=>match next (stamp i) (Nat.eqb (snd e) 1) with
                 | Some _=>true | None=>false end) [(0,0);(0,1)].
Definition goals i := if source i then top_goals i else inputs i.
Fixpoint supply_word c w : Actor.tree control :=
  match w with
  | [] => pure c
  | z::p => chain (supply 40 (clear c) (digit z))
                   (fun b => supply_word (grow (num c) b) p)
  end.
Definition plans i e :=
  map (fun t=>snd (fst t)) (filter (fun r =>
    let j:=snd (fst r) in
    andb (Nat.eqb (height e) (fst (fst r)))
      (andb (has directory j) (keeps e i j))) (responses i e)).
Definition emits i e p c :=
  map (fun j=>(j,plane j))
    (filter (fun j=>andb (equal (clear c) (base_control j))
       (andb (has raw (plane j))
         (andb (actual (plane i) e (height e) (plane j) p)
               (done (origin i) p (origin j))))) (plans i e)).
Definition policy i e :=
  check_path i (plane i) e (emits i e) (fun _ _=>false).
Definition trial i e :=
  forallb (policy i e (supply_word (base_control i) (given e)) []) (items (relation i)).
Definition check i :=
  if virtual i then forallb (trial i) (goals i) else true.
Lemma passes : forallb check row_ids=true.
Proof. Helper.vm_check_eq. Qed.
End Drive.
Import Drive.

Module Supply.
Import Clamp.

Local Opaque inputs out164 inv164 near164 responses relation samples origin row_ids values
      virtual plane base_control repr meta_at keeps source goals.
Definition status i := In i row_ids /\ virtual i=true.
Definition seat i (b:point id id) :=
  Direct.adjacent i (code b) /\ refuge (origin i) (region b).
Definition window i (b:point id id) := region (parent i (plane i) b).
Definition aligned d i b := status i /\ seat i b /\ refuge d (window i b).
Definition completed i e f u b :=
  exists j, In j (plans i e) /\ clear u=base_control j /\ aligned f j b.
Lemma valid_plan {i e j} : In j (plans i e) -> In j row_ids /\ keeps e i j=true.
Proof.
  unfold plans. rewrite in_map_iff. intros [v [<- H]].
  rewrite filter_In in H. destruct H as [_ H]. apply andb_true_iff in H as [_ H].
  apply andb_true_iff in H as [L R]. split; [exact (has_list row_ids _ L)|exact R].
Qed.
Local Transparent keeps virtual.
Lemma available {i e j} : In j (plans i e) -> status j.
Proof.
  intros P. destruct (valid_plan P) as [I K]. split; [exact I|].
  unfold virtual,keeps in *. destruct (source i).
  - destruct (next _ _) eqn:N; [|discriminate].
    apply andb_true_iff in K as [J _]. rewrite J; reflexivity.
  - rewrite K; apply orb_true_r.
Qed.
Lemma responsive {d s e h f} :
  refuge d s -> jump d e h f -> safe2 model s e.
Proof.
  exact (Lift.safe_jump model (fun _ _=>iff_refl _) (fun _ _ _ _ _=>iff_refl _)
           (fun _ _ _ H=>H) d s e h f).
Qed.
Lemma advance_marker {d s e h f t} :
  refuge d s -> jump d e h f -> move3 model s e h t -> refuge f t.
Proof.
  exact (Lift.after_jump model (fun _ _=>iff_refl _) (fun _ _ _ _ _=>iff_refl _)
           d s e h f t).
Qed.
Lemma silent {d s f} : refuge d s -> jump d (0,3) 0 f -> refuge f s.
Proof.
  intros H J. eapply advance_marker; [exact H|exact J|].
  split; [exact (proj1 H)|]. exists ([]:line). split; [|constructor].
  exact (actual_ok (proj1 (forallb_forall _ _) stutter (first s) (proj1 (proj1 H)))).
Qed.
Lemma delivered i e p u r (b:point id id) :
  In r (emits i e p u) -> attached (code b) r=true ->
  projects (code b) (head b) ->
  let j:=fst r in
  In j (plans i e) /\ clear u=base_control j /\
  Direct.adjacent j (code b) /\ linked (plane j) (head b) /\
  acts (plane i) e (height e) (plane j) p /\ complete (origin i) p (origin j).
Proof.
  unfold emits. rewrite in_map_iff. intros [j [<- M]] J B.
  rewrite filter_In in M. destruct M as [P H].
  apply andb_true_iff in H as [C H]. apply equal_ok in C.
  apply andb_true_iff in H as [L H]. apply andb_true_iff in H as [A F].
  unfold attached in J. cbn [fst snd] in J.
  destruct (has (relation j) (code b)) eqn:Y; [|discriminate]. cbn [fst].
  split; [exact P|]. split; [exact C|]. split; [exact (included (relation j) (code b) Y)|].
  split.
  - split; [exact (has_list values _ L)|].
    unfold projects in B. rewrite in_map_iff in B. destruct B as [v [<- V]].
    exact (proj1 (forallb_forall _ _) J v V).
  - split; [exact (actual_ok A)|exact (done_ok F)].
Qed.
Lemma relay {i d e f b v} :
  aligned d i b -> jump d e (height e) f ->
  forall p t, trace (move3 model) (region b) p (region t) ->
    projects (code t) (head t) -> Drive.policy i e v p (code t)=true ->
    Oracle.safe (rules model) v t (completed i e f).
Proof.
  intros [C [[N B] H]] J.
  induction v as [|u|k q g IH]; intros p t T X P; cbn [Drive.policy check_path Oracle.safe] in *.
  - discriminate.
  - rewrite existsb_exists in P. destruct P as [r [R E]].
    destruct (delivered i e p u r t R E X) as [D [F [K [M [A G]]]]].
    exists (fst r). split; [exact D|]. split; [exact F|]. split; [exact (available D)|].
    split.
    + split; [exact K|]. exact (Model.no_loss i _ _ _ _ B G T).
    + refine (advance_marker H J _). split; [exact M|].
      exists p. split; [exact A|exact (trace_upper model _ _ _ T)].
  - destruct (andb _ _) eqn:M; [|discriminate]. apply andb_true_iff in M as [F G].
    destruct (answered (k,q) (fun h=>Drive.policy i e (g h) (p++[((k,q),h)]))
                (heights k q) (code t) P) as [L Q].
    split.
    + split; [exact L|]. split.
      * exact (responsive H J p (k,q) _
          (advance_ok F) (trace_upper model _ _ _ T)).
      * exact (Model.no_block i _ _ _ _ B (possible_ok G) T).
    + intros h r [V [U W]]. eapply IH; [eapply extend; [exact T|exact W]|exact V|exact (Q h _ U)].
Qed.
Theorem safe_drive i d e f b :
  aligned d i b -> jump d e (height e) f -> In e (goals i) ->
  projects (code b) (head b) ->
  Oracle.safe (rules model) (supply_word (base_control i) (given e)) b (completed i e f).
Proof.
  intros A J E Y. refine (relay A J [] b (empty _ _) Y _).
  destruct A as [[I M] [[K _] _]].
  pose proof (proj1 (forallb_forall _ _) passes i I) as P.
  unfold check in P. rewrite M in P.
  rewrite forallb_forall in P. specialize (P e E).
  unfold trial in P. rewrite forallb_forall in P. exact (P (code b) K).
Qed.
End Supply.
Import Supply.

Module Monitor.
Import Clamp.

Definition legal i :=
  forallb (fun a=>forallb (fun z=>existsb (Nat.eqb (fst (fst z))) (heights (fst a) (snd a)))
                            (responses i a)) (inputs i).
Definition faces i :=
  forallb (fun y=>andb (existsb (equal (clear (fst y))) fronts)
                       (active (pos (fst y))<=?num (fst y))) (samples i).
Lemma all_legal : forallb legal row_ids=true.
Proof. Helper.vm_check_eq. Qed.
Lemma all_faces : forallb (fun i => if ordinary i then faces i else true) row_ids=true.
Proof. Helper.vm_check_eq. Qed.
Lemma gate_ids p : In (gate_tag p) row_ids.
Proof. apply (has_list row_ids). destruct p; vm_compute; reflexivity. Qed.
Local Opaque row_ids responses samples fronts.
Lemma index_ok a n : carries model a n -> In (code a) row_ids.
Proof.
  destruct 1 as [a p P X L|i c x b n D Y J L P T].
  - change (a=gate_label p) in P; subst; apply gate_ids.
  - exact (proj1 D).
Qed.
Lemma permitted a n k q : carries model a n -> allowed model a k q -> In (k,q) alphabet.
Proof.
  intros _ [H _]. change (In (k,q) (inputs (code a))) in H.
  unfold inputs in H. rewrite filter_In in H; exact (proj1 H).
Qed.
Lemma height_ok {a n k q h b} :
  carries model a n -> allowed model a k q -> offered model a k q h b ->
  In h (heights k q).
Proof.
  intros H [P _] [_ [[w R] _]].
  pose proof (proj1 (forallb_forall _ _) all_legal (code a) (index_ok a n H)) as V.
  unfold legal in V. rewrite forallb_forall in V. specialize (V (k,q) P).
  rewrite forallb_forall in V. specialize (V (h,code b,w) R).
  rewrite existsb_exists in V. destruct V as [j [J E]]. apply Nat.eqb_eq in E. cbn [fst] in E. subst; exact J.
Qed.
Lemma live_ok a c n : carries model a (live c n) ->
  In (clear c) fronts /\ active (pos c)<=num c.
Proof.
  intro H. inversion H as [|i d x b s D Y J L P T]; subst.
  destruct D as [I [A D]].
  pose proof (proj1 (forallb_forall _ _) all_faces i I) as G.
  cbv beta iota zeta in G. rewrite A in G. unfold faces in G.
  rewrite forallb_forall in G. specialize (G (clip 5 c,x) D).
  apply andb_true_iff in G as [E N]. apply Nat.leb_le in N.
  cbn [clip setnum fst num pos] in N. split; [apply membership; exact E|lia].
Qed.

Definition left p := match p with g0=>6|g1=>5|g2=>4|g3=>3|g4=>2|g5=>1 end.
Definition watch n :=
  match n with sleep p=>waiting (left p) | live c _=>running (clip 9 c) end.
Lemma proper_watch a n : carries model a n -> proper (watch n).
Proof.
  intro H. destruct n as [p|c s].
  - destruct p; cbn; lia.
  - destruct (live_ok _ _ _ H) as [F N].
    unfold watch,proper,children. apply in_flat_map. exists (clear c). split; [exact F|].
    apply in_map_iff. exists (Nat.min 9 (num c)). split; [reflexivity|].
    apply in_seq. cbn [clear pos]. destruct (pos c); cbn [active] in *; lia.
Qed.
Lemma lift_choice {s t} : parallel (matches 9) s t ->
  forall r, In r (choices t) -> exists b, In b (choices s) /\ matches 9 b r.
Proof.
  induction 1 as [|x y H|k q f g P IH]; intros r A; cbn [choices] in *.
  - contradiction.
  - destruct A as [<-|[]]. exists x; split; [left; reflexivity|assumption].
  - apply in_flat_map in A as [h [Y T]]. destruct (IH h _ T) as [b [B C]].
    exists b. split; [apply in_flat_map; exists h; auto|exact C].
Qed.
End Monitor.
Import Monitor.

Module Child.
Import Clamp.

Definition candidate := flat_map (fun x=>map (fun n=>setnum n x) (seq 0 11)) fronts.
Definition equal_answer (a b:answer) :=
  andb (Nat.eqb (snd a) (snd b)) (equal (fst a) (fst b)).
Definition tested c e :=
  let '(k,q):=e in
  forallb (fun r=>let '(b,h):=r in
    if andb (existsb (equal (clear b)) fronts) (existsb (Nat.eqb h) (heights k q)) then
      existsb (equal_answer (clip 9 b,h)) (child_step (clip 9 c) k q)
    else true) (choices (request 40 c k q)).
Lemma valid : forallb (fun c=>forallb (tested c) alphabet) candidate=true.
Proof. Helper.vm_check_eq. Qed.
Local Opaque candidate child_step choices fronts heights.
Lemma equal_refl c : equal c c=true.
Proof. apply equal_ok; reflexivity. Qed.
Lemma checked c k q b h :
  In c candidate -> In (k,q) alphabet ->
  In (b,h) (choices (request 40 c k q)) -> In (clear b) fronts -> In h (heights k q) ->
  In (clip 9 b,h) (child_step (clip 9 c) k q).
Proof.
  intros C E B F H.
  pose proof (proj1 (forallb_forall _ _) valid c C) as K.
  rewrite forallb_forall in K. specialize (K (k,q) E).
  cbn [tested] in K. rewrite forallb_forall in K. specialize (K (b,h) B).
  assert (V:existsb (equal (clear b)) fronts=true)
    by (apply existsb_exists; exists (clear b); split; [exact F|apply equal_refl]).
  assert (W:existsb (Nat.eqb h) (heights k q)=true)
    by (apply existsb_exists; exists h; split; [exact H|apply Nat.eqb_refl]).
  cbv beta iota zeta in K. rewrite V,W in K. cbn [andb] in K. rewrite existsb_exists in K.
  destruct K as [[d j] [I A]]. apply andb_true_iff in A as [M N].
  apply Nat.eqb_eq in M. apply equal_ok in N. cbn [fst snd] in M,N. subst; exact I.
Qed.
Local Transparent candidate.
Lemma represent c : In (clear c) fronts -> num c<=10 -> In c candidate.
Proof.
  intros F N. apply in_flat_map. exists (clear c). split; [exact F|].
  apply in_map_iff. exists (num c). split; [destruct c; reflexivity|apply in_seq; lia].
Qed.
Lemma child_case c k q b h :
  In (clear c) fronts -> In (k,q) alphabet ->
  In (b,h) (choices (request 40 c k q)) -> In (clear b) fronts -> In h (heights k q) ->
  In (clip 9 b,h) (child_step (clip 9 c) k q).
Proof.
  intros C E B F H.
  destruct (Nat.le_gt_cases (num c) 10) as [D|D].
  - apply checked; [apply represent|..]; assumption.
  - set (x:=setnum 10 c).
    assert (R:c=grow (num c-10) x).
    { unfold grow,x,setnum; cbn [num pos carry]. replace (num c-10+10) with (num c) by lia.
      destruct c; reflexivity. }
    rewrite R in B.
    destruct (lift_choice (request_bound 9 x 40 k q (num c-10) ltac:(lia) (Nat.le_refl 10)) _ B)
      as [[v j] [I [Q L]]]. cbn [fst snd] in Q,L. subst j.
    assert (P:clip 9 x=clip 9 c).
    { unfold x,clip,setnum; cbn [num pos carry]. rewrite !Nat.min_l by lia. reflexivity. }
    assert (A:clear v=clear b).
    { change (clear (clip 9 v)=clear (clip 9 b)). now rewrite L. }
    rewrite <-P,<-L. apply checked; [apply represent; [exact C|apply Nat.le_refl]|exact E|exact I|rewrite A; exact F|exact H].
Qed.
End Child.
Import Child.

Module Track.
Import Credit Clamp.

Local Opaque allowed offered model.
Definition pace m k q h j :=
  match m,j with
  | waiting i,waiting f => f<i
  | waiting _, running _ => True
  | running c,running d => In (d,h) (child_step c k q)
  | running _,waiting _ => False
  end.
Lemma pace_gate {p k q n h} :
  handshake p k q=Some (n,h) -> pace (watch (sleep p)) k q h (watch n).
Proof.
  destruct p,k as [|[|[|[|k]]]],q as [|[|q]]; intro E; try discriminate;
    inversion E; subst; cbn; auto.
Qed.
Inductive run {X} : Actor.tree X -> mark -> stack -> X -> mark -> stack -> Prop :=
| leaf_run x m s : run (pure x) m s x m s
| branch_run k q g h x m j l s t u :
    reply k q h s t -> In h (heights k q) -> pace m k q h j ->
    run (g h) j t x l u -> run (send k q g) m s x l u.
Lemma read_run {X} (v:Actor.tree X) m s x j u :
  run v m s x j u -> eval v s x u /\ In x (choices v).
Proof.
  induction 1; cbn [choices]; split; [constructor|left;reflexivity| |].
  - destruct IHrun; eapply eSend; eassumption.
  - apply in_flat_map; exists h; tauto.
Qed.
(* Debit each call before it starts. The same induction yields the
   physical run, the observations of the monitor and the change returned
   by the child. In particular no a priori bound on stack depth is used. *)
Definition serves d :=
  forall a n s k q, carries model a n -> holds n s -> allowed model a k q ->
    mass n+sendcost k q<d ->
    exists b r t h, carries model b r /\ holds r t /\ offered model a k q h b /\
      reply k q h s t /\ In h (heights k q) /\ pace (watch n) k q h (watch r) /\
      mass r+h<=mass n+sendcost k q.

Lemma follow_priced {X d} w (v:Actor.tree X) post a n s l :
  serves d -> carries model a n -> holds n s ->
  Oracle.safe (rules model) v a post -> priced w v l -> mass n+l<d ->
  exists b r t x, carries model b r /\ holds r t /\ post x b /\
    run v (watch n) s x (watch r) t /\ mass r+w x<=mass n+l.
Proof.
  intro A. revert a n s l. induction v as [|x|k q g IH]; intros a n s l H Z C P B;
    cbn [Oracle.safe priced] in *.
  - contradiction.
  - exists a,n,s,x. repeat split; [exact H|exact Z|exact C|constructor|lia].
  - destruct C as [F G], P as [U V].
    destruct (A a n s k q H Z F ltac:(lia)) as (i&u&t&h&J&T&Q&Y&L&R&E).
    destruct (IH h i u t _ J T (G h i Q) (V h) ltac:(lia)) as (b&r&z&x&I&D&K&R0&M).
    exists b,r,z,x. split; [exact I|]. split; [exact D|]. split; [exact K|].
    split; [eapply branch_run; eassumption|lia].
Qed.

Lemma ask_once d : serves d.
Proof.
  induction d as [|d IH]; intros a n s k q G H K M; [lia|].
  pose proof (consistent_model a k q n G K) as C.
  destruct H as [p m|c n x s v V H].
  - destruct C as [r [h [J [b [L W]]]]].
    destruct (gate_ok m _ _ J) as [t [Y Z]].
    exists b,r,t,h. split; [exact W|]. split; [exact Z|]. split; [exact L|].
    split; [exact Y|]. split; [exact (height_ok G K L)|].
    split; [exact (pace_gate J)|eapply gate_mass; exact J].
  - destruct C as [i [F P]]. cbn [mass] in M.
    destruct (follow_priced prize _ _ i n v _ IH F H P priced_request ltac:(lia))
      as (j&r&u&[b h]&I&Z&A&U&W).
    destruct (read_run _ _ _ _ _ _ U) as [T Y].
    destruct (A r I) as [l [B D]]. cbn [fst snd] in B,D.
    destruct (@request_ok 40 k q x s c v b h u V T) as (y&t&Q&X).
    pose proof (height_ok G K B) as R.
    exists l,(live b r),(y::t),h. split; [exact D|]. split; [eapply Network.row; eassumption|].
    split; [exact B|]. split; [exact Q|]. split; [exact R|]. split.
    + exact (child_case c k q b h (proj1 (live_ok a c n G)) (Monitor.permitted a _ k q G K)
        Y (proj1 (live_ok l b r D)) R).
    + cbn [mass]. unfold prize in W; cbn [fst snd] in W. lia.
Qed.

Lemma priced_word w c : priced cell (supply_word c w) (cell c+2*length w).
Proof.
  revert c. induction w as [|z w IH]; intro c; cbn [supply_word].
  - cbn [priced]. lia.
  - eapply higher.
    + eapply priced_chain with (w:=cell) (m:=2*length w); [apply priced_supply|].
      intro x. exact (IH (grow (num c) x)).
    + change (cell c+length (digit z)+2*length w<=cell c+2*length (z::w)).
      destruct z; cbn [digit length T]; lia.
Qed.

End Track.
Import Track.

Module Wave.
Import Clamp.

Lemma split_run {X Y} (v:Actor.tree X) (g:X->Actor.tree Y) m s x j u :
  run (chain v g) m s x j u ->
  exists y k t, run v m s y k t /\ run (g y) k t x j u.
Proof.
  revert m s; induction v as [|y|a p f IH]; intros m s H; cbn [chain] in H.
  - inversion H.
  - exists y,m,s. split; [constructor|assumption].
  - inversion H; subst.
    match goal with V:run (chain (f ?h) g) ?i ?v x j u |- _ =>
      destruct (IH h i v V) as [b [r [l [Q W]]]] end.
    exists b,r,l. split; [eapply branch_run; eassumption|exact W].
Qed.
Lemma merge_run {X Y} (v:Actor.tree X) (g:X->Actor.tree Y) m s x j u y r t :
  run v m s y r t -> run (g y) r t x j u -> run (chain v g) m s x j u.
Proof.
  induction 1; cbn [chain]; intro; [assumption|eapply branch_run; eauto].
Qed.
Lemma parallel_run {X Y} (R:X->Y->Prop) v w : parallel R v w ->
  forall m s x j u, run v m s x j u -> exists y, R x y /\ run w m s y j u.
Proof.
  induction 1 as [|a b F|k q f g P IH]; intros m s x j u H; inversion H; subst.
  - exists b. split; [assumption|constructor].
  - match goal with V:run (f ?h) ?i ?t x j u |- _ =>
      destruct (IH h i t x j u V) as [y [L M]] end.
    exists y. split; [assumption|eapply branch_run; eassumption].
Qed.

Inductive read : control -> mark -> stack -> word -> control -> mark -> stack -> Prop :=
| finish c m s : read c m s [] c m s
| digit_run c m s z a j t w b k u :
    run (supply 40 (clear c) (digit z)) m s a j t ->
    read (grow (num c) a) j t w b k u -> read c m s (z::w) b k u.

Lemma as_run {c m s w b j t} :
  read c m s w b j t -> run (supply_word c w) m s b j t.
Proof. induction 1; cbn [supply_word]; [constructor|eapply merge_run; eauto]. Qed.
Lemma as_read {c m s w b j t} :
  run (supply_word c w) m s b j t -> read c m s w b j t.
Proof.
  revert c m s. induction w as [|z p IH]; intros c m s H; cbn [supply_word] in H.
  - inversion H; subst; constructor.
  - apply split_run in H as [a [k [u [F G]]]]. eapply digit_run; [exact F|apply IH; exact G].
Qed.
Lemma physical {c m s w b j t} :
  read c m s w b j t -> path c s w b t.
Proof.
  induction 1; [constructor|]. apply read_run in H as [E F].
  eapply letter; [exact E|exact F|assumption].
Qed.
Lemma read_raise {c m s w b j t} i :
  read c m s w b j t -> read (grow i c) m s w (grow i b) j t.
Proof.
  induction 1; [constructor|]. eapply digit_run; [exact H|].
  rewrite grow_add in IHread. exact IHread.
Qed.
Lemma read_append {c m s w b j t v d k u} :
  read c m s w b j t -> read (clear b) j t v d k u ->
  read c m s (w++v) (grow (num b) d) k u.
Proof.
  intro H. induction H; intro F.
  - pose proof (read_raise (num c) F) as K. rewrite clear_end in K. exact K.
  - eapply digit_run; eauto.
Qed.

Definition entered d i m s :=
  exists a n, aligned d i a /\ carries model a n /\ holds n s /\ watch n=m.
Lemma relates (o:outline id id) u a n :
  represents o=u -> carries o a n -> u (code a) (head a).
Proof. intros <- H. exact (profile o a n H). Qed.
Lemma projection : represents model=projects.
Proof. reflexivity. Qed.
Lemma bring d i m s e f :
  entered d i m s -> jump d e (height e) f -> In e (goals i) ->
  exists b j t r, read (base_control i) m s (given e) b j t /\
    In r (plans i e) /\ clear b=base_control r /\ entered f r j t.
Proof.
  intros [a [n [A [Y [H <-]]]]] E G.
  pose proof (relates model projects a n projection Y) as X.
  pose proof (safe_drive i d e f a A E G X) as K.
  destruct (follow_priced Credit.cell _ _ a n s _ (ask_once _) Y H K (priced_word _ _)
             (Nat.lt_succ_diag_r _)) as (v&l&t&b&V&L&[r [R [Q C]]]&T&_).
  exists b,(watch l),t,r. split; [exact (as_read T)|]. split; [exact R|]. split; [exact Q|].
  exists v,l. exact (conj C (conj V (conj L eq_refl))).
Qed.
End Wave.
Import Wave.

Module Beat.
Import Clamp.

Lemma pair_run {X} (v:Actor.tree X) m s x j t :
  run v m s x j t -> forall y, m=running y ->
  exists z, j=running z /\ In (x,z) (pair_choices v y).
Proof.
  induction 1 as [x m s|k q g h x m r j s t u K F P T IH]; intros y E; subst m.
  - exists y. split; [reflexivity|left; reflexivity].
  - destruct r as [i|w]; [contradiction|]. destruct (IH w eq_refl) as [z [J D]].
    exists z. split; [exact J|]. apply in_flat_map. exists (w,h). split; assumption.
Qed.
Lemma pair_read {c y s z w b j t} :
  read c (running y) s (z::w) b j t ->
  exists v x r, In (v,x) (joint_bit z (c,y)) /\ read v (running x) r w b j t.
Proof.
  intro H. inversion H as [|a m d k u l r p f i h V D]; subst.
  pose proof (supply_bound (clear c) 40 (num c) (digit z)) as L.
  rewrite clear_end in L.
  destruct (parallel_run _ _ _ L _ _ _ _ _ V) as [v [[-> _] P]].
  destruct (pair_run _ _ _ _ _ _ P y eq_refl) as [x [-> B]].
  eexists. exists x,r. split; [|exact D]. exact B.
Qed.
Definition called {X} (v:Actor.tree X) :=
  match v with send _ _ _=>true | _=>false end.
Lemma makes_call : forallb (fun c=>called (supply_word c unit)) fronts=true.
Proof. Helper.vm_check_eq. Qed.
Definition suspended m := match m with waiting i=>i|running _=>0 end.
Lemma wait_run {X} (v:Actor.tree X) m s x j t :
  run v m s x j t ->
  suspended j<=suspended m /\ (called v=true -> suspended j>0 -> suspended j<suspended m).
Proof.
  induction 1 as [x m s|k q g h x m r j s t u K F P T IH].
  - split; [lia|discriminate].
  - destruct m,r; cbn [pace suspended] in *; intuition lia.
Qed.
Local Opaque fronts child_step supply_word.
Lemma beat c m s b j t :
  In c fronts -> read c m s unit b j t -> proper j -> transition c m b j.
Proof.
  intros F Q P. destruct m as [d|y].
  - pose proof (proj2 (wait_run _ _ _ _ _ _ (as_run Q))
      (proj1 (forallb_forall _ _) makes_call c F)) as B.
    destruct j; [cbn [suspended proper transition] in *; lia|exact I].
  - destruct (pair_read Q) as [a [v [r [J R]]]].
    destruct (pair_read R) as [d [u [l [K S]]]].
    destruct (pair_read S) as [e [z [p [L T]]]].
    inversion T; subst. change (In (b,z) (joint c y)).
    apply in_flat_map. exists (d,u). split; [|exact L].
    apply in_flat_map. exists (a,v). split; assumption.
Qed.
End Beat.
Import Beat.

Module Lane.

Definition member i := existsb (Pos.eqb i).
Definition at_goal i e := existsb (event_eq e) (goals i).
Fixpoint rounds (w:events) (finish:list id) i :=
  match w with
  | [] => member i finish
  | e::p => if at_goal i e then forallb (rounds p finish) (plans i e) else false
  end.
Fixpoint slack n d :=
  match n with 0=>[d] | S k=>d::flat_map (slack k) (Witness.follow d ((0,3),0)) end.
Definition hop d e :=
  flat_map (fun t=>Witness.follow t (e,height e)) (slack 3 d).
Fixpoint flight (w:events) (finish:list id) d :=
  match w with
  | [] => member d finish
  | e::p => existsb (flight p finish) (hop d e)
  end.
Definition cursor x w :=
  key 12 (Project.lookup_id Project.roots (U.add x (U.lsl w 7))).
(* At the 118 boundary the next task passes to the live child.
   Close the set of such tasks under the alternating two pulses. *)
Definition source_end i := andb (source i) (stamp i =? 118).
Definition trip w l := fold_left (fun l e=>flat_map (fun i=>plans i e) l) w l.
Definition handoff i :=
  let c:=base_control i in
  if good c then trip (fee c) (filter big (items (relation i))) else [].
Definition init := flat_map handoff (filter source_end row_ids).
Definition uniq (l:list id) : list id :=PS.elements (compile_set l).
Definition round l :=
  let m:=uniq (trip (pc 2) l) in
  uniq (init ++ trip (pc 3) m ++ flat_map handoff m).
Definition two := Nat.iter 10 round init.
Definition three := uniq (trip (pc 2) two).
Definition red :=
  [cursor 48 273; cursor 99 15; cursor 47 353; cursor 48 561; cursor 99 11; cursor 99 9].
Definition blue := [cursor 43 353; cursor 98 15].
Lemma red_ok : forallb (flight (pc 2) blue) red=true.
Proof. Helper.vm_check_eq. Qed.
Lemma blue_ok : forallb (flight (pc 3) red) blue=true.
Proof. Helper.vm_check_eq. Qed.
Lemma two_ok : forallb (rounds (pc 2) three) two=true.
Proof. Helper.vm_check_eq. Qed.
Lemma three_ok : forallb (rounds (pc 3) two) three=true.
Proof. Helper.vm_check_eq. Qed.

Definition switches i :=
  orb (member i three) (source_end i).
Definition changes i :=
  let c:=base_control i in
  if andb (switches i) (good c) then
    let w:=fee c in
    andb (flight w red (origin i))
      (forallb (fun j=>if big j then rounds w two j else true) (items (relation i)))
  else true.
Lemma fees_ok : forallb changes row_ids=true.
Proof. Helper.vm_check_eq. Qed.
Definition home h := key 12 (number h).
Definition msg (z:bool) : event := if z then (0,1) else (0,0).
Definition step_ok i z :=
  match next (stamp i) z with
  | None=>true
  | Some j=>
    andb (at_goal i (msg z))
      (member (home j) (Witness.follow (home (stamp i)) (msg z,0)))
  end.
Definition all_sources i :=
  andb (if virtual i then existsb (equal (base_control i)) fronts else true)
    (if source i then andb (step_ok i true) (step_ok i false) else true).
Lemma source_ok : forallb all_sources row_ids=true.
Proof. Helper.vm_check_eq. Qed.
End Lane.
Import Lane.

Module Route.

Local Opaque goals plans source stamp values states home fronts row_ids relation origin virtual base_control.
Lemma mem_ok i l : member i l=true -> In i l.
Proof.
  intro H. apply existsb_exists in H as [j [J E]]. apply Pos.eqb_eq in E. subst; assumption.
Qed.
Lemma listed_ok {i e} : at_goal i e=true -> In e (goals i).
Proof.
  unfold at_goal. rewrite existsb_exists. intros [j [J E]]. apply eq_event in E. subst; exact J.
Qed.
Lemma identity {d i m s} : entered d i m s -> status i.
Proof. intros [a [n [[H _] _]]]; exact H. Qed.
Lemma monitor {d i m s} : entered d i m s -> proper m.
Proof. intros [a [n [_ [H [_ <-]]]]]; exact (proper_watch a n H). Qed.
Lemma correct i : status i -> In (base_control i) fronts.
Proof.
  intros [J E]. pose proof (proj1 (forallb_forall _ _) source_ok i J) as H.
  unfold all_sources in H. apply andb_true_iff in H as [X _]. rewrite E in X. apply membership; exact X.
Qed.
Lemma pause d i m s f :
  entered d i m s -> jump d (0,3) 0 f -> entered f i m s.
Proof.
  intros [a [n [[X [Y Z]] J]]] E. exists a,n. exact (conj (conj X (conj Y (silent Z E))) J).
Qed.
Lemma linger n d i m s f :
  entered d i m s -> In f (slack n d) -> entered f i m s.
Proof.
  revert d; induction n as [|n IH]; intros d A H; cbn [slack] in H.
  - destruct H as [<-|[]]. exact A.
  - destruct H as [<-|H]; [exact A|].
    rewrite in_flat_map in H. destruct H as [v [J V]].
    exact (IH v (pause d i m s v A (follow_ok J)) V).
Qed.

Inductive book : control -> mark -> stack -> events -> control -> mark -> stack -> Prop :=
| closed c m s : book c m s [] c m s
| opened c m s e a k r w d j t :
    read c m s (given e) a k r -> book (clear a) k r w d j t ->
    book c m s (e::w) d j t.
Fixpoint data w :=
  match w with []=>[] | e::r=> given e++data r end.
Lemma of_book {c m s w d j t} :
  clear c=c -> book c m s w d j t ->
  exists b, read c m s (data w) b j t /\ clear b=d.
Proof.
  intros C B. induction B as [c m s|c m s e a k r w d j t R V IH].
  - exists c; split; [constructor|exact C].
  - destruct (IH eq_refl) as [b [W D]]. exists (grow (num a) b).
    split; [exact (read_append R W)|exact D].
Qed.
Definition bounded (e:event) := andb (1<=?fst e) (snd e<=?2).
Lemma useful : forallb (fun x=>if good x then forallb bounded (fee x) else true) fronts=true.
Proof. vm_compute; reflexivity. Qed.
Lemma record_book P c m s w d j t :
  book c m s w d j t -> forallb bounded w=true -> reset_point P d t ->
  pieces P c s w.
Proof.
  induction 1 as [c m s|c m s [k q] a k' r w d j t R V IH]; intros H F.
  - apply terminal,F.
  - apply andb_true_iff in H as [B G]. apply andb_true_iff in B as [L K].
    apply Nat.leb_le in L,K. cbn [fst snd] in L,K.
    eapply part; [exact L|exact K| |apply IH; assumption].
    destruct k; [lia|]. exact (physical R).
Qed.

Theorem travel w cols targets d i m s :
  entered d i m s -> flight w cols d=true -> rounds w targets i=true ->
  exists f r j t, In f cols /\ In r targets /\
    book (base_control i) m s w (base_control r) j t /\ entered f r j t.
Proof.
  revert d i m s. induction w as [|e w IH]; intros d i m s H F T; cbn [flight rounds] in *.
  - exists d,i,m,s. split; [apply mem_ok; exact F|]. split; [apply mem_ok; exact T|].
    split; [constructor|exact H].
  - rewrite existsb_exists in F. destruct F as [v [G F]]. unfold hop in G. rewrite in_flat_map in G.
    destruct G as [u [A J]].
    destruct (at_goal i e) eqn:L; [|discriminate].
    destruct (bring u i m s e v (linger 3 d i m s u H A) (follow_ok J) (listed_ok L))
      as [b [k [r [x [R [I [U P]]]]]]].
    rewrite forallb_forall in T.
    destruct (IH v x k r P F (T x I)) as [f [z [j [t [Y [Z [B Q]]]]]]].
    exists f,z,j,t. split; [exact Y|]. split; [exact Z|]. split; [|exact Q].
    eapply opened; [exact R|]. rewrite U; exact B.
Qed.
End Route.
Import Route.

Module Start.

Definition top h c s m :=
  exists i, source i=true /\ stamp i=h /\ c=base_control i /\ entered (home h) i m s.
Definition R : permission := fun h c s=>exists m, top h c s m.
Definition root_id := key 13 0%uint63.
Definition boot_check i (a:point id id) :=
  andb (has directory i)
    (andb (virtual i)
      (andb (has (relation i) (code a))
        (andb (secure (origin i) (region a))
              (secure (home 1) (window i a))))).
Lemma boot i a : boot_check i a=true -> aligned (home 1) i a.
Proof.
  intro H. unfold boot_check in H.
  apply andb_true_iff in H as [I H]. apply andb_true_iff in H as [V H].
  apply andb_true_iff in H as [A H]. apply andb_true_iff in H as [B D].
  split; [exact (conj (has_list row_ids i I) V)|]. split.
  - split; [exact (included (relation i) (code a) A)|].
    exact (shelter (origin i) (region a) B).
  - exact (shelter (home 1) (window i a) D).
Qed.
Lemma ready : aligned (home 1) root_id Activate.seedO.
Proof. apply boot. vm_compute; reflexivity. Qed.
Theorem at_seed : seed R.
Proof.
  exists (watch one),root_id. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  exists Activate.seedO,one. split; [exact ready|]. split; [exact first_born|].
  split; [|reflexivity]. eapply Network.row; [apply seed_O|apply (Network.base g0 18)].
Qed.
Local Opaque source stamp goals row_ids home virtual plans origin.
Lemma clear2 c : clear (clear c)=clear c.
Proof. reflexivity. Qed.
Lemma uniform i : clear (base_control i)=base_control i.
Proof. unfold base_control; exact (clear2 (repr i)). Qed.
Local Opaque base_control.
Lemma top_clear {h c s m} : top h c s m -> clear c=c.
Proof. intros [i [_ [_ [-> _]]]]; apply uniform. Qed.
Lemma one_top {h c s m z g} :
  top h c s m -> next h z=Some g ->
  exists b j t, read c m s [z] b j t /\ top g (clear b) t j.
Proof.
  intros [i [A [<- [-> C]]]] E.
  destruct (identity C) as [I _].
  pose proof (proj1 (forallb_forall _ _) source_ok i I) as K.
  unfold all_sources in K. apply andb_true_iff in K as [_ K]. rewrite A in K.
  apply andb_true_iff in K as [K L].
  assert (V:step_ok i z=true) by (destruct z; assumption).
  unfold step_ok in V. rewrite E in V. apply andb_true_iff in V as [Y T].
  assert (F:height (msg z)=0) by (destruct z; reflexivity).
  assert (J:jump (home (stamp i)) (msg z) (height (msg z)) (home g)).
  { rewrite F. exact (follow_ok (mem_ok _ _ T)). }
  destruct (bring (home (stamp i)) i m s (msg z) (home g) C J (@listed_ok i (msg z) Y))
    as [b [j [t [r [P [D [X H]]]]]]].
  exists b,j,t. split.
  - replace [z] with (given (msg z)) by (destruct z; reflexivity). exact P.
  - exists r. destruct (@valid_plan i _ r D) as [_ G].
    unfold keeps in G. rewrite A in G.
    replace (snd (msg z)=?1) with z in G by (destruct z; reflexivity).
    rewrite E in G. apply andb_true_iff in G as [U M]. apply Nat.eqb_eq in M.
    exact (conj U (conj M (conj X H))).
Qed.
Lemma word_top {h c s m w g} :
  top h c s m -> consume h w=Some g ->
  exists b j t, read c m s w b j t /\ top g (clear b) t j.
Proof.
  revert h c s m. induction w as [|z w IH]; intros h c s m H E.
  - cbn [consume] in E. inversion E; subst. exists c,m,s. rewrite (top_clear H). split; [constructor|assumption].
  - cbn [consume] in E. destruct (next h z) as [k|] eqn:F; [|discriminate].
    destruct (one_top H F) as [b [j [t [P V]]]].
    destruct (IH _ _ _ _ V E) as [d [r [u [Q W]]]].
    exists (grow (num b) d),r,u. split; [exact (read_append P Q)|exact W].
Qed.
Lemma one_letter {c s z b t} :
  clear c=c -> path c s [z] b t ->
  eval (supply 40 c (digit z)) s b t /\ In b (variants c z).
Proof.
  intros F H. inversion H as [|i l k a v w d r E I P]; subst.
  inversion P; subst.
  assert (M:num c=0) by (rewrite <-F; reflexivity).
  rewrite M,grow_0. rewrite F in E. auto.
Qed.
Theorem lawful_root : lawful R.
Proof.
  intros h c s z g [m H] E. destruct (one_top H E) as [b [j [t [P V]]]].
  destruct (one_letter (top_clear H) (physical P)) as [B Q].
  exists b,t. split; [exact B|]. split; [exact Q|exists j; exact V].
Qed.
End Start.
Import Start.

Module Engine.

Definition current n := match n with 0=>116 | 1=>102 | _=>118 end.
Lemma next_current n : consume (current n) unit=Some (current (S n)).
Proof. destruct n as [|[|n]]; reflexivity. Qed.
Lemma alternate n : Nat.odd (S n)=negb (Nat.odd n).
Proof.
  induction n; [reflexivity|]. change (Nat.odd n=negb (Nat.odd (S n))).
  rewrite IHn,negb_involutive; reflexivity.
Qed.
Lemma odd_index n : Nat.odd (2*n+1)=true.
Proof.
  induction n; [reflexivity|]. replace (2*S n+1) with (S (S (2*n+1))) by lia.
  exact IHn.
Qed.
Definition lane ds iset c s m :=
  exists d i, In d ds /\ In i iset /\ c=base_control i /\ entered d i m s.
Definition P : system := fun n c s m =>
  top (current n) c s m \/ (if Nat.odd n then lane blue three c s m else lane red two c s m).
Local Opaque source stamp base_control goals row_ids home virtual plans origin fronts
             blue three red two.
Lemma begin_ok : begin R P.
Proof. intros c t [m H]. exists m; left; exact H. Qed.
Lemma holds_lane {ds iset c s m} : lane ds iset c s m -> In c fronts /\ proper m.
Proof.
  intros [d [i [_ [_ [-> H]]]]].
  exact (conj (correct i (@identity d i m s H)) (@monitor d i m s H)).
Qed.
Lemma present {n c s m} : P n c s m -> In c fronts /\ proper m.
Proof.
  intros [[i [_ [_ [-> H]]]]|H].
  - exact (conj (correct i (identity H)) (monitor H)).
  - destruct (Nat.odd n); exact (holds_lane H).
Qed.
Lemma lane_run ds iset dt it w c s m :
  data w=unit -> forallb (flight w dt) ds=true -> forallb (rounds w it) iset=true ->
  lane ds iset c s m ->
  exists b j u, read c m s unit b j u /\ lane dt it (clear b) u j.
Proof.
  intros U F A [d [i [D [I [-> H]]]]].
  destruct (travel w dt it d i m s H (proj1 (forallb_forall _ _) F d D)
            (proj1 (forallb_forall _ _) A i I)) as [f [r [j [u [X [Y [B E]]]]]]].
  destruct (of_book (uniform i) B) as [b [V W]].
  exists b,j,u. rewrite U in V. split; [exact V|].
  exists f,r. exact (conj X (conj Y (conj W E))).
Qed.
Lemma onward {n c s m} : P n c s m ->
  exists b j u, read c m s unit b j u /\ P (S n) (clear b) u j.
Proof.
  intros [T|T].
  - destruct (word_top T (next_current n)) as [b [j [u [V H]]]].
    exists b,j,u. exact (conj V (or_introl H)).
  - unfold P. rewrite alternate. destruct (Nat.odd n).
    + destruct (lane_run blue three red two (pc 3) c s m eq_refl blue_ok three_ok T)
        as [b [j [u [V H]]]]. exists b,j,u. exact (conj V (or_intror H)).
    + destruct (lane_run red two blue three (pc 2) c s m eq_refl red_ok two_ok T)
        as [b [j [u [V H]]]]. exists b,j,u. exact (conj V (or_intror H)).
Qed.
Theorem engine_ok : engine P.
Proof.
  intros n c s m H. destruct (present H) as [F M].
  destruct (onward H) as [b [j [u [V W]]]].
  split; [exact F|]. split; [exact M|]. exists b,u,j.
  exact (conj (physical V) (conj
         (beat c m s b j u F V (proj2 (present W))) W)).
Qed.
Lemma retiring {n c t y} :
  1000<=n -> P (2*n+1) c t (running y) ->
  exists d i, switches i=true /\ c=base_control i /\ entered d i (running y) t.
Proof.
  intros N [[i [S [G [C H]]]]|L].
  - exists (home (current (2*n+1))),i. split; [|exact (conj C H)].
    unfold switches, source_end. apply orb_true_iff; right. rewrite S,G.
    replace (2*n+1) with (Datatypes.S (Datatypes.S (2*n-1))) by lia. reflexivity.
  - rewrite odd_index in L. destruct L as [d [i [_ [I [C H]]]]].
    exists d,i. split; [|exact (conj C H)].
    unfold switches. apply orb_true_iff; left. unfold member. apply existsb_exists.
    exists i. exact (conj I (Pos.eqb_refl i)).
Qed.
End Engine.
Import Engine.

Local Opaque goals row_ids home plans origin fronts blue three red two
             relation meta_at machine_at nonce.
Lemma not_source j : ordinary j=true -> source j=false.
Proof.
  unfold ordinary,source. destruct (role (meta_at j)) as [|[|[|[|[|[|[|[|r]]]]]]]];
    intros; try discriminate; reflexivity.
Qed.
Local Opaque source ordinary.
Lemma high_projection {i c x} : depicts i c x -> 8<=num c ->
  big i=true /\ clear c=base_control i /\ x=plane i.
Proof.
  intros A L. destruct (saturated A ltac:(lia)) as [D [T ->]].
  destruct A as [_ [U _]].
  split; [unfold big; rewrite U,D; reflexivity|].
  split; [exact T|]. unfold plane. now rewrite (not_source i U).
Qed.
Local Opaque big base_control plane.
Lemma transfer {i a c l} :
  seat i a -> carries model a (live c l) -> 8<=num c ->
  exists j b, Direct.adjacent i j /\ big j=true /\ clear c=base_control j /\
    aligned (origin i) j b /\ carries model b l.
Proof.
  intros S H L. inversion H as [|j u z b n A X J Y B G]; subst.
  change (depicts j c z) in A.
  destruct (high_projection A L) as [D [E F]]. subst z.
  exists j,b. destruct S as [K T].
  split; [exact K|]. split; [exact D|]. split; [exact E|].
  split; [|exact G]. split.
  - split; [exact (proj1 A)|]. unfold virtual; rewrite D; apply orb_true_r.
  - split; [exact (conj J B)|exact T].
Qed.
Lemma pay i j m t :
  status i -> switches i=true -> good (base_control i)=true ->
  Direct.adjacent i j -> big j=true -> entered (origin i) j m t ->
  pieces P (base_control j) t (fee (base_control i)).
Proof.
  intros I S G A D E.
  pose proof (proj1 (forallb_forall _ _) fees_ok i (proj1 I)) as H.
  unfold changes in H. rewrite S,G in H. cbn [andb] in H.
  apply andb_true_iff in H as [F R]. rewrite forallb_forall in R.
  specialize (R j A). rewrite D in R.
  destruct (travel (fee (base_control i)) red two (origin i) j m t E F R)
    as [f [r [v [s [K [L [B T]]]]]]].
  pose proof (proj1 (forallb_forall _ _) useful (base_control i) (correct i I)) as W.
  cbv beta iota zeta in W. rewrite G in W.
  refine (record_book P _ _ _ _ _ _ _ B W _).
  exists v. right. change (lane red two (base_control r) s v).
  exists f,r. exact (conj K (conj L (conj eq_refl T))).
Qed.
Theorem promotion_ok : promotion P.
Proof.
  intros n x t y N H G M.
  destruct (retiring N H) as [d [i [S [-> E]]]].
  destruct E as [a [[p|c l] [[I [A T]] [C [Y Q]]]]]; [discriminate|].
  inversion Q; subst y.
  assert (L:8<=num c) by (cbn [clip num setnum] in M; lia).
  inversion Y as [|u k v s r V U]; subst.
  exists v,s,c,r. split; [reflexivity|]. split; [exact V|]. split; [exact L|].
  destruct (transfer A C L) as [j [b [J [D [F [X Z]]]]]].
  rewrite F. refine (pay i j (watch l) r I S G J D _).
  exists b,l. exact (conj X (conj Z (conj U eq_refl))).
Qed.
Theorem nonhalt : ~halts tm c0.
Proof.
  exact (Goal.reduction R P at_seed lawful_root begin_ok engine_ok promotion_ok).
Qed.
End TM164.
Print Assumptions TM164.nonhalt.
