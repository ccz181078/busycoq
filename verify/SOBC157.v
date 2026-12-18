(* Three shift-overflow bouncer-counters. Based on the proof by sennemmi
   (busycoq PR #157, https://github.com/sennemmi/bb6-three-lean-proofs). *)
From BusyCoq Require Import Individual62.
From Coq Require Import String List Bool PeanoNat Lia ZifyNat.
Import ListNotations.

Module TM59.
Definition tm := Eval compute in (TM_from_str "1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD").
Arguments tm _ : simpl never.
Local Notation "c -->* d" := (c -[ tm ]->* d) (at level 40).
Local Notation "c -->+ d" := (c -[ tm ]->+ d) (at level 40).
Local Notation W := (list bool).
Local Notation z := false.
Local Notation i := true.

(* Read each bit b on the right as b11, followed by a final 1.
   The left side is an arbitrary stream. P l b saves the bit b. *)
Definition digit (b : bool) := if b then 1 else 0.
Fixpoint tapeR (w : W) : side :=
  match w with
  | [] => 1 >> 0inf
  | b::v => digit b >> 1 >> 1 >> tapeR v
  end.

Definition top (l:side) w := l {{C}}> tapeR w.
Definition back (l:side) w := l <{{D}} tapeR w.
Definition pop (l:side) w := l <{{E}} (1 >> tapeR w).
Definition ret (l:side) w := pop (l << 1) w.
Definition U (l : side) := l << 1 << 0.
Definition J (l : side) := l << 1 << 1 << 0.
Definition L l b := U l << digit b << 0.
Definition P l b := U (L l b).
Definition arm0 (l:side) w := U l <{{F}} (1 >> 1 >> tapeR (z::w)).
Open Scope nat_scope.

Local Ltac run := cbn [top back ret pop arm0 P L J U digit tapeR]; execute.
Lemma scan0 l w : top l (z::w) -->* back l (i::w).
Proof. run. Qed.
Lemma scan1 l b w : top l (i::b::w) -->* top (P l b) w.
Proof. destruct b; run. Qed.
Lemma unstack l b w : back (P l b) w -->* back l (z::negb b::w).
Proof. destruct b; run. Qed.
Lemma turn l w : back (U l) w -->* ret l w.
Proof. run. Qed.

Lemma bounce w : back 0inf w -->* top 0inf (i::w).
Proof. run. Qed.

(* A saved 0 or 1 on the stack; these rules include the whole reversal. *)
Lemma pad l b w : ret (P l b) (z::w) -->* ret l (z::negb b::negb b::w).
Proof. destruct b; run. Qed.

Lemma leave l b w : ret (L l b) w -->* back l (z::negb b::w).
Proof. destruct b; run. Qed.
Lemma blank w : ret 0inf w -->* top 0inf (z::w).
Proof. run. Qed.

(* num u n b : after n carries the right word is I b. *)
Definition eps (j : bool) := if j then 0 else 1.
Definition head := List.hd z.
Fixpoint I (b : W) : W :=
  match b with [] => [i] | j::s => i::j::I s end.
Inductive num : W -> nat -> W -> Prop :=
| unit j : num [j] (eps j) []
| short j : num [j;z] (4+eps j) [i]
| long j : num [j;i] (12+eps j) [i;i]
| pair j k {u n b} : num u n b ->
    num (j::k::u) (n*2+eps j) (Bool.eqb k (head u)::b).

Lemma total j u : exists n b, num (j::u) n b.
Proof.
  revert j u. fix IH 2. intros j [|k [|a s]].
  - eexists _,_. apply unit.
  - destruct k; eexists _,_; constructor.
  - destruct (IH a s) as (n&b&H). eexists _,_. apply pair;exact H.
Qed.
Lemma parity {u n b} : num u n b -> eps (head u) = n mod 2.
Proof. destruct 1; destruct j; cbn [head List.hd eps]; lia. Qed.
Lemma done {u n b} : num u n b -> n=0 -> u=I b.
Proof.
  induction 1; destruct j; cbn [eps]; intros; try lia; auto.
  rewrite IHnum by lia. destruct k,b; reflexivity.
Qed.

Definition carry u v := forall l j,
  top (P l j) u -->* back l (z::negb j::v).
Lemma low w : carry (z::w) (i::w).
Proof. intros l j. follow scan0. apply unstack. Qed.

Lemma dec {u n b} : num u n b -> 0<n ->
  exists v, num v (n-1) b /\ carry u v.
Proof.
  induction 1; destruct j; cbn [eps]; intros Hn; try lia;
    try solve [eexists; split; [|apply low]; constructor].
  - exists [z;z;z]. split; [exact (pair z z (unit z))|].
    intros l [|]; run.
  - exists [z;z;z;z]. split; [exact (pair z z (short z))|].
    intros l [|]; run.
  - destruct (IHnum ltac:(lia)) as (v&Hv&Hc).
    exists (z::negb k::v). split.
    + replace (n*2+0-1) with ((n-1)*2+eps z) by (unfold eps; lia).
      replace (Bool.eqb k (head u)) with (Bool.eqb (negb k) (head v)).
      * now constructor.
      * pose proof (parity H). pose proof (parity Hv).
        destruct (head u),(head v),k; cbn [eps] in *; try lia; reflexivity.
    + intros l j. follow scan1. follow Hc. apply unstack.
  - exists (i::k::u). split; [|apply low].
    replace (n*2+1-1) with (n*2+eps i) by (unfold eps; lia). now constructor.
Qed.

(* A block consumes its terminal 1 first. The cost of crossing a run
   of r zeros is r, before rescaling by 2^(r+1). *)
Definition N (s:W) := 2^length s.
Definition Zr r (s:W) := repeat z r ++ s.
Definition last1 (b:W) := exists p, b=p++[i].
Definition bit r := Nat.eqb (r mod 2) 0.
Inductive Block : W -> nat -> W -> Prop :=
| nilB : Block [] 6 [i]
| runB r {c h b} : Block c h b -> r<h ->
    Block (Zr r (i::c)) (2^S r*(h-r)) (Zr r (bit r::b)).
Fixpoint aligned (b:W) p : Prop :=
  match b with [] => True | i::c => p=0 /\ aligned c 0 | z::c => aligned c (1-p) end.
Definition EvenRuns b := aligned b 0.
Lemma snocZ r b : Zr (S r) b=Zr r (z::b).
Proof. unfold Zr. now rewrite <-Nat.add_1_r,repeat_app,<-app_assoc. Qed.
Lemma evenZ r b : EvenRuns (Zr r b)=aligned b (r mod 2).
Proof.
  revert b; induction r; intro b; [reflexivity|].
  rewrite snocZ,IHr. cbn [aligned]. f_equal. lia.
Qed.
Lemma sizeZ r b : N (Zr r b) = 2^r * N b.
Proof. unfold N,Zr. rewrite length_app,repeat_length,Nat.pow_add_r. reflexivity. Qed.
Lemma sizeC j b : N (j::b)=2*N b.
Proof. reflexivity. Qed.
Lemma appZ r b c : Zr r b ++ c = Zr r (b++c).
Proof. unfold Zr. now rewrite app_assoc. Qed.

Lemma lastZ r j b : last1 b -> last1 (Zr r (j::b)).
Proof. intros [p ->]. exists (Zr r (j::p)). now rewrite appZ. Qed.
Lemma readR r c : EvenRuns (Zr r (i::c)) -> EvenRuns c /\ r mod 2=0.
Proof. rewrite evenZ; unfold EvenRuns; cbn [aligned]; tauto. Qed.

(* Half the threshold, with r zeros pending. A run beyond capacity
   gives zero; no case split on the existence of Block is needed in Fit. *)
Fixpoint half (b:W) r := match b with
  | [] => 3 | i::c => 2*half c 0-r | z::c => 2*half c (S r)
  end.
Definition height b := 2*half b 0.
Lemma valueZ r b : height (Zr r b)=2^S r * half b r.
Proof.
  revert b; induction r; intro b; [reflexivity|].
  rewrite snocZ,IHr,(Nat.pow_succ_r' 2 (S r)). cbn [half]. nia.
Qed.
Lemma valueB {b h y} : Block b h y -> height b=h.
Proof.
  induction 1; [reflexivity|]. rewrite valueZ,<-IHBlock. reflexivity.
Qed.
Lemma max_height b : height b<=6*N b.
Proof.
  enough (forall r, half b r<=3*N b) by (unfold height; specialize (H 0); lia).
  induction b as [|[|] b]; intro r; cbn [half]; [change (N []) with 1;lia| |];
    rewrite sizeC; [specialize (IHb 0)|specialize (IHb (S r))];lia.
Qed.
Lemma bounds {b h y} : Block b h y -> 4<=h /\ h mod 2=0.
Proof.
  destruct 1; [lia|]. rewrite Nat.pow_succ_r',<-Nat.mul_assoc.
  destruct r.
  - change (2^0) with 1. pose proof (valueB H). unfold height in *; lia.
  - rewrite Nat.pow_succ_r'. assert (0<2^r) by lia. split; [nia|lia].
Qed.
Lemma shape {b h y} : Block b h y -> last1 y /\ EvenRuns y /\ N y=2*N b.
Proof.
  induction 1 as [|r c h b H (A&B&C) G].
  - split; [now exists ([]:W)|split; [split;[reflexivity|constructor]|reflexivity]].
  - split; [now apply lastZ|]. split.
    + rewrite evenZ. unfold bit. destruct (Nat.eqb_spec (r mod 2) 0); cbn [aligned].
      * auto.
      * replace (1-r mod 2) with 0 by lia. exact B.
    + rewrite !sizeZ,!sizeC,C. nia.
Qed.

Lemma stable {b h y} : Block b h y -> EvenRuns b ->
  Block y (h+6*N b) (y++[i]).
Proof.
  induction 1; intros Hs.
  - exact (runB 0 nilB ltac:(lia)).
  - apply readR in Hs as [K0 Hr].
    rewrite appZ,sizeZ,sizeC. unfold bit; rewrite Hr. change (Nat.eqb 0 0) with i.
    replace (2^S r*(h-r)+6*(2^r*(2*N c))) with (2^S r*(h+6*N c-r))
      by (rewrite Nat.pow_succ_r'; nia).
    specialize (IHBlock K0). pose proof (runB r IHBlock ltac:(lia)) as F.
    unfold bit in F. now rewrite Hr in F.
Qed.

(* A second exhaustion leaves at least four saved zeros. *)
Lemma gap {b h y} : Block b h y -> height y<=h -> height y+4<=h.
Proof.
  induction 1; [change (height [i]) with 12;lia|].
  rewrite valueZ. destruct r.
  - change (2^1) with 2. change (half (bit 0::b) 0) with (height b-0);lia.
  - assert (4<=2^S (S r)) by (rewrite !Nat.pow_succ_r';assert (0<2^r) by lia;lia).
    intro E. apply Nat.mul_le_mono_pos_l in E; [|lia].
    unfold bit in *. destruct (Nat.eqb_spec (S r mod 2) 0).
    + change (half (i::b) (S r)) with (height b-S r) in *. nia.
    + destruct (bounds H) as [_ K].
      change (half (z::b) (S r)) with (2*half b (S(S r))) in *.
      assert (2*half b (S(S r)) < h-S r) by lia. nia.
Qed.

(* X 0inf n b is safe when the counter ends in 1 and the unspent
   height is strictly below four times its binary scale. *)
Definition Fit b n := last1 b /\ height b<n+4*N b.
Lemma extend b n j a : Fit b n -> 2*n<=a+1 -> Fit (j::b) a.
Proof.
  intros [[p ->] H] G. split; [now exists (j::p)|]. rewrite sizeC.
  assert (forall b r, half b (S r)<=half b r).
  { induction b as [|[|] b]; intro r; cbn [half]; auto;try lia. specialize (IHb (S r));lia. }
  unfold height in *. specialize (H0 (p++[i]) 0). destruct j; cbn [half]; lia.
Qed.

(* The two alternating runs to either side of the head. *)
Fixpoint alt j n (w:W) := match n with 0 => w | S k => j::negb j::alt j k w end.
Local Notation up := (alt i).
Local Notation dn := (alt z).
Lemma lenAlt j n w : length (alt j n w)=2*n+length w.
Proof. induction n; cbn [alt length]; lia. Qed.
Fixpoint stack l (b:W) := match b with [] => l | j::v => stack (P l j) v end.
Definition X l a b := top l (up a (i::i::I b)).
Definition arm l n w := arm0 l (up (n-1) (z::w)).
Lemma stack_app l s b : stack l (s++b) = stack (stack l s) b.
Proof. revert l; induction s; cbn; auto. Qed.
Lemma stackZ l r b : stack l (Zr r b) = stack (stack l (Zr r [])) b.
Proof. unfold Zr; now rewrite app_nil_r,stack_app. Qed.
Lemma ds0 n w : dn n (z::w) = z::up n w.
Proof. induction n; cbn [alt negb]; congruence. Qed.
Lemma ds1 n w : i::dn n w = up n (i::w).
Proof. induction n; cbn [alt negb]; congruence. Qed.
Lemma plus1 n w : up n (i::z::w) = up (S n) w.
Proof. induction n; cbn [alt negb] in *; congruence. Qed.

Lemma traverse l b : top l (I b) -->+ pop (stack l b) [z].
Proof.
  revert l. induction b; intro l.
  - cbn [I stack top pop tapeR digit]. start_progress.
  - cbn [I stack]. eapply evstep_progress_trans; [apply scan1|]. apply IHb.
Qed.
Lemma pushX l n b : X l n b -->+ pop (stack l (Zr n (i::b))) [z].
Proof.
  unfold X. replace (up n (i::i::I b)) with (I (Zr n (i::b))); [apply traverse|].
  unfold Zr. induction n; cbn [alt negb repeat app I]; congruence.
Qed.
Lemma rise l n w : top l (up n (z::w)) -->* back l (dn n (i::w)).
Proof.
  revert l. induction n; intro l; [apply scan0|].
  cbn [alt negb]. follow scan1. follow IHn. apply unstack.
Qed.
Lemma raise l n {v w} : carry v w ->
  top l (up n (i::i::v)) -->* back l (z::up n (z::w)).
Proof.
  intros H. revert l. induction n; intro l; cbn [alt negb]; follow scan1.
  - apply H.
  - follow IHn. apply unstack.
Qed.
Lemma again n w : top 0inf (up n (z::w)) -->* top 0inf (up n (i::i::w)).
Proof. follow rise. rewrite <-ds1. apply bounce. Qed.
Lemma finish_num u n b a : num u n b ->
  top 0inf (up a (i::i::u)) -->* X 0inf (a+n) b.
Proof.
  revert a u. induction n; intros a u H.
  - rewrite (done H eq_refl),Nat.add_0_r. apply evstep_refl.
  - destruct (dec H ltac:(lia)) as (v&Hv&Hc).
    follow (raise 0inf a Hc). follow bounce.
    rewrite Nat.add_succ_r. follow (again (S a)). apply IHn.
    replace (S n-1) with n in Hv by lia. exact Hv.
Qed.

(* P l j and L l 1 both end in U. Only L l 0 has a different turn. *)
Local Ltac sweep n w t :=
  destruct n as [|n]; intro; [lia|]; unfold arm; replace (S n-1) with n by lia;
  mid (top t (up (S n) (z::w))); [run|];
  follow (rise t (S n) w); rewrite <-ds1; run.
Lemma armU l n w : 1<=n ->
  arm (U l) n w -->* top l (up n (i::i::w)).
Proof. sweep n w (J l). Qed.
Lemma armL l n w : 1<=n ->
  arm (L l z) n w -->* ret l (up n (i::i::w)).
Proof. sweep n w (U l << 0 << 1 << 0)%sym. Qed.

(* A run of alternating pairs scales both orientations of the counter. *)
Lemma scale j r u n b : num u (n-eps j) b -> 0<n ->
  num (alt j r (j::j::u)) (2^S r*n-eps j) (Zr r (Bool.eqb j (head u)::b)).
Proof.
  intros H G. induction r.
  - replace (2^1*n-eps j) with ((n-eps j)*2+eps j)
      by (change (2^1) with 2; destruct j; cbn [eps]; lia).
    exact (pair j j H).
  - pose proof (pair j (negb j) IHr) as D.
    assert (Bool.eqb (negb j) (head (alt j r (j::j::u)))=z) as E by (destruct r,j; auto).
    rewrite E in D. rewrite (Nat.pow_succ_r' 2 (S r)).
    replace (2*2^S r*n-eps j) with ((2^S r*n-eps j)*2+eps j)
      by (destruct j; cbn [eps]; nia). exact D.
Qed.

(* Read j 0^r from the right. Only the last bit decides whether to
   fold the counter back into a block or start another sweep. *)
Lemma pop_run l j r {u n b} : num u n b -> r<=n ->
  exists w, num w (n-r) b /\ pop (stack l (j::Zr r [])) (z::u) -->*
    (if j then pop l (z::dn r (z::z::w)) else arm l (S r) w).
Proof.
  intros H. revert l j. induction r; intros l j G.
  - exists u. rewrite Nat.sub_0_r. split; auto.
    destruct j; cbv [stack Zr repeat app alt arm Nat.sub]; run.
  - destruct (IHr (P l j) z ltac:(lia)) as (v&V&F).
    destruct (dec V ltac:(lia)) as (w&D&T).
    exists w. split; [now replace (n-S r) with (n-r-1) by lia|].
    follow F. follow (armU (L l j) (S r) v ltac:(lia)).
    follow (raise (L l j) (S r) T).
    destruct j; [rewrite ds0|unfold arm; replace (S (S r)-1) with (S r) by lia]; run.
Qed.
Lemma evalB {b h y} : Block b h y -> forall l,
  exists u, num u (h-1) y /\ pop (stack l (i::b)) [z] -->* pop l (z::u).
Proof.
  induction 1; intro l.
  - exists [z;z]. split; [apply short|cbn [stack alt]; run].
  - destruct (IHBlock (stack (P l i) (Zr r []))) as (u&Hu&F).
    destruct (bounds H) as [_ E].
    destruct (pop_run l i r Hu ltac:(lia)) as (w&D&T).
    replace (h-1-r) with (h-r-1) in D by lia.
    pose proof (scale z r _ (h-r) _ D ltac:(lia)) as V.
    replace (Bool.eqb z (head w)) with (bit r) in V.
    + eexists. split; [exact V|]. cbn [stack]. rewrite stackZ. follow F. exact T.
    + pose proof (parity D). unfold bit. destruct (head w), (Nat.eqb_spec (r mod 2) 0);
        cbn [eps] in *; try lia; reflexivity.
Qed.

Lemma evalA l a {b h y} : Block b h y -> 1<=a -> a<=h ->
  exists u, num u (h-a) y /\ pop (stack l (Zr a (i::b))) [z] -->* arm l a u.
Proof.
  destruct a as [|r]; intros H G T; [lia|].
  destruct (evalB H (stack l (Zr (S r) []))) as (v&Hv&F).
  destruct (pop_run l z r Hv ltac:(lia)) as (u&Hu&D).
  exists u. split; [now replace (h-S r) with (h-1-r) by lia|].
  rewrite stackZ. follow F. exact D.
Qed.

(* Ready is a sufficient condition on the right word alone;
   finish_num takes any such word to a new invariant configuration. *)
Definition Ready u := exists n b, num u n b /\ 0<n /\ Fit b n.
Definition Target x := exists a b, x -->* X 0inf a b /\ 0<a /\ Fit b a.
Lemma via x y : x -->* y -> Target y -> Target x.
Proof. intros F (a&b&G&H). exists a,b. split; auto. follow F. exact G. Qed.
Local Ltac go H := eapply via; [apply H|].

Lemma parity_bound {u n b} : num u n b ->
  length u mod 2=0 -> last1 b /\ 2*N b+eps (head u)<=n.
Proof.
  induction 1; cbn [length]; intro E; try discriminate.
  - split; [now exists ([]:W)|]. change (N [i]) with 2. cbn [head List.hd]. lia.
  - split; [now exists [i]|]. change (N [i;i]) with 4. cbn [head List.hd]. lia.
  - destruct (IHnum ltac:(lia)) as ([p ->]&G). rewrite sizeC. split.
    + exists (Bool.eqb k (head u)::p); reflexivity.
    + cbn [head List.hd]. lia.
Qed.
Lemma odd_len {u n b} : num u n b -> n<2*N b -> length u mod 2=1.
Proof.
  intros H G. destruct (Nat.eq_dec (length u mod 2) 0) as [K0|]; [|lia].
  apply parity_bound in H; lia.
Qed.
Lemma ready a u : Ready u -> Target (top 0inf (up a (i::i::u))).
Proof.
  intros (n&b&H&G&D). exists (a+n),b. split; [now apply finish_num|].
  destruct D as [F D]. split; [lia|]. split; auto; lia.
Qed.

Lemma even_end a j u : length (j::u) mod 2=0 -> (0<a \/ j=z) ->
  Target (top 0inf (up a (i::i::j::u))).
Proof.
  intros F G. destruct (total j u) as (n&b&H).
  destruct (parity_bound H F) as [D J0].
  cbn [head List.hd] in J0.
  assert (2*N b<a+n) by (destruct j; cbn [eps] in J0; intuition (discriminate || lia)).
  exists (a+n),b. split; [now apply finish_num|]. split; [lia|].
  split; auto. pose proof (max_height b); lia.
Qed.
Lemma ret_ready u : Ready u -> Target (ret 0inf u).
Proof. intro H. go blank. go (again 0). now apply (ready 0). Qed.

Lemma pair_ready j k u : Ready u -> Ready (j::k::u).
Proof.
  intros (n&b&H&G&D). eexists _,_. split; [apply pair; exact H|].
  split; [lia|]. eapply extend; eauto; lia.
Qed.
Lemma pad_ready u j : Ready (z::u) -> Ready (z::j::j::u).
Proof.
  intros (n&b&H&G&D).
  assert (num (j::u) (n-1+eps j) b).
  { inversion H; subst; cbn [eps]; rewrite ?Nat.add_sub; constructor; auto. }
  eexists _,_. split; [apply pair; eassumption|].
  split; [cbn [eps];lia|]. eapply extend; [exact D|cbn [eps];lia].
Qed.

Definition Good (p:Prop) u := Ready u /\ (p -> length u mod 2=1).

Lemma outlet {b g y h} j m u : Block b g y -> EvenRuns b -> h<g -> h<=m ->
  h mod 2=0 -> num u (g-h-eps j) y ->
  Good (g-h<2*N y) (alt j m (j::j::u)).
Proof.
  intros H G A B E D. destruct (shape H) as (L1&_&S0).
  assert (head u=j).
  { destruct (bounds H) as [_ F]. pose proof (parity D).
    destruct (head u),j; cbn [eps] in *; auto; lia. }
  pose proof (scale j m _ (g-h) _ D ltac:(lia)) as V.
  rewrite H0,Bool.eqb_reflx in V. split.
  2: { intro J0. rewrite lenAlt. cbn [length]. pose proof (odd_len D ltac:(lia)); lia. }
  assert (eps j<=1) by (destruct j;auto).
  eexists _,_. split; [exact V|]. rewrite Nat.pow_succ_r'.
  split; [nia|]. split; [now apply lastZ|].
  rewrite valueZ,sizeZ,sizeC,S0,Nat.pow_succ_r'.
  change (half (i::y) m) with (height y-m). rewrite (valueB (stable H G)).
  assert (0<N b) by (unfold N;lia). nia.
Qed.

Definition Return l x (p:Prop) k := exists w,
  x -->* ret l w /\ Good p w /\ (2<=k -> head w=z).

Lemma pads l s x w p : x -->* ret (stack l s) (z::w) -> Good p (z::w) ->
  forall k, Return l x p k.
Proof.
  revert w. induction s using rev_ind; intros w F [R O] k.
  - exists (z::w); unfold Good; auto.
  - rewrite stack_app in F. cbn [stack] in F. eapply IHs.
    + follow F. apply pad.
    + split; [now apply pad_ready|]. intro T. specialize (O T); cbn [length] in *; lia.
Qed.


Lemma push_ret l n {v d} : carry v d ->
  top (U l) (up n (i::i::v)) -->* ret l (z::up n (z::d)).
Proof. intro H. follow (raise (U l) n H). apply turn. Qed.

(* Set aside the initial 1 or 4 stack cells that the caller needs
   for the return. The rest is evaluated from the right. *)
Definition Parsed b := forall r,
  (exists h y, Block b h y /\ r<h) \/
  exists p c h y, Zr r (i::b)=p++Zr h (i::c) /\ Block c h y /\ (EvenRuns b -> EvenRuns c).

Lemma complete {b h y} : Block b h y -> Parsed b.
Proof.
  intros H r. destruct (Compare_dec.lt_dec r h); [left; eauto|].
  right. exists (Zr (r-h) []),b,h,y. split; auto.
  unfold Zr. rewrite app_nil_r,app_assoc,<-repeat_app,Nat.sub_add by lia. auto.
Qed.
Lemma prepend r c : Parsed c -> Parsed (Zr r (i::c)).
Proof.
  intro H. destruct (H r) as [(h&y&G&A)|(p&s&h&y&F&G&D)].
  - eapply complete. now apply (runB _ G).
  - intro k. right. exists (Zr k (i::p)),s,h,y. rewrite appZ.
    split; [now rewrite F|]. split; auto. intro B. apply readR in B as [B _]. auto.
Qed.
Lemma splitB b : last1 b -> Parsed b.
Proof.
  intros [w ->]. change (Parsed (Zr 0 (w++[i]))). generalize 0 as r.
  induction w as [|[|] w IH]; intro r.
  - apply prepend. exact (complete nilB).
  - apply prepend. exact (IH 0).
  - specialize (IH (S r)). now rewrite snocZ in IH.
Qed.

(* Below the next threshold a carry can still be performed.
   Only the last two saved bits can affect the kind of return. *)
Lemma upper l s {b g y} h : Block b g y -> EvenRuns b -> 1<=h -> h<g ->
  h mod 2=0 -> s<>[] ->
  Return l (arm (stack l s) h (I b)) (g-h<2*N y) (length s).
Proof.
  intros H G A B E Q0.
  induction s as [|j p _] using rev_ind; [contradiction|].
  rewrite stack_app. cbn [stack].
  destruct (evalA (L (stack l p) j) h H A ltac:(lia)) as (v&D&V).
  assert (M:arm (P (stack l p) j) h (I b) -->* arm (L (stack l p) j) h v).
  { follow (armU (L (stack l p) j) h (I b) A).
    eapply evstep_trans; [apply progress_evstep,pushX|exact V]. }
  destruct (dec D ltac:(lia)) as (d&Hn&C0).
  assert (O: forall m, h<=m -> Good (g-h<2*N y) (z::up m (z::d))).
  { intros m T. rewrite <-ds0. exact (outlet z m d H G B T E Hn). }
  rewrite <- (Nat.sub_0_r (g-h)) in D.
  pose proof (outlet i h v H G B (le_n _) E D) as Mv.
  destruct j.
  - eapply (pads l p _ (up h (z::d))); [|now apply O].
    follow M. follow (armU (U (stack l p)) h v A). now apply push_ret.
  - induction p as [|k q _] using rev_ind.
    + exists (up h (i::i::v)). split; [follow M;now apply armL|].
      split; [exact Mv|cbn [app length];intro;exfalso;lia].
    + rewrite stack_app in M |- *. cbn [stack] in M |- *.
      destruct k.
      * eapply (pads l q _ (z::up h (i::i::v))).
        -- follow M. follow (armL (P (stack l q) i) h v A). run.
        -- destruct Mv as [R J0]. split; [now apply pair_ready|].
           intro Y. specialize (J0 Y). cbn [length]; lia.
      * eapply (pads l q _ (up (S h) (z::d))); [|apply O;lia].
        follow M. follow (armL (P (stack l q) z) h v A).
        mid (top (U (stack l q)) (up (S h) (i::i::v))); [run|].
        apply (push_ret _ (S h) C0).
Qed.

(* While unstacking, a saved 0 extends the alternating prefix, and
   a saved 1 ends it and returns to a Ready word. *)
Lemma fromD s j w : Ready w ->
  (forall n, Target (top 0inf (up n (i::w)))) ->
  Target (ret (L (stack 0inf s) j) w).
Proof.
  revert j w. induction s using rev_ind; intros j w R H; go leave.
  - go bounce. destruct j; [go (again 1);now apply ready|apply (H 1)].
  - rewrite stack_app. cbn [stack]. go turn. apply IHs.
    + now apply pair_ready.
    + intro n. rewrite plus1. destruct j; [go (again (S n));now apply ready|apply H].
Qed.
Lemma full {a b h y} : Fit b a -> Block b h y -> 0<a -> a<=h ->
  Target (pop (stack 0inf (Zr a (i::b))) [z]).
Proof.
  intros [_ F] H A B. rewrite (valueB H) in F.
  destruct (evalA 0inf _ H A B) as (u&D&G).
  destruct (shape H) as (_&_&E).
  pose proof (odd_len D ltac:(lia)).
  destruct a; [lia|]. go G. unfold arm. replace (S a-1) with a by lia.
  eapply via with (y:=top (U 0inf) (up (S a) (z::u))); [run|].
  go (rise (U 0inf) (S a) u). go turn. go blank. go (again 0).
  apply (even_end 0 z (i::dn a (i::u))); [|auto].
  cbn [length]. rewrite lenAlt; cbn [length]; lia.
Qed.
Lemma critical l {b h y} : Block b h y ->
  pop (stack l (Zr h (i::b))) [z] -->* arm l h (I y).
Proof.
  intro H. destruct (bounds H) as (A&_).
  destruct (evalA l h H ltac:(lia) (le_n _)) as (u&D&G).
  now rewrite (done D ltac:(lia)) in G.
Qed.

(* If a second block also exhausts the counter, its stable successor
   is larger. Of four reserved zeros, two force a leading 0 on return
   and the other two insert the four 1s needed by fromD. *)
Lemma lower p j a b c t u s : Block c t u -> EvenRuns c ->
  Zr (a-4) (i::b) = s ++ Zr t (i::c) -> 4<=a ->
  Target (X (L (stack 0inf p) j) a b).
Proof.
  intros H E D S0. set (l:=L (stack 0inf p) j).
  destruct (bounds H) as [A B].
  destruct (shape H) as (_&Y&N1).
  pose proof (stable H E) as G.
  destruct (shape G) as (_&_&N2).
  assert (0<N c) by (unfold N;lia).
  destruct (upper (P (P l z) z) (z::z::s) t G Y ltac:(lia) ltac:(lia) B
    ltac:(discriminate)) as (v&F&[R O]&J0).
  specialize (O ltac:(lia)). specialize (J0 ltac:(cbn [length];lia)).
  destruct v as [|k w]; cbn [length] in O; [lia|].
  change (k=z) in J0. subst k.
  eapply via; [apply progress_evstep,pushX|].
  replace a with (4+(a-4)) at 1 by lia.
  unfold Zr in D |- *. rewrite repeat_app,<-app_assoc,D,app_assoc,stack_app.
  go (critical (stack (P (P l z) z) (z::z::s)) H).
  go F. go pad. go pad. unfold l. apply fromD.
  - now apply pad_ready,pad_ready.
  - intro n. rewrite plus1. apply even_end; [cbn [length];lia|left;lia].
Qed.

(* At exact exhaustion evaluate the output y of the exhausted block.
   Its runs are even: either upper applies immediately, or lower
   applies after cutting at a second exhaustion. *)
Lemma resolve s {b h y} : Block b h y -> s<>[] -> Target (arm (stack 0inf s) h (I y)).
Proof.
  intros H E. destruct (bounds H) as [A B].
  destruct (shape H) as (Y&R&_).
  destruct (splitB y Y (h-4)) as [(g&w&G&Lt)|(q&c&t&u&Eq&D&Ec)].
  - pose proof (gap H) as K1. rewrite (valueB G) in K1.
    destruct (upper 0inf s h G R ltac:(lia) ltac:(lia) B E) as (v&F&[T _]&_).
    go F. now apply ret_ready.
  - induction s as [|j p _] using rev_ind; [contradiction|]. rewrite stack_app. cbn [stack].
    go (armU (L (stack 0inf p) j) h (I y) ltac:(lia)).
    eapply lower; [exact D|auto|exact Eq|exact A].
Qed.

Lemma close a b : 0<a -> Fit b a -> Target (pop (stack 0inf (Zr a (i::b))) [z]).
Proof.
  destruct a; [lia|]. intros A F.
  destruct (splitB b (proj1 F) a) as [(h&y&H&Lt)|(p&c&h&y&Eq&H&_)].
  - apply (full F H A); lia.
  - change (Zr (S a) (i::b)) with (z::Zr a (i::b)).
    rewrite Eq. cbn [stack]. rewrite stack_app. go (critical (stack (P 0inf z) p) H).
    apply (resolve (z::p) H). discriminate.
Qed.

Lemma safe a b : 0<a -> Fit b a -> ~halts tm (X 0inf a b).
Proof.
  intros A F. apply (progress_nonhalt tm (fun x => exists n s, x=X 0inf n s /\ 0<n /\ Fit s n)).
  - intros x (n&s&->&T&R). destruct (close n s T R) as (k&w&G&B&H).
    exists (X 0inf k w). split; [exists k,w; auto|].
    eapply progress_evstep_trans; [apply pushX|exact G].
  - exists a,b; auto.
Qed.

(* The three starting states, before undoing the mirror and permutation. *)
Definition u73 := dn 11 (i::z::dn 3 [z;z;z]).
Lemma seed73 : Ready u73.
Proof.
  eexists _,_. split; [cbn [u73 alt negb]; repeat constructor|].
  cbn [eps Bool.eqb head List.hd].
  split; [lia|]. split; [now exists (Zr 10 [i;i;z;z;z])|].
  apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

Lemma one a : 4<a -> ~halts tm (X 0inf a [i]).
Proof.
  intro H. apply safe; [lia|]. split; [now exists ([]:W)|].
  change (height [i]) with 12. change (N [i]) with 2. lia.
Qed.

Local Ltac enter q fuel :=
  match goal with |- _ -->* ?x => change (cconfig_to_config ([],[],0%sym,q) -->* x) end;
  cbv [X top I u73 alt negb tapeR digit];
  repeat rewrite Str_cons_def; repeat rewrite <-Str_app_assoc;
  repeat rewrite simpl_directed_head_r;
  repeat rewrite l_const0_app_nil; repeat rewrite config_to_cconfig;
  apply cconfig_evstep_dec_spec with (n:=fuel); vm_compute; reflexivity.

Theorem nonhalt: ~halts tm c0.
Proof. eapply multistep_nonhalt; [|exact (one 6 ltac:(lia))]. enter A 1000. Qed.
Lemma fromD0 : ~halts tm (D;; 0inf {{0}} 0inf)%sym.
Proof. eapply multistep_nonhalt; [|exact (one 7 ltac:(lia))]. enter D 1500. Qed.
Lemma fromC0 : ~halts tm (C;; 0inf {{0}} 0inf)%sym.
Proof.
  destruct (ready 0 u73 seed73) as (a&b&F&T&R).
  eapply multistep_nonhalt; [|exact (safe a b T R)]. eapply evstep_trans; [|exact F].
  enter C (6*1000).
Qed.

End TM59.

Local Ltac mirrored m perm H :=
  let Halt := fresh in
  intro Halt; refine (perm_nonhalt (flip m) TM59.tm perm A (0inf {{0}} 0inf)%sym _ H
                        (flip_halts m c0 Halt));
  split; [intros q s Hyp; destruct q,s; cbv in Hyp |- *; try discriminate; reflexivity
         |intros q s b d p Hyp; destruct q,s; cbv in Hyp |- *; inversion Hyp; subst; reflexivity].

Module TM73.
Definition tm := Eval compute in (TM_from_str "1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---").
Definition perm (q:Q) :=
  match q with A => C | B => D | C => E | D => F | E => B | F => A end.
Theorem nonhalt: ~halts tm c0.
Proof. mirrored tm perm TM59.fromC0. Qed.
End TM73.

Module TM348.
Definition tm := Eval compute in (TM_from_str "1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---").
Definition perm (q:Q) :=
  match q with A => D | B => E | C => F | D => B | E => C | F => A end.
Theorem nonhalt: ~halts tm c0.
Proof. mirrored tm perm TM59.fromD0. Qed.
End TM348.
