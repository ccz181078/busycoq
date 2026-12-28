(* Each stripe reuses two successive powers from #27 and advances them
   by the same quadratic relation.  Only the rounded window, not the
   powers, is passed across stripes. *)
From Coq Require Import Lia List ZArith QArith.
From BusyCoq Require Individual62.
From BusyCoq Require Import FIBv8Scan FIBv8Root FIBv8Small FIBv8NextTail FIBv8NextMesh FIBv8NextEngine FIBv8NextFilter FIBv8NextScan FIBv8NextLink.
From Coq Require String.

Module BandStripe32.
Import ListNotations Series27 GlueArray27 GlueVec27 MeshPowerDen32 MeshPowerRow32
  MeshPowerDefs32 MeshPower32 BandRows32 BandWalk32 BandAll32.
Local Open Scope nat_scope.

Definition seed n u :=
  option_map (fun F=>(F,GlueFilter27.apply_filter n F)) (GlueRestart27.initial n u).
Definition march k (a b:arr * arr) :=
  match GlueArray27.climb k (fst a) (fst b),GlueArray27.climb k (snd a) (snd b) with
  | Some x,Some y=>Some (x,y)
  | _,_=>None end.
Definition deliver u d (x:arr*arr) :=
  match pack 1001 d (fst x) (snd x) with
  | None=>None
  | Some r=>Some (fix_zero u r)
  end.

Definition exact_rows u k (a:arr*arr) :=
  vector k (fst a) (GlueChunk27.FP u) /\ vector k (snd a) (GlueScale27.rowP u).
Lemma trunc u k m a : exact_rows u k a -> m<=k -> exact_rows u m a.
Proof. intros [X Y] K; split; eapply model_le; eassumption. Qed.
Lemma seed_ok n u a : GlueRestart27.safe u n -> seed n u=Some a -> exact_rows u n a.
Proof.
  intros N. unfold seed. destruct (GlueRestart27.initial n u) as [x|] eqn:T; [|discriminate].
  intros [= <-]. split.
  - eapply model_le; [exact (GlueRestart27.initial_ok N T)|lia].
  - exact (GlueBurst27.seed_ok _ _ _ N T).
Qed.

Lemma advance (P:nat->ser) (R:forall i,same (P (S i)) (boost (P i))) u k a b c :
  vector (S (S k)) a (P u) -> vector (S (S k)) b (P (S u)) ->
  GlueArray27.climb k a b=Some c -> vector k c (P (S (S u))).
Proof.
  intros X Y M. eapply model_eq with (p:=boost (boost (P u))).
  - symmetry. rewrite R. unfold boost. rewrite R. reflexivity.
  - eapply GlueArray27.climb_ok; [exact X| |exact M].
    eapply model_eq; [apply R|exact Y].
Qed.
Lemma march_ok {u k a b c} : exact_rows u (S (S k)) a -> exact_rows (S u) (S (S k)) b ->
  march k a b=Some c -> exact_rows (S (S u)) k c.
Proof.
  intros [X Y] [X' Y']. unfold march.
  destruct (GlueArray27.climb k (fst a) (fst b)) as [r|] eqn:R; [|discriminate].
  destruct (GlueArray27.climb k (snd a) (snd b)) as [s|] eqn:T; [|discriminate].
  intros [= <-]. split.
  - exact (advance _ GlueChunk27.FP_next _ _ _ _ _ X X' R).
  - exact (advance _ GlueScale27.row_next _ _ _ _ _ Y Y' T).
Qed.

Definition fits u r := valid 1001 u (decode r).
Lemma deliver_ok {u a r} : exact_rows u 1001 a ->
  deliver u (baseD u) a=Some r -> fits u r.
Proof.
  intros [X Y]. unfold deliver.
  destruct (pack _ _ _ _) as [s|] eqn:T; [|discriminate].
  intros [= <-].
  assert (H:forall i, i<1001 ->
    MeshPowerModel32.aligned u i (get (fst a) i) (get (snd a) i)).
  { intros i I. specialize (X _ I). specialize (Y _ I).
    unfold atn,GlueChunk27.FP in X.
    unfold atn,GlueScale27.rowP,GlueScale27.base_size in Y.
    rewrite (const_mul _ _ i) in X. rewrite (const_mul _ _ i) in Y. unfold scale in X,Y.
    unfold MeshPowerModel32.aligned,MeshPowerModel32.A. rewrite X,Y. split; ring. }
  destruct (pack_ok (baseD_ok u) H T) as [_ W P F Q].
  unfold fits. destruct u; cbn [fix_zero].
  - constructor; [apply Nat.le_0_l|intros i I; change (i<O)%nat in I;lia|exact F|exact Q].
  - constructor; assumption.
Qed.
Section Fast.
Context (e:engine) (source: BandSourcePack32.driver).
Definition step u r a b l :=
  if growing (front e l) (wf r) then
    match source u r a b with
    | None => None
    | Some src => walk e u (wf r) src l
    end
  else None.
Fixpoint stripe n u d k a b r s l :=
  match n with
  | O=>Some l
  | S m=>match march k a b with
    | Some c=>match deliver (S (S u)) d c with
      | Some t=>match step u r s t l with
        | Some l'=>stripe m (S u) (denstep d) (k-2) b c s t l'
        | _=>None end
      | _=>None end
    | _=>None end
  end.
Definition group n u l :=
  let m:=1001+2*n in let d:=baseD u in
  match seed m u,seed m (S u) with
  | Some a,Some b=>match deliver u d a,deliver (S u) (denstep d) b with
    | Some r,Some s=>stripe n u (denstep (denstep d)) (m-2) a b r s l
    | _,_=>None end
  | _,_=>None end.
Fixpoint groups n w u l :=
  match n with
  | 0=>Some l
  | S k=>match group w u l with
    | Some l'=>groups k w (u+w) l'
    | _=>None end end.
Import BandGraphDefs32.
Local Notation p := MeshMasks32.qx.
Local Notation U := HRoot27.U.
Context (g:graph) (G:good g p) (F:faithful g e)
  (C:BandSourcePack32.certified source).
Local Notation ok := (@BandAll32.prefix g p U e).

Lemma step_ok u r s t l l' : u<5000 -> ok u l ->
  fits u r -> fits (S u) s -> fits (S (S u)) t ->
  step u r s t l=Some l' -> ok (S u) l'.
Proof.
  intros H D R S' T. unfold step.
  destruct (growing _ _) eqn:E; [|discriminate].
  destruct (source _ _ _ _) as [a|] eqn:A; [|discriminate].
  destruct (BandLocal32.local g p U G) as [RUN BR].
  exact (extend F RUN BR _ _ _ _ _ D E (C _ _ _ _ _ _ G (proj1 RootSigns32.cover) H R S' T A)).
Qed.

Local Opaque step deliver march seed.
Lemma stripe_ok n u k a b r s l l' :
  u+n<=5000 -> 1001+2*n<=S (S k) -> ok u l ->
  exact_rows u (S (S k)) a -> exact_rows (S u) (S (S k)) b ->
  fits u r -> fits (S u) s ->
  stripe n u (baseD (S (S u))) k a b r s l=Some l' -> ok (u+n) l'.
Proof.
  induction n as [|n IH] in u,k,a,b,r,s,l|-*; intros N K P X Y R T.
  - cbn [stripe]. intros [= <-]. now rewrite Nat.add_0_r.
  - cbn [stripe]. destruct (march k a b) as [c|] eqn:M; [|discriminate].
    destruct (deliver _ _ _) as [t|] eqn:V; [|discriminate].
    destruct (step _ _ _ _ _) as [h|] eqn:H; [|discriminate].
    pose proof (march_ok X Y M) as Z.
    pose proof (deliver_ok (trunc _ _ 1001 _ Z ltac:(lia)) V) as W.
    replace (u+S n) with (S u+n) by lia.
    apply (IH (S u) (k-2) b c s t h); [lia|lia|exact (step_ok u r s t l h ltac:(lia) P R T W H)|
      eapply trunc; [exact Y|lia]|eapply trunc; [exact Z|lia]|exact T|exact W].
Qed.

Lemma group_ok n u l l' : u+n<=5000 -> ok u l -> group n u l=Some l' -> ok (u+n) l'.
Proof.
  intros N K. unfold group. set (k:=1001+2*n).
  destruct (seed k u) as [a|] eqn:X; [|discriminate].
  destruct (seed k (S u)) as [b|] eqn:Y; [|discriminate].
  destruct (deliver u _ _) as [r|] eqn:R; [|discriminate].
  destruct (deliver (S u) _ _) as [s|] eqn:T; [|discriminate].
  apply seed_ok in X,Y; [|unfold GlueRestart27.safe,k; lia..].
  apply (stripe_ok n u (k-2) a b r s l l'); [lia|lia|exact K| | | | ].
  - eapply trunc; [exact X|lia].
  - eapply trunc; [exact Y|lia].
  - exact (deliver_ok (trunc _ _ 1001 _ X ltac:(lia)) R).
  - exact (deliver_ok (trunc _ _ 1001 _ Y ltac:(lia)) T).
Qed.

Local Opaque group.
Lemma groups_ok n w u l l' : u+n*w<=5000 -> ok u l ->
  groups n w u l=Some l' -> ok (u+n*w) l'.
Proof.
  induction n as [|n IH] in u,l|-*; cbn [groups Nat.mul]; intros N K.
  - intros [= <-]. now rewrite Nat.add_0_r.
  - destruct (group w u l) as [r|] eqn:M; [|discriminate].
    rewrite Nat.add_assoc. apply IH; [lia|exact (group_ok w u l r ltac:(lia) K M)].
Qed.
End Fast.
Local Notation g := BandGraph32.g.
Local Notation e := (BandEngine32.fast g).
Local Notation start := (Row e 0 []).
Definition all :=
  match groups e BandSource32.source 100 50 0 start with
  | Some _ => true | None => false end.
Import Individual62.
Theorem sound : all=true -> ~halts Machine32.machine32 c0.
Proof.
  unfold all. destruct (groups _ _ _ _ _ _) as [r|] eqn:T; [|discriminate].
  intros _. pose proof (groups_ok e BandSource32.source g BandGraphProof32.checked
    (BandEngine32.fast_ok g) BandSource32.source_ok 100 50 0 start r
    (Nat.le_refl 5000) start_ok T) as R.
  destruct (BandAll32.finish r BandGraphProof32.checked R) as [d D].
  exact (band32_suffices d D).
Qed.
End BandStripe32.

Import Individual62.
Import String.
Module TM32.
Definition tm := Eval compute in (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---").
Theorem nonhalt : ~halts tm c0.
Proof. apply BandStripe32.sound. native_check_eq. Qed.
End TM32.
Print Assumptions TM32.nonhalt.
