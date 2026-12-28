From BusyCoq Require Import Individual62 S2Core.
From BusyCoq Require RWLAcc62 Inductive62 RWLAcc62_BigUint.
Class Same (h:TM -> Q*tape -> Prop) := agree : forall m, h m c0 <-> halts m c0.
Class SameSlot (h:TM -> Q*tape -> Q*Sym -> Prop) :=
  agreeSlot : forall m k, h m c0 k -> halts_at_trans m c0 k.
Ltac transfer_run R :=
  lazymatch type of R with
  | ?X ?m ?n ?x ?y =>
    lazymatch goal with |- ?Y _ _ _ _ =>
      let K:=fresh in
      assert (K:forall k a b,X m k a b -> Y m k a b);
      [clear; intros k a b L; induction L as [c|u v w z J _ I];
       [constructor 1|econstructor 2; [|exact I]; inversion J; subst; [constructor 1|constructor 2]; assumption]
      |exact (K _ _ _ R)]
    end
  end.
Ltac cast_halts :=
  intro m; split; intros (n&x&R&E); exists n,x; split; [transfer_run R|exact E|transfer_run R|exact E].
Ltac cast_slot :=
  clear; intros m k [n H]; inversion H; subst; exists n; econstructor;
  [match goal with R: _ _ _ _ _ |- _ => transfer_run R end|assumption].

#[export] Instance idH : Same halts := fun m => iff_refl _.
#[export] Instance idS : SameSlot halts_at_trans := fun _ _ x => x.
#[export] Instance rwlH : Same RWLAcc62.RWLAcc62.TM.halts.
Proof. cast_halts. Qed.
#[export] Instance rwlS : SameSlot RWLAcc62.RWLAcc62.TM.halts_at_trans.
Proof. cast_slot. Qed.

#[export] Instance indH : Same Inductive62.Inductive62.TM.halts.
Proof. cast_halts. Qed.
#[export] Instance indS : SameSlot Inductive62.Inductive62.TM.halts_at_trans.
Proof. cast_slot. Qed.

#[export] Instance bigH : Same RWLAcc62_BigUint.RWLAcc62.TM.halts.
Proof. cast_halts. Qed.
#[export] Instance bigS : SameSlot RWLAcc62_BigUint.RWLAcc62.TM.halts_at_trans.
Proof. cast_slot. Qed.

Lemma neg {h} {K:Same h} {m} : ~h m c0 -> ~halts (canon m) c0.
Proof. rewrite (agree m). apply no. Qed.
Lemma pos {h} {K:Same h} {m} : h m c0 -> Dec (canon m).
Proof. rewrite (agree m). apply yes. Qed.
Definition slot {h} {K:SameSlot h} {m k} (p:h m c0 k) := agreeSlot m k p.

#[export] Hint Extern 20 (Same _) => solve [cast_halts] : typeclass_instances.
#[export] Hint Extern 20 (SameSlot _) => solve [cast_slot] : typeclass_instances.
