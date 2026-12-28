(* Sk1 Class1: TM17 nonhalts; TM91, TM94, TM104, TM105 halt.
   Self-contained except for BusyCoq and the Coq standard library. *)
From BusyCoq Require Import Individual62 Helper LongitudinalHalt Eqb FastRev.
Require Import ZifyNat Lia NArith PeanoNat String List.
Import BusyCoq.Eqb.
Open Scope sym_scope.

From BusyCoq Require Import Sk1Machines_Base.

Module TM94.
Import Sk1Check Sk1Counter7 Sk1Auto94.
Open Scope sym_scope.

Definition tm := Eval compute in (TM_from_str "1RB1RB_1LC1RF_1RA1LD_1RE0LC_---1RC_1LC0RD").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition h : list (DH0*DH0) := [((D,<[1;1;1;1;1;0]),(C,[0;1;0;1]))].
Definition start (r:side) := 0inf <* <[1;1;1;1;1;0] {{D}}> r.
Lemma wall n : segRLs tm h h (W^^n) (W^^n).
Proof. esx. Qed.
Lemma inc0 : segRLs tm h [] (word D0)
  (W ++ word D1).
Proof. esx. Qed.
Lemma inc1 : segRLs tm h [] (word D1 ++ W)
  (W ++ word D2).
Proof. esx. Qed.
Lemma inc2 : segRLs tm h [] (word D2 ++ W)
  (word D3).
Proof. esx. Qed.
Lemma inc3 : segRLs tm h [] (word D3)
  (W ++ word D4).
Proof. esx. Qed.
Lemma inc4 : segRLs tm h [] (word D4)
  (word D5).
Proof. esx. Qed.
Lemma inc5 : segRLs tm h [] (word D5)
  (W ++ word D6).
Proof. esx. Qed.
Lemma inc6 : segRLs tm h h (word D6)
  (word D0).
Proof. esx. Qed.
Lemma one p n : segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
  (W^^give p ++ word (next p) ++ W^^n).
Proof.
  destruct p; cbn [take give carry next lpow Nat.add]; rewrite ?app_nil_r;
    repeat rewrite app_assoc; eapply segRLs_concat;
    eauto using inc0,inc1,inc2,inc3,inc4,inc5,inc6,segRLs_O,wall.
Qed.
Lemma emit r : 0inf <{{C}} [0;1;0;1] *> r -->* start r.
Proof. es. Qed.
Lemma calls_spec t r r' : sideRLs tm (h^^t) r r' -> start r -->* start r'.
Proof.
  gen r r'. induction t; intros r r' H; cbn [lpow h app] in H.
  - inverts H. constructor.
  - inverts H.
    match goal with Hret : sideRL _ _ _ _ _ |- _ => follow100 Hret end.
    follow emit. apply IHt; assumption.
Qed.
Lemma batch_step t xs e ys k r : batch t xs=Some(e,ys) ->
  start (W^^N.to_nat k *> cell_word xs *> r) -->*
  start (W^^N.to_nat(k+e) *> cell_word ys *> r).
Proof.
  intros H. apply (calls_spec (N.to_nat t)).
  rewrite N2Nat.inj_add,lpow_add,Str_app_assoc.
  eapply segRLs_sideRLs_concat; [apply walls,wall|].
  pose proof (segRLs_sideRLs_concat
    (batch_spec tm h wall one t xs e ys H) (sideRLseq_O tm r)) as I.
  rewrite Str_app_assoc in I. exact I.
Qed.
Definition scans : list Sk1Counter.scan := [
  Sk1Counter.Scan D R [0;1;0;1;1;1] [1;1;1;1;1;0] [];
  Sk1Counter.Scan C L [0;1;1;1;1;1] [0;1;0;1;1;1] [];
  Sk1Counter.Scan D L [1;0;1;1;1;1] [1;0;1;0;1;1] [];
  Sk1Counter.Scan C L [1;1;0;1;1;1] [1;0;1;0;1;1] [0];
  Sk1Counter.Scan C L [1;1;1;1;0;1] [1;0;1;0;1;1] [0;1;0];
  Sk1Counter.Scan D L [1;1;1;1;0;1] [1;0;1;0;1;1] [1;0];
  Sk1Counter.Scan C L [1;1;1;1;1;0] [1;0;1;0;1;1] [0;1;0];
  Sk1Counter.Scan D L [1;1;1;1;1;0] [1;0;1;0;1;1] [1;0;1;0];
  Sk1Counter.Scan D R [1;1;1] [1;1;1] [0];
  Sk1Counter.Scan C L [0;1] [1;1] [0;1;0];
  Sk1Counter.Scan D L [0;1] [1;1] [1;0];
  Sk1Counter.Scan C L [1;1] [0;1] [];
  Sk1Counter.Scan D L [1;1] [1;0] []].
Lemma scans_valid : Forall (Sk1Counter.scan_valid tm) scans.
Proof.
  unfold scans. repeat (apply Forall_cons; [solve [unfold Sk1Counter.scan_valid;
    cbn [Sk1Counter.scan_q Sk1Counter.scan_dir Sk1Counter.scan_in
      Sk1Counter.scan_out Sk1Counter.scan_context rev app]; intros; shift_rule; es]|]).
  constructor.
Qed.
Theorem halt: halts tm c0.
Proof.
  apply (Sk1Auto.check_spec 1 Sk1Auto94.auto_bulk tm scans scans_valid
    (Sk1Auto94.auto_bulk_spec tm batch_step) 700000%N).
  native_check_eq.
Qed.
End TM94.

