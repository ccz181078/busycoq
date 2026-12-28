(* Sk1 Class1: TM17 nonhalts; TM91, TM94, TM104, TM105 halt.
   Self-contained except for BusyCoq and the Coq standard library. *)
From BusyCoq Require Import Individual62 Helper LongitudinalHalt Eqb FastRev.
Require Import ZifyNat Lia NArith PeanoNat String List.
Import BusyCoq.Eqb.
Open Scope sym_scope.

From BusyCoq Require Import Sk1Machines_Base.

Module TM104.
Import Sk1Counter Sk1Check Sk1Auto Sk1Auto6.
Open Scope sym_scope.

Definition tm := Eval compute in (TM_from_str "1LB0RD_1RC0LD_1LE0LA_1RE0LF_1RA1LC_0RB---").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition h : list (DH0*DH0) := [((C,<[1;0;1]),(C,[1]))].

Lemma wall n : segRLs tm h h (W^^n) (W^^n).
Proof. esx. Qed.
Lemma inc0 : segRLs tm h [] (word D0) (word D1).
Proof. esx. Qed.
Lemma inc1 : segRLs tm h [] (word D1 ++ W) (W ++ word D2).
Proof. esx. Qed.
Lemma inc2 : segRLs tm h [] (word D2) (word D3).
Proof. esx. Qed.
Lemma inc3 : segRLs tm h [] (word D3 ++ W) (W ++ word D4).
Proof. esx. Qed.
Lemma inc4 : segRLs tm h [] (word D4) (word D5).
Proof. esx. Qed.
Lemma inc5 : segRLs tm h h (word D5) (W ++ word D0).
Proof. esx. Qed.
Lemma one p n : segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
  (W^^give p ++ word (next p) ++ W^^n).
Proof.
  destruct p; cbn [take give carry next lpow Nat.add]; rewrite ?app_nil_r;
    repeat rewrite app_assoc; eapply segRLs_concat;
    eauto using inc0,inc1,inc2,inc3,inc4,inc5,segRLs_O,wall.
Qed.
Lemma emit r : 0inf <{{C}} [1] *> r -->* 0inf <* <[1;0;1] {{C}}> r.
Proof. es. Qed.
Lemma batch_step t xs e ys k r : batch t xs=Some (e,ys) ->
  start C (W^^N.to_nat k *> cell_word xs *> r) -->*
  start C (W^^N.to_nat (k+e) *> cell_word ys *> r).
Proof. apply (batch_root tm C emit wall one). Qed.
Definition scans : list scan := [
  Scan E L [0;1;1;0;0;1;1;0;1;1] [1;1;1;1;0;1;1;1;1;1] [];
  Scan E L [0;1;1;1;0;1;1;0;1;1] [1;1;1;1;0;1;1;1;1;1] [];
  Scan D L [1;0;1;1;0;0;1;1;0;1] [1;1;1;1;1;0;1;1;1;1] [0;1;0];
  Scan A L [1;1;0;1;1;0;0;1;1;0] [1;1;1;1;0;1;1;1;1;1] [0;1];
  Scan D R [1;1;0;1;1;1;1;1;1;1] [0;0;1;1;0;1;1;0;1;1] [0];
  Scan A R [1;1;1;1;1;1;1;1;1;0] [0;1;1;0;1;1;0;0;1;1] [];
  Scan E L [0;1;1;0;1;1] [1;1;1;1;0;1] [];
  Scan D L [1;0;1;1;0;1] [1;0;1;1;1;1] [0];
  Scan A L [1;1;0;1;1;0] [0;1;1;1;1;1] [];
  Scan D R [1;1;1] [0;1;1] [0]].
Lemma scans_valid : Forall (scan_valid tm) scans.
Proof.
  unfold scans. repeat (apply Forall_cons; [solve [unfold scan_valid;
    cbn [scan_q scan_dir scan_in scan_out scan_context rev app]; intros; shift_rule; es]|]).
  constructor.
Qed.
Theorem halt: halts tm c0.
Proof.
  apply (Sk1Auto.check_spec 3 (Sk1Auto6.auto_bulk C) tm scans scans_valid
    (Sk1Auto6.auto_bulk_spec tm C batch_step) 200000%N).
  native_check_eq.
Qed.
End TM104.

Module TM105.
Import Sk1Counter Sk1Check Sk1Auto Sk1Auto6.
Open Scope sym_scope.

Definition tm := Eval compute in (TM_from_str "1RB1RE_1RC1LE_1LD0RA_1LF0LA_1LB0LC_---1RA").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition h : list (DH0*DH0) := [((E,<[1;0;1]),(E,[1]))].

Lemma wall n : segRLs tm h h (W^^n) (W^^n).
Proof. esx. Qed.
Lemma inc0 : segRLs tm h [] (word D0) (word D1).
Proof. esx. Qed.
Lemma inc1 : segRLs tm h [] (word D1 ++ W) (W ++ word D2).
Proof. esx. Qed.
Lemma inc2 : segRLs tm h [] (word D2) (word D3).
Proof. esx. Qed.
Lemma inc3 : segRLs tm h [] (word D3 ++ W) (W ++ word D4).
Proof. esx. Qed.
Lemma inc4 : segRLs tm h [] (word D4) (word D5).
Proof. esx. Qed.
Lemma inc5 : segRLs tm h h (word D5) (W ++ word D0).
Proof. esx. Qed.
Lemma one p n : segRLs tm h (h^^carry p) (word p ++ W^^(take p+n))
  (W^^give p ++ word (next p) ++ W^^n).
Proof.
  destruct p; cbn [take give carry next lpow Nat.add]; rewrite ?app_nil_r;
    repeat rewrite app_assoc; eapply segRLs_concat;
    eauto using inc0,inc1,inc2,inc3,inc4,inc5,segRLs_O,wall.
Qed.
Lemma emit r : 0inf <{{E}} [1] *> r -->* 0inf <* <[1;0;1] {{E}}> r.
Proof. es. Qed.
Lemma batch_step t xs e ys k r : batch t xs=Some (e,ys) ->
  start E (W^^N.to_nat k *> cell_word xs *> r) -->*
  start E (W^^N.to_nat (k+e) *> cell_word ys *> r).
Proof. apply (batch_root tm E emit wall one). Qed.

Definition scans : list scan := [
  Scan A L [1;0;1;1;0;0;1;1;0;1] [1;1;1;1;1;0;1;1;1;1] [0;1;0];
  Scan E R [1;0;1;1;1;1;1;1;1;1] [0;1;1;0;1;1;0;1;1;0] [1];
  Scan C L [1;1;0;1;1;0;0;1;1;0] [1;1;1;1;0;1;1;1;1;1] [0;1];
  Scan C L [1;1;1;0;1;1;0;1;1;0] [0;1;1;1;0;1;1;1;1;1] [];
  Scan E R [1;1;1;1;0;1;1;1;1;1] [1;0;1;1;0;0;1;1;0;1] [1;0;1];
  Scan E L [1;1;0;1;1;0;0;1;1;0] [1;1;1;1;1;0;1;1;1;1] [1;1;1;0];
  Scan E L [1;1;0;1;1;0;1;1;0;0] [1;1;1;1;0;1;1;1;1;1] [1;1;1;0;1];
  Scan B L [0;1;1;0;1;1] [1;1;1;1;0;1] [];
  Scan A L [1;0;1;1;0;1] [1;0;1;1;1;1] [0];
  Scan C L [1;1;0;1;1;0] [0;1;1;1;1;1] [];
  Scan E L [1;1;0;1;1;0] [1;1;1;0;1;1] [];
  Scan B R [0;1;1;1] [1;0;0;1] [];
  Scan E R [1;0;1;1] [0;1;1;0] [1];
  Scan A R [1;1;0;1] [0;1;1;0] [];
  Scan A R [1;1;1] [1;0;1] [1;0];
  Scan E R [1;1;1] [1;0;1] [1;0;1]].
Lemma scans_valid : Forall (scan_valid tm) scans.
Proof.
  unfold scans. repeat (apply Forall_cons; [solve [unfold scan_valid;
    cbn [scan_q scan_dir scan_in scan_out scan_context rev app]; intros; shift_rule; es]|]).
  constructor.
Qed.
Theorem halt: halts tm c0.
Proof.
  apply (Sk1Auto.check_spec 3 (Sk1Auto6.auto_bulk E) tm scans scans_valid
    (Sk1Auto6.auto_bulk_spec tm E batch_step) 200000%N).
  native_check_eq.
Qed.
End TM105.
