From BusyCoq Require Import Individual62.
From Coq Require Import String.
From BusyCoq Require Import VisitLaw2 PR72_73Check.

Local Definition patch_e1 (v : option (Sym * dir * Q)) : TM :=
  fun '(q,s) =>
    match q,s with
    | A,S0 => Some (S1,R,B) | A,S1 => Some (S0,L,B)
    | B,S0 => Some (S0,R,C) | B,S1 => Some (S0,L,D)
    | C,S0 => Some (S1,L,D) | C,S1 => Some (S1,R,E)
    | D,S0 => Some (S0,L,A) | D,S1 => Some (S0,R,F)
    | E,S0 => Some (S0,R,D) | E,S1 => v
    | F,S0 => Some (S0,R,C) | F,S1 => None
    end.

Local Definition bridge tm : Prop := forall l r,
  (S1 >> l {{E}}> S1 >> S0 >> r) -[ tm ]->+
  (S0 >> S1 >> S1 >> l {{C}}> r).

Local Definition V tm s s' : Prop := forall x l,
  (S0 >> x >> l {{C}}> s) -[ tm ]->+ (l {{A}}> x >> S0 >> s').
Local Definition H tm s : Prop := forall x l, halts tm (S0 >> x >> l {{C}}> s).
Local Definition edge s : Q * tape := const S0 {{A}}> S1 >> S0 >> s.

Local Ltac use_step P := eapply evstep_trans; [apply progress_evstep; apply P|].
Local Ltac solve_short G :=
  unfold V, H, edge;
  first
  [ solve [intros r x l; execute]
  | solve [let P := fresh in intros r r' P x l;
           eapply progress_intro; [prove_step|simpl_tape];
           repeat (first [solve [finish] | use_step P | use_step G | step])]
  | solve [let P := fresh in let P' := fresh in intros r r1 r2 P P' x l;
           eapply progress_intro; [prove_step|simpl_tape];
           repeat (first [solve [finish] | use_step P | use_step P' | step])]
  | solve [intros r x l; solve_halt]
  | solve [let P := fresh in intros r P x l;
           eapply halts_evstep; [apply P|];
           repeat (first [apply evstep_refl | use_step G | eapply evstep_step; [prove_step|simpl_tape]])]
  | solve [let P := fresh in let P' := fresh in intros r r1 P P' x l;
           eapply halts_evstep; [apply P'|];
           repeat (first [apply evstep_refl | use_step P | eapply evstep_step; [prove_step|simpl_tape]])]
  | solve [let P := fresh in intros s s' P;
           eapply progress_intro; [prove_step|simpl_tape];
           repeat (first [apply progress_evstep; apply P | step])]
  | solve [let P := fresh in intros s P; eapply halts_evstep; [apply P|];
           repeat (first [apply evstep_refl | eapply evstep_step; [prove_step|simpl_tape]])]
  | solve [unfold c0, tape0; eapply progress_intro; [prove_step|simpl_tape];
           repeat (first [solve [finish] | use_step G | step])]
  ].

(* The two visit forms of #72/73 coincide on this family.  The guarded
   checker imposes fewer local rule obligations than #59 needs, so its
   existing checked result suffices.  No equality of the checkers is used. *)
Local Lemma family_halt v : bridge (patch_e1 v) -> halts (patch_e1 v) c0.
Proof.
  intros G.
  apply (VisitLaw2.halts_of_check (patch_e1 v)
           (V (patch_e1 v)) (V (patch_e1 v)) (H (patch_e1 v)) (H (patch_e1 v)) edge)
    with (n := 161210); first [solve [exact visit_campaign] | solve_short G].
Qed.

Module T343.
Definition tm := Eval compute in (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---"%string).
Theorem halt : halts tm c0.
Proof. apply (family_halt (Some (S1, R, F))). intros l r; execute. Qed.
End T343.

Module T100.
Definition tm := Eval compute in (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---"%string).
Theorem halt : halts tm c0.
Proof. apply (family_halt (Some (S1, R, B))). intros l r; execute. Qed.
End T100.

Module T493.
Definition tm := Eval compute in (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0LC_0RC---"%string).
Theorem halt : halts tm c0.
Proof. apply (family_halt (Some (S0, L, C))). intros l r; execute. Qed.
End T493.

Theorem halts343 : halts T343.tm c0.
Proof. exact T343.halt. Qed.

Theorem halts100 : halts T100.tm c0.
Proof. exact T100.halt. Qed.

Theorem halts493 : halts T493.tm c0.
Proof. exact T493.halt. Qed.
