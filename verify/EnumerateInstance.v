From Coq Require Import List String Lia PeanoNat NArith.
From BusyCoq Require Import Eqb.
Import ListNotations.
Set Default Goal Selector "!".

(* Instantiations of the same BusyCoq operational semantics have distinct
   inductive types. Their one-step constructors agree definitionally on tapes. *)
Ltac cast_run zero succ left right :=
  intros tm n c c' H; induction H as [x|k x y z Hxy Hyz IH];
  [apply zero|refine (succ tm k x y z _ IH); inversion Hxy; subst; [apply left|apply right]; assumption].

Ltac check_decider tc tc_spec ctl no_spec cast_halt cast_nonhalt :=
  let rec pick ans :=
    lazymatch ans with
    | tc ?tm ?p =>
      let E := fresh "E" in let S := fresh "S" in
      destruct (tc tm p) as [[h| |] st] eqn:E;
      [ pose proof (tc_spec tm p) as S; rewrite E in S; destruct S as (?&?&?);
        apply cast_halt; eexists; eassumption
      | pose proof (tc_spec tm p) as S; rewrite E in S; now apply cast_nonhalt
      | clear E st ]
    | ctl ?tm ?p =>
      let E := fresh "E" in destruct (ctl tm p) eqn:E; [now apply (no_spec tm p)|clear E]
    | Nat.ltb ?a ?b => destruct (Nat.ltb a b)
    | if ?a then _ else _ => pick a
    | match ?a with _ => _ end => pick a
    end in
  repeat lazymatch goal with |- _ _ ?ans => pick ans end; exact I.

Lemma flat_map_length_bound {A B} (f : A -> list B) l n :
  (forall x, In x l -> List.length (f x) <= n) -> List.length (flat_map f l) <= List.length l * n.
Proof.
  induction l as [|a l IH]; intro H; cbn; [lia|].
  rewrite length_app. pose proof (H a (or_introl eq_refl)).
  specialize (IH ltac:(intros x Hx; apply H; now right)). lia.
Qed.

Lemma string_app_nil s : String.append s "" = s.
Proof. induction s; cbn; congruence. Qed.

Lemma string_app_assoc a b c : String.append (String.append a b) c = String.append a (String.append b c).
Proof. induction a; cbn; congruence. Qed.

Lemma map_blocks {A B} (f : A -> B) (l : list (list A)) :
  map f (List.concat (rev l)) = List.concat (rev (map (map f) l)).
Proof. induction l; cbn; [reflexivity|]. rewrite !concat_app,map_app,IHl. cbn [List.concat]. now rewrite !app_nil_r. Qed.
