(** * 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---: the rounds as a relation on numbers
    This is the table of FibStackHalt.v in a mirror, started in state D.  The rounds there are proved as runs of the
    machine; here they are steps between lists of numbers, for all sizes. *)
From BusyCoq Require Import Individual62 ES_v3 FibStackHalt.
Require Import ZArith Lia List String.
Export ListNotations TM1.Tape.
Notation tm := TM1.tm.
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Ltac Zify.zify_post_hook ::= idtac.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Ltac es_v3_TL ::= constr:(N.to_nat 2000).
Ltac es_v3_pre ::= repeat match goal with
  | |- context[?w ^^ (S ?n)] => natcst n; let t := eval cbv in (w ^^ (S n)) in change (w ^^ (S n)) with t
  | |- context[_ ^^ (S ?n)] => is_var n; replace (S n) with (n+1) by (rewrite Nat.add_comm; reflexivity) end.

(* the round map on level, counter, blocks and last block *)
Notation "[[ m , j , r , N ]]" := (m%nat, j%nat, r%nat, N%nat).
Inductive Next : nat*nat*list nat*nat -> nat*nat*list nat*nat -> Prop :=
| n_up m e r N : Next [[m, v m + S (S e), r, N]] [[S m, S e, r++[S N], S N + e + sum r]]
| n_down m j q r N : v (S (S m)) = j + S (S q) -> Next [[S (S m), j, r, N]] [[m, v (S (S m)) + j + 2, r, 2*N + sum r + q + 1]]
| n_below m j e r N : v (S (S m)) = S j -> 2 * v (S (S m)) + 1 = v m + S (S e) ->
    Next [[S (S m), j, r, N]] [[S m, S e, r++[2*N+1+sum r], 2*N + 1 + sum r + e + sum r]]
| n_eat m a r N : Next [[S m, v (S m), a::r, N]] [[m, v (S (S m)) + 1 + a, r, N + v (S (S m)) + 2]]
| n_bump m a q r N : v (S (S m)) = a + S (S q) ->
    Next [[S m, v (S m) + 1, a::r, N]] [[m, v (S (S m)) + 1, S a::r++[S N], 3*N + 3*sum r + a + v (S (S m))]]
| n_mid m a r N : v (S m) + 2 <= a -> a + 3 <= v (S (S (S m))) ->
    Next [[m, v m + 1, a::r, N]] [[m, v m + 2, S a::r3 a r N, 6*N + 6*sum r + 4*a + v m + 4]]
| n_upper m z a r N : a = v (S (S (S m))) + 1 + z -> z + 3 <= v (S (S (S m))) ->
    Next [[m, v m + 1, a::r, N]] [[S m, 1, S a::r3 a r N ++ [S (N3 m a r N)],
      2*N4 m z a r N + 1 + sum (r3 a r N ++ [S (N3 m a r N)]) + (v (S (S (S m))) - z - 3)]].
Inductive Fatal : nat*nat*list nat*nat -> Prop :=
| fatal_ m z r N : Fatal [[S m, v (S m) + 1, 2 * v (S (S (S (S m)))) + z :: r, N]].

Definition cfg s := let '(m,j,r,N) := s in X m j r N.
Definition good (s:nat*nat*list nat*nat) := let '(m,j,r,N) := s in pos r /\ 3 <= N.

Lemma next s t : good s -> Next s t -> good t /\ cfg s -->* cfg t.
Proof.
  intros G H. destruct H; destruct G as [Hr HN]; try (inversion Hr; []); subst; unfold cfg;
  (split; [split; [solve_pos|lia]|]).
  - apply up; assumption.
  - apply down; [assumption|lia|assumption].
  - apply below; [assumption|lia|assumption|assumption].
  - apply eat; [assumption|assumption|lia].
  - eapply bump; eassumption.
  - apply mid; assumption.
  - apply upper; try assumption; reflexivity.
Qed.

(* the first round start of the run from blank tape in state D *)
Definition tm3 := Eval compute in (TM_from_str "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---"%string).
Definition start := [[0, 2, [1;3;6], 11]].
Lemma start_halts : halts tm (cfg start) -> halts tm3 c0.
Proof.
  assert (H : halts tm (cfg start) -> halts tm (D;; 0inf {{0}} 0inf)%sym).
  { intro H. refine (halts_evstep _ _ _ H _). unfold cfg, start. enter D 15000%N. }
  mirror (fun q => match q with A => C | B => D | C => E | D => A | E => B | F => F end) H.
Qed.
