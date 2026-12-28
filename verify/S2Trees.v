From Coq Require Import List String NArith.
From BusyCoq Require Import Individual62 S2Core.
Local Open Scope string_scope.
Local Close Scope sym_scope.
Local Ltac arrive k :=
  eapply without_counter; eapply multistep_c_spec with (n:=k);
  vm_compute; simpl_tape; reflexivity.

Lemma subtree1892 :
  Known (TM_from_str "1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF") ->
  Known (TM_from_str "1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF").
Proof.
  intro K. eapply join_tree with
    (f:=(fun q:Q => match q with | A => C | B => D | C => E | D => A | E => B | F => F end))
    (g:=(fun q:Q => match q with | A => D | B => E | C => A | D => B | E => C | F => F end)); [| | | |exact K].
  - destruct x; reflexivity.
  - intros [[] []]; reflexivity.
  - arrive 4.
  - arrive 1.
Qed.

Lemma subtree117 :
  Known (TM_from_str "1RB0LA_1RC1RD_1LB1RA_---0RE_1LF0RC_1LA---") ->
  Known (TM_from_str "1RB1RC_1LA1RF_---0RD_1LE0RB_1LF---_1RA0LF").
Proof.
  intro K. eapply join_tree with
    (f:=(fun q:Q => match q with | A => B | B => C | C => D | D => E | E => F | F => A end))
    (g:=(fun q:Q => match q with | A => F | B => A | C => B | D => C | E => D | F => E end)); [| | | |exact K].
  - destruct x; reflexivity.
  - intros [[] []]; reflexivity.
  - arrive 15.
  - arrive 1.
Qed.

Lemma subtree175 :
  Known (TM_from_str "1RB0LA_1RC1RD_1LB1RA_---0RE_1LF0RC_1LA---") ->
  Known (TM_from_str "1RB1LC_1LA1LD_1LB0RC_---0LE_1RF0LA_1RC---").
Proof.
  intro K. apply flip_tree. eapply join_tree with
    (f:=(fun q:Q => match q with | A => C | B => B | C => A | D => D | E => E | F => F end))
    (g:=(fun q:Q => match q with | A => C | B => B | C => A | D => D | E => E | F => F end)); [| | | |exact K].
  - destruct x; reflexivity.
  - intros [[] []]; reflexivity.
  - arrive 32.
  - arrive 20.
Qed.

Lemma subtree14336 :
  Known (TM_from_str "1RB0LA_1RC1RD_1LB1RA_---0RE_1LF0RC_1LA---") ->
  Known (TM_from_str "1RB0LF_1RC---_1LD0RC_1LF1LE_---0LA_1RD1LC").
Proof.
  intro K. apply flip_tree. eapply join_tree with
    (f:=(fun q:Q => match q with | A => E | B => F | C => A | D => B | E => D | F => C end))
    (g:=(fun q:Q => match q with | A => C | B => D | C => F | D => E | E => A | F => B end)); [| | | |exact K].
  - destruct x; reflexivity.
  - intros [[] []]; reflexivity.
  - arrive 4.
  - arrive 4.
Qed.
