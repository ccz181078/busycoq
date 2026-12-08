(** * 1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA--- never halts

    bbchallenge id 152969.  This machine's table is the table of 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---
    (id 112769, proved never halting in [H112769_OneRun]) with the states renamed (A, B, C to B, C, A) and left and
    right exchanged.  So its run from blank tape is the mirror image of that table's run from blank tape in state B
    instead of A.

    That run enters the closed set [Fam] of [H112769_OneRun] at step 77,699,191, at the clean phase start
    [cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9)))]: counter p = 2, front level (0, 3912), one big level (2, 6) and tape
    end 9 of the 32 ([start_B], checked by [vm_compute], about 30 s).  From there [famStep] applies unchanged.
    [Perm] and [Flip] of busycoq carry the result over to this machine.

    The idea of proving one start of a table inside the proof of another start is the one of the proof of
    1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE (pull request 137). *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat String.
From BusyCoq Require Import Permute.
From BusyCoq Require Import H112769_Base H112769_Macro H112769_Carry H112769_TailEnd H112769_Deep
  H112769_Front H112769_One H112769_Start H112769_OneRun.
Set Default Goal Selector "!".
Open Scope nat_scope.

(** ** The run of 112769's table from blank tape in state B *)

Lemma start_B : (B;; tape0) -->* cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9))).
Proof. run 77699191. Qed.

Lemma fam_B : Fam (cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9)))).
Proof.
  left. exists 2, 3912, (encs [(2, 6)] (tl 9)). split; [reflexivity |].
  split; [| split; [reflexivity | lia]].
  exists [(2, 6)], 9. split; [reflexivity |].
  split; [apply BigL_lv; [bigv | exact BigL_nil] |].
  split; [lia | intros e; discriminate e].
Qed.

Theorem nonhalt_B : ~ halts tm (B;; tape0).
Proof.
  apply (multistep_nonhalt tm (B;; tape0) (cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9))))); [exact start_B |].
  apply (progress_nonhalt tm Fam); [exact famStep | exact fam_B].
Qed.

(** ** This machine *)

Definition tm152969 := Eval compute in (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---").

(** Its states as states of 112769's table. *)
Definition sigma (q : Q) : Q :=
  match q with
  | A => B | B => C | C => A | D => D | E => E | F => F
  end.

Lemma perm_sigma : Perm (flip tm152969) tm sigma.
Proof.
  split.
  - intros q s h. destruct q, s; try discriminate h; reflexivity.
  - intros q s s' d q' h. destruct q, s; cbn in h; try discriminate h; injection h as <- <- <-; reflexivity.
Qed.

(** The main theorem.  ([flip_halts] and [perm_halts] only: no functional extensionality.) *)
Theorem nonhalt : ~ halts tm152969 c0.
Proof.
  intros h. apply nonhalt_B.
  exact (perm_halts (flip tm152969) tm sigma A tape0 perm_sigma (flip_halts tm152969 c0 h)).
Qed.

Print Assumptions nonhalt.
