(** * From blank tape into the clean regime (port of [start] and [start_deep] of [lean/Start.lean], [lean/Front.lean])

    [start]: after 58,429 steps from blank tape the machine is at the sweep configuration [(p, y) = (2, 72)] with
    the levels [(12, 26) (10, 3) (2, 1) (2, 0) (2, 0)] and [11] behind it; checked by computation
    ([multistep_c] under [vm_compute]).  [start_deep]: the tape behind its front is two big levels and tape end 0. *)

From Coq Require Import Lists.List. Import ListNotations.
From Coq Require Import Lia PeanoNat.
From BusyCoq Require Import H112769_Base H112769_Macro H112769_Carry H112769_TailEnd H112769_Deep H112769_Front.
Set Default Goal Selector "!".
Open Scope nat_scope.

(** The rest of the tape behind the second level at step 58,429. *)
Definition R3 : Tape := lv 10 3 (lv 2 1 (lv 2 0 (lv 2 0 (S1 >> S1 >> blank)))).

Lemma start : c0 -->* cfg 2 (lv 0 72 (lv 12 26 R3)).
Proof. run 58429. Qed.

Lemma start_deep : DeepT (lv 12 26 R3).
Proof.
  exists [(12, 27); (10, 4)], 0. split; [reflexivity |].
  split; [apply BigL_lv; [bigv |]; apply BigL_lv; [bigv | exact BigL_nil] |].
  split; [lia | intros e; discriminate e].
Qed.
