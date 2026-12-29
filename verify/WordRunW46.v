(** * Halting of 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---

    The machine is 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- (WordRunW)
    mirrored, with states renamed, so that its own start in state A is the
    start of that table in state D.  The word rules are transported along
    the renaming, and the generic proofs of the queue run are instantiated
    with this machine's initial queue and constants.

    The two witnesses at the end are checked using integer arithmetic.
    No files outside Coq or native compilation are needed. *)
From BusyCoq Require Import Individual62 WordRunBase WordRunCursor WordRunBlocks
  WordRunPacked WordRunWindow WordRunDigits WordRunLocation.
From BusyCoq Require BigUint WordRunW WordRunBoundary.
From Coq Require Import Bool ZArith NArith Lia List.
Require String.
Import (notations) Coq.Strings.String.
Import ListNotations Digits.
Local Close Scope sym_scope.
Local Open Scope Z_scope.

Module Mirror.
Module W := WordRunW.
Definition tm := Eval compute in (TM_from_str "1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---").

Definition rn (q : Q) : Q :=
  match q with A => C | B => D | C => E | D => A | E => B | F => F end.

Definition mir (c : Q * tape) : Q * tape :=
  let '(q, (l, s, r)) := c in (rn q, (r, s, l)).

Lemma mir_left q s s' q' : W.tm (q, s) = Some (s', L, q') -> tm (rn q, s) = Some (s', R, rn q').
Proof. destruct q, s; intro H; inversion H; reflexivity. Qed.
Lemma mir_right q s s' q' : W.tm (q, s) = Some (s', R, q') -> tm (rn q, s) = Some (s', L, rn q').
Proof. destruct q, s; intro H; inversion H; reflexivity. Qed.
Lemma mir_none q s : W.tm (q, s) = None -> tm (rn q, s) = None.
Proof. destruct q, s; intro H; inversion H; reflexivity. Qed.

Lemma mir_step c c' : c -[ W.tm ]-> c' -> mir c -[ tm ]-> mir c'.
Proof.
  intros H. inversion H; subst; cbn [mir move_left move_right].
  - apply step_right. apply mir_left. assumption.
  - apply step_left. apply mir_right. assumption.
Qed.

Lemma mir_evstep c c' : c -[ W.tm ]->* c' -> mir c -[ tm ]->* mir c'.
Proof.
  induction 1; [apply evstep_refl|]. eapply evstep_step; [apply mir_step; eassumption|assumption].
Qed.

Lemma mir_halts c : halts W.tm c -> halts tm (mir c).
Proof.
  intros [n [h [Hm Hh]]].
  assert (E : c -[ W.tm ]->* h).
  { clear Hh. induction Hm; [apply evstep_refl|]. eapply evstep_step; eassumption. }
  eapply halts_evstep; [|apply mir_evstep, E].
  apply halted_halts. destruct h as [q [[l s] r]]. cbn [mir halted] in *.
  apply mir_none. exact Hh.
Qed.
End Mirror.

Module Machine <: WordRunPacked.Machine.
Import Packed.
Local Notation b := BigUint.ofZ.
Definition tm := Mirror.tm.
Definition G (h x : nat) (A : list nat) := Mirror.mir (WordRunW.G h x A).

Lemma machine_rules : rules tm G.
Proof.
  destruct WordRunW.machine_rules as [HR HZ HD H1 H2 H3 HH].
  split; intros; unfold G in *.
  - apply Mirror.mir_evstep. apply HR; assumption.
  - apply Mirror.mir_evstep. apply HZ; assumption.
  - cbv zeta. apply Mirror.mir_evstep. apply HD; assumption.
  - cbv zeta. apply Mirror.mir_evstep. apply H1; assumption.
  - cbv zeta. apply Mirror.mir_evstep. apply H2; assumption.
  - cbv zeta. apply Mirror.mir_evstep. apply H3; assumption.
  - apply Mirror.mir_halts. apply HH; assumption.
Qed.

Lemma compare_all k ms w a : pos ms -> (2<=w)%nat -> (1<=a)%nat -> guard k a w ->
  halts tm (G (k+2)%nat 1%nat ((ms++[w])++[a])) \/
  exists js x, pos js /\ (x=2%nat \/ x=4%nat) /\
    G (k+2)%nat 1%nat ((ms++[w])++[a]) -[ tm ]->* G (k+2)%nat x (js++(ms++after k a w)).
Proof.
  intros P W A0 F. unfold G.
  destruct (WordRunBoundary.Cases.compare_all k ms w a P W A0 F) as [H|(js&x&Pj&X&M)].
  - left. apply Mirror.mir_halts. exact H.
  - right. exists js, x. split; [exact Pj|]. split; [exact X|]. apply Mirror.mir_evstep. exact M.
Qed.

Definition boot := Seed (Level 1 one (b 0) (b 3) (b 6)) (b 4) (map b [4;4;12;26]) [] (b 46).

Local Open Scope nat_scope.
(* the blank tape reaches the first layer after 53561 steps *)
Lemma start : c0 -[ tm ]->* G 1 4 [26;12;4;4].
Proof.
  set (w := WordRunW.WP^^26 ++ WordRunW.R3 ++ WordRunW.WP^^12 ++ WordRunW.R3 ++
            WordRunW.WP^^4 ++ WordRunW.R3 ++ WordRunW.WP^^4 ++ WordRunW.R3 ++
            WordRunW.WP^^4 ++ WordRunW.R13 ++ WordRunW.R13 ++ WordRunW.R12 ++
            WordRunW.R3 ++ WordRunW.R2).
  assert (T : G 1 4 [26;12;4;4] = cconfig_to_config (S0::w,[S0],S0,C)).
  { assert (Y : WordRunW.enc [26;12;4;4] (WordRunW.WP^^4 *> WordRunW.R13 *> WordRunW.baseT 1)
                = w *> const S0).
    { unfold w. cbn [WordRunW.enc].
      change (WordRunW.baseT 1) with (WordRunW.R13 *> WordRunW.R12 *> WordRunW.R3 *> WordRunW.R2 *> const S0).
      rewrite !Str_app_assoc. reflexivity. }
    unfold G,WordRunW.G,WordRunW.st. rewrite Y. reflexivity. }
  rewrite T,c0_to_cconfig. apply cconfig_evstep_dec_spec with (n:=N.to_nat 60000).
  vm_check_eq.
Qed.
Local Open Scope Z_scope.
Lemma initial : ex_ok tm G (seedZ boot).
Proof.
  change (ex_ok tm G (Build_ex (Build_lv 1 1 0 3 6) 4 [4;4;12;26] [] 46)).
  split; [repeat split;reflexivity|]. split;[easy|]. split;[repeat constructor;lia|].
  split;[constructor|]. split;[reflexivity|exact start].
Qed.
End Machine.

(* Up to level 19 all words are computed exactly; the letters are
   recorded up to the comparison at level 1199, and the input queue is
   then consumed at level 35053.  The queue sum is odd there. *)
Module Data <: WordRunWindow.Data.
Definition lv := 19.
Definition target := 1199.
Definition e0 := 35053.
Lemma e0_big : 21980 <= e0. Proof. unfold e0. lia. Qed.
Lemma e0_even : Z.odd (e0 / 3) = false. Proof. reflexivity. Qed.
Definition cls := true.
Definition anchor := Tail.Fr 30016699 48568040 3 false.
Definition lo := 5%nat.
Definition cnt := 19%nat.
Lemma offsets : (lo <= 5 /\ 24 <= lo + cnt)%nat. Proof. unfold lo,cnt. lia. Qed.
Lemma range : 29000000 <= Tail.p anchor <= 35200000 /\ 47000000 <= Tail.c anchor <= 56940000.
Proof. cbn. lia. Qed.
Lemma window_ok :
  forallb (fun j => Tail.accept anchor cls j false && Tail.accept anchor cls j true) (seq lo cnt) = true.
Proof. vm_check_eq. Qed.
End Data.

(* F(22313) 2^8840 is close to the scale, up to a power of w. *)
Module Place <: WordRunLocation.Place Data.
Definition h := 22313.
Definition r := 8840.
Definition lo := 932.
Definition hi := 935.
Definition res := 3.
Definition start0 := 30019499.
Definition start1 := 30019508.
Definition first0 := 30016687.
Definition first1 := 30016716.
Definition second0 := 48568020.
Definition second1 := 48568064.
Lemma signs : 0<=h /\ 0<=r /\ 0<=lo /\ 0<=hi<10000000 /\ 0<start0 /\ 0<start1.
Proof. unfold h,r,lo,hi,start0,start1. lia. Qed.
Lemma lower : first0*10000000<=start0*(10000000-hi) /\
  second0*100000000000000<=start0*(10000000-hi)*16180339.
Proof. unfold first0,second0,start0,hi. lia. Qed.
Lemma upper : start1*10000000<=first1*(10000000+lo) /\ start1*16180340<=second1*(10000000+lo).
Proof. unfold start1,first1,second1,lo. lia. Qed.
Lemma fits : 99999*Tail.p Data.anchor<=first0*100000 /\
  first1*100000+1<=100001*Tail.p Data.anchor /\
  99999*Tail.c Data.anchor<=second0*100000 /\
  second1*100000+1<=100001*Tail.c Data.anchor.
Proof. unfold first0,first1,second0,second1. cbn. lia. Qed.
Lemma class : Tail.idx Data.anchor mod 6 = res. Proof. reflexivity. Qed.
End Place.

Module Run := LocationM Machine Data Place.

(* With n = 500 and M = 2^(2n), take floor(M / sqrt(5)). *)
Definition root := chunks [
  0x00000000000000000000000000000000000000000000000000727c9716ff;
  0xb764d594a519c0252be9ae6d00dc9194a760ed9691c407204d6c3ba95cc6;
  0xad54ba97cc67b601be24c700ff9a3692d0768013344d88eb0e6c7af27c60;
  0x2abcac3c6fcfcc3567d892ccb2324f5b87a8ba4ee2d5cdeabed1eb98ccb1;
  0x8d5a927b16b9b7b47a4b2fb1ca056ec9721c71b77b2bb2344265e8696025
].

(* Number of two-step Fibonacci updates starting at h=22313. *)
Definition cycles := chunks [
  0x00000000000000000000000000000001156be38549b02ed483e8eacfa0bc;
  0xa972f2ae1b00ec6e486b26e4aac9bd78609b047a6ddd04a0833ed8c0539b;
  0x763c7d4322557be258b9b58e31dcc32747c286a704b1788cbd69040ca683;
  0x5aafe81ed35c5359a6935d6ae6e4cd7db6d850f7f759ab16169f3a710ab9
].

Definition tm := Eval compute in Machine.tm.
Theorem halt : halts tm c0.
Proof.
  apply (Run.check_ok (Z.to_nat 500) root cycles). vm_check_eq.
Qed.
