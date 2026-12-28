(* Christmas BB6 list, representatives 254 (92364) and 231 (81504).
   The symmetry is documented in busy-beaver-explorer. Here we isolate
   a common word evolution, including the small-reserve boundary cases. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Ascii String Lia Arith.Wf_nat.
Close Scope sym.
Local Open Scope nat_scope.

Module Twins.
Definition tm := Eval compute in
 (TM_from_str "1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD").
Definition other := Eval compute in
 (TM_from_str "1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB").

Definition rename q := match q with
 | A => C | B => D | C => E | D => A | E => B | F => F end.
Definition back q := match q with
 | A => D | B => E | C => A | D => B | E => C | F => F end.
Lemma mirror : Perm (flip other) tm rename.
Proof.
 split; intros [] []; cbn; intros; match goal with H : _ = _ |- _ =>
   try discriminate H; inversion H; reflexivity end.
Qed.
Lemma reverse_mirror : Perm (flip tm) other back.
Proof.
 split; intros [] []; cbn; intros; match goal with H : _ = _ |- _ =>
   try discriminate H; inversion H; reflexivity end.
Qed.
Lemma symmetry : halts other c0 <-> halts tm (C;; tape0).
Proof.
 split; intro H; apply flip_halts in H.
 - exact (perm_halts _ _ _ A tape0 mirror H).
 - exact (perm_halts _ _ _ C tape0 reverse_mirror H).
Qed.

Ltac raw count :=
  let k := eval compute in (Nat.pred count) in
  apply multistep_progress with (n:=k);
  apply multistep_c_spec; reflexivity.
Ltac call n h :=
  eapply progress_trans; [ | eapply progress_trans; [exact h | ] ];
  [raw n | ].

Fixpoint ones (n:nat) : side :=
  match n with 0 => 0inf%sym | S k => S1 >> ones k end.
Definition edge (x:side) n := x <{{C}} (S0 >> ones n).
Lemma seed254 : (C;; tape0) -[tm]->> 9 / edge 0inf%sym 3.
Proof. apply multistep_c_spec; cbn; try reflexivity; try solve_const0_eq. Qed.
Lemma seed231 : c0 -[tm]->> 14 / edge 0inf%sym 4.
Proof. apply multistep_c_spec; cbn; try reflexivity; try solve_const0_eq. Qed.

(* At entry the nearest cell comes first. On return D has already
   written a zero. Keep that fixed cell implicit in its payload. *)
Inductive reply := ra | rf | rd.
Definition exit_state s := match s with ra => A | rf => F | rd => D end.
Definition written s (z:side) := match s with rd => S0 >> z | _ => z end.
Definition after s z (r:side) := written s z {{(exit_state s)}}> r.
Definition turn s := match s with ra => rf | rf => rd | rd => ra end.
Definition put s (z:side) := match s with
 | ra => S0 >> S1 >> z | rf => S1 >> z | rd => S0 >> S1 >> S0 >> z end.
Lemma turn_ok s z r :
 after s z (S0 >> S1 >> r) -[tm]->+ after (turn s) (put s z) r.
Proof. destruct s; raw 2. Qed.

Inductive scan : side -> reply -> side -> Prop :=
| zero x : scan (S0 >> S0 >> x) ra (S0 >> S1 >> x)
| oneA x y : scan x ra y -> scan (S1 >> x) ra (S1 >> y)
| oneF x y : scan x rf y -> scan (S1 >> x) rd y
| oneD x y s z : scan x rd y -> scan y s z ->
     scan (S1 >> x) (turn s) (put s z)
| pair x s z : scan (S0 >> x) s z ->
     scan (S0 >> S1 >> S1 >> x) (turn s) (put s z)
| middleA x y : scan x ra y ->
     scan (S0 >> S1 >> S0 >> x) rd (S0 >> S1 >> y)
| middleF x y s z : scan x rf y -> scan (S1 >> y) s z ->
     scan (S0 >> S1 >> S0 >> x) (turn s) (put s z)
| middleD x y : scan x rd y ->
     scan (S0 >> S1 >> S0 >> x) ra (S1 >> S0 >> S1 >> S0 >> y).

Lemma scan_ok x s z : scan x s z ->
 forall r, x <{{C}} r -[tm]->+ after s z r.
Proof.
 intro H; induction H; intro r.
 - raw 3.
 - call 1 (IHscan (S1 >> r)). raw 1.
 - call 1 (IHscan (S1 >> r)). raw 1.
 - call 1 (IHscan1 (S1 >> r)).
   call 2 (IHscan2 (S0 >> S1 >> r)). apply turn_ok.
 - call 6 (IHscan (S0 >> S1 >> r)). apply turn_ok.
 - call 3 (IHscan (S0 >> S1 >> S1 >> r)). raw 3.
 - call 3 (IHscan1 (S0 >> S1 >> S1 >> r)).
   call 4 (IHscan2 (S0 >> S1 >> r)). apply turn_ok.
 - call 3 (IHscan (S0 >> S1 >> S1 >> r)). raw 3.
Qed.

Lemma smaller {c d n} (H:halts_in tm c n) (R:c -[tm]->+ d) :
 exists k, k<n /\ halts_in tm d k.
Proof.
 destruct (progress_multistep _ _ _ R) as [m M].
 pose proof (within_halt _ _ _ _ _ H M) as L.
 exists (n - S m); split; [lia | exact (preceeds_halt _ _ _ _ _ H M L)].
Qed.

(* If a scan never returns, it cannot halt in the middle either. *)
Lemma scan_complete n :
 forall x r, halts_in tm (x <{{C}} r) n -> exists s z, scan x s z.
Proof.
 induction n as [n IH] using lt_wf_ind. intros [b x] r H. destruct b.
 - destruct x as [b x]. destruct b.
   + eexists; eexists; apply zero.
   + destruct x as [b x]. destruct b.
     * assert (R: (S0 >> S1 >> S0 >> x) <{{C}} r -[tm]->+
                   x <{{C}} (S0 >> S1 >> S1 >> r)) by raw 3.
       destruct (smaller H R) as [k [L T]].
       destruct (IH k L x _ T) as [[] [z J]].
       -- eexists; eexists; apply middleA; exact J.
       -- pose proof (scan_ok _ _ _ J (S0 >> S1 >> S1 >> r)) as U.
          assert (V: after rf z (S0 >> S1 >> S1 >> r) -[tm]->+
                        (S1 >> z) <{{C}} (S0 >> S1 >> r)) by raw 4.
          destruct (smaller T (progress_trans _ _ _ _ U V)) as [m [P W]].
          destruct (IH m (ltac:(lia)) (S1 >> z) _ W) as [s [u K]].
          eexists; eexists; eapply middleF; eassumption.
       -- eexists; eexists; apply middleD; exact J.
     * assert (R: (S0 >> S1 >> S1 >> x) <{{C}} r -[tm]->+
                    (S0 >> x) <{{C}} (S0 >> S1 >> r)) by raw 6.
       destruct (smaller H R) as [k [L T]].
       destruct (IH k L (S0 >> x) _ T) as [s [z J]].
       eexists; eexists; apply pair; exact J.
 - assert (R: (S1 >> x) <{{C}} r -[tm]->+ x <{{C}} (S1 >> r)) by raw 1.
   destruct (smaller H R) as [k [L T]].
   destruct (IH k L x _ T) as [[] [z J]].
   + eexists; eexists; apply oneA; exact J.
   + eexists; eexists; apply oneF; exact J.
   + pose proof (scan_ok _ _ _ J (S1 >> r)) as U.
     assert (V: after rd z (S1 >> r) -[tm]->+ z <{{C}} (S0 >> S1 >> r)) by raw 2.
     destruct (smaller T (progress_trans _ _ _ _ U V)) as [m [P W]].
     destruct (IH m (ltac:(lia)) z _ W) as [s [u K]].
     eexists; eexists; eapply oneD; eassumption.
Qed.

(* Climb and return across an arbitrarily large reserve. *)
Lemma climb n : forall l, l {{A}}> ones n -[tm]->+ l <{{C}} ones (S n).
Proof.
 induction n as [|n IH]; intro l.
 - apply multistep_progress with (n:=2); apply multistep_c_spec; solve_const0_eq.
 - call 1 (IH (S1 >> l)). raw 1.
Qed.
Lemma actionA x y k (H:scan x ra y) :
 edge x (S (S (S k))) -[tm]->+ edge (S0 >> S1 >> y) (S k).
Proof. eapply progress_trans; [exact (scan_ok _ _ _ H _) | raw 5]. Qed.
Lemma actionF x y k (H:scan x rf y) :
 edge x (S (S k)) -[tm]->+ edge (S1 >> y) (S k).
Proof. eapply progress_trans; [exact (scan_ok _ _ _ H _) | raw 4]. Qed.
Lemma actionD x y k (H:scan x rd y) :
 edge x (S k) -[tm]->+ edge y (S (S (S k))).
Proof.
 eapply progress_trans; [exact (scan_ok _ _ _ H _) | ].
 call 2 (climb k (S0 >> S1 >> S0 >> y)). raw 3.
Qed.

Lemma stopA x y (H:scan x ra y) : halts tm (edge x 2).
Proof.
 eapply halts_evstep; [ | apply progress_evstep; exact (scan_ok _ _ _ H _) ].
 eapply halts_evstep; [ | apply progress_evstep; raw 4 ].
 apply halted_halts. reflexivity.
Qed.
Lemma stopF x y (H:scan x rf y) : halts tm (edge x 1).
Proof.
 eapply halts_evstep; [ | apply progress_evstep; exact (scan_ok _ _ _ H _) ].
 eapply halts_evstep; [ | apply progress_evstep; raw 3 ].
 apply halted_halts. reflexivity.
Qed.
Lemma escapeA x y (H:scan x ra y) : ~ halts tm (edge x 1).
Proof.
 rewrite (halts_evstep_iff _ _ _ (progress_evstep _ _ _ (scan_ok _ _ _ H (S0 >> ones 1)))).
 assert (R:after ra y (S0 >> ones 1) -[tm]->+
               (S1 >> S0 >> S1 >> y) {{F}}> 0inf%sym) by raw 3.
 rewrite (halts_evstep_iff _ _ _ (progress_evstep _ _ _ R)).
 apply (progress_nonhalt_simple tm side (fun l => l {{F}}> 0inf%sym)).
 intro l. exists (S1 >> l). raw 1.
Qed.

(* Finite exact certificate for the return. Hides an entirely arbitrary tail.
   Failure to read a bit, insufficient fuel and depleted reserve all reject. *)
Inductive word := hole | o (x:word) | i (x:word).
Fixpoint plug w (t:side) := match w with
 | hole => t | o x => S0 >> plug x t | i x => S1 >> plug x t end.
Definition turn_word r := match r with
 | None => None
 | Some (ra,z) => Some (rf,o(i z))
 | Some (rf,z) => Some (rd,i z)
 | Some (rd,z) => Some (ra,o(i(o z))) end.
Fixpoint read (fuel:nat) w : option (reply * word) :=
 match fuel with 0 => None | S f =>
 match w with
 | o (o x) => Some (ra, o (i x))
 | i x => match read f x with
     | None => None
     | Some (ra,z) => Some (ra,i z)
     | Some (rf,z) => Some (rd,z)
     | Some (rd,z) => turn_word (read f z) end
 | o (i (i x)) => turn_word (read f (o x))
 | o (i (o x)) => match read f x with
     | None => None
     | Some (ra,z) => Some (rd,o(i z))
     | Some (rf,z) => turn_word (read f (i z))
     | Some (rd,z) => Some (ra,i(o(i(o z)))) end
 | _ => None
 end end.

Lemma turn_word_ok a t r z :
 (forall s y, a = Some (s,y) -> scan r s (plug y t)) ->
 turn_word a = Some z ->
 exists s u, scan r s u /\ turn s = fst z /\ put s u = plug (snd z) t.
Proof.
 destruct a as [[[] y]|]; cbn; intros H E; try discriminate;
 inversion E; subst; cbn; eexists; eexists;
 (split; [eapply H; reflexivity | split; reflexivity]).
Qed.
Lemma read_ok f t :
 forall x s y, read f x = Some (s,y) -> scan (plug x t) s (plug y t).
Proof.
 induction f as [|f IH]; [intros; discriminate|].
 intros [|[|x|[|x|x]]|x] s y; cbn [read]; try discriminate.
 - intro E; inversion E; subst; apply zero.
 - destruct (read f x) as [[[] z]|] eqn:H; try discriminate;
   intro E; pose proof (IH _ _ _ H) as J.
   + inversion E; subst; apply middleA; exact J.
   + destruct (turn_word_ok _ t _ _ (IH (i z)) E) as [u [v [K [P Q]]]].
     cbn in P,Q. rewrite <- P, <- Q. eapply middleF; eassumption.
   + inversion E; subst; apply middleD; exact J.
 - intro E. destruct (turn_word_ok _ t _ _ (IH (o x)) E) as [u [v [K [P Q]]]].
   cbn in P,Q. rewrite <- P, <- Q. apply pair; exact K.
 - destruct (read f x) as [[[] z]|] eqn:H; try discriminate;
   intro E; pose proof (IH _ _ _ H) as J.
   + inversion E; subst; apply oneA; exact J.
   + inversion E; subst; apply oneF; exact J.
   + destruct (turn_word_ok _ t _ _ (IH z) E) as [u [v [K [P Q]]]].
     cbn in P,Q. rewrite <- P, <- Q. eapply oneD; eassumption.
Qed.

Definition act w n : option (word * nat) :=
 match read 1024 w, n with
 | Some (ra,z), S(S(S k)) => Some (o(i z),S k)
 | Some (rf,z), S(S k) => Some (i z,S k)
 | Some (rd,z), S k => Some (z,S(S(S k)))
 | _,_ => None end.
Definition at_word w n t b := edge (plug w t) (n+b).
Lemma act_ok w n u m t b :
 act w n = Some (u,m) ->
 at_word w n t b -[tm]->+ at_word u m t b.
Proof.
 unfold act,at_word. destruct (read 1024 w) as [[[] z]|] eqn:H; try discriminate;
 pose proof (read_ok 1024 t _ _ _ H) as J.
 - destruct n as [|[|[|k]]]; try discriminate.
   intro E; inversion E; subst; apply actionA; exact J.
 - destruct n as [|[|k]]; try discriminate.
   intro E; inversion E; subst; apply actionF; exact J.
 - destruct n as [|k]; try discriminate.
   intro E; inversion E; subst; apply actionD; exact J.
Qed.
Fixpoint run (k:nat) w n :=
 match k with
 | 0 => act w n
 | S f => match act w n with
    | Some (v,p) => run f v p
    | None => None end
 end.
Lemma run_ok k w n u m t b :
 run k w n = Some (u,m) ->
 at_word w n t b -[tm]->+ at_word u m t b.
Proof.
 revert w n. induction k as [|k IH]; intros w n.
 - apply act_ok.
 - cbn [run]. destruct (act w n) as [[v p]|] eqn:H; try discriminate.
   intro E. eapply progress_trans; [eapply act_ok; exact H | apply IH; exact E].
Qed.
Fixpoint prefix (w v:word) := match w with
 | hole => v | o x => o(prefix x v) | i x => i(prefix x v) end.
Lemma plug_prefix w v t : plug (prefix w v) t = plug w (plug v t).
Proof. induction w; cbn; congruence. Qed.

Fixpoint chars (s:string) := match s with
 | EmptyString => hole
 | String c rest => if Ascii.eqb c "1"%char then i(chars rest) else o(chars rest)
 end.
Definition key := chars
 "10101001101110101010111010011101001011010111101110100111101010101100101101101001110101010110101010011011111101001110100".
Definition added := chars "1010110111010011101001101".
(* run 102 performs 103 actions. 50 of these are of type D. *)
Lemma local_return : run 102 key 3 = Some (prefix key added,28).
Proof. vm_compute. reflexivity. Qed.
Lemma loop t b :
 at_word key 3 t b -[tm]->+ at_word key 3 (plug added t) (25+b).
Proof.
 pose proof (run_ok _ _ _ _ _ t b local_return) as H.
 unfold at_word in *. rewrite plug_prefix in H. exact H.
Qed.
Theorem trapped t b : ~ halts tm (at_word key 3 t b).
Proof.
 apply (progress_nonhalt_simple tm (side*nat)
        (fun p => at_word key 3 (fst p) (snd p)) (t,b)).
 intros [u k]. exists (plug added u,25+k). apply loop.
Qed.
Definition visit (x:side) n := x <{{C}} ones n.
Definition entry t := S0 >> S1 >> S0 >> plug key t.
Theorem forever t k : ~ halts tm (visit (entry t) (S k)).
Proof.
 assert (R:visit (entry t) (S k) -[tm]->+ at_word key 3 t k) by raw 3.
 rewrite (halts_evstep_iff _ _ _ (progress_evstep _ _ _ R)).
 apply trapped.
Qed.
Print Assumptions forever.
Print Assumptions symmetry.
Print Assumptions trapped.
End Twins.
