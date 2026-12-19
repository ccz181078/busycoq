(* BB(2,5) #25. Based on the checkpoint language in Google DeepMind's
   cryptids/BusyBeaver/BB25/NonHalt/M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.
   Original work copyright (c) 2026 Google LLC, Apache License 2.0.
   Modified: use the word automaton only as a classifier for one-sided FAR.
   No macro transitions, credit bounds or closure witnesses are assumed. *)
From BusyCoq Require Import Individual25 CTL HashTable Helper.
From BusyCoq Require Eqb.
From Coq Require Import List String Ascii ZArith PrimInt63.
Require Uint63.
Import ListNotations.
Set Default Goal Selector "!".

Module TM25.
Local Open Scope list_scope.
Definition tm := Eval compute in (TM_from_str "1RB2LB3LA0RA1LB_2LA4RA3RB3LA---").
Module DH := DHTMFromTM BB25.
Module D := DH.DHTM.

(* At the east frontier the scanned half-tape is blank. FAR starts
   on blanks, so first print the other half-tape, far end first.
   Use the mirror so that the DFA reads the west tape. *)
Definition west :=
  match D.DH_cconfig_steps tm D.cc0 3859957%N with
  | inl (l,_,_,_) => l
  | _ => []
  end.

Module Boot <: DHTM.Ctx.
Definition Sym := BB25.Sym.
Definition s0 := S0.
Definition sym_eqb := BB25.sym_eqb.
Definition sym_eqb_spec := BB25.sym_eqb_spec.
Definition sym_hash := BB25.sym_hash.
Definition Q := (list Sym * BB25.Q)%type.
Definition q0 := (rev_append west [],B).
Definition q_eqb := Eqb.prod_eqb (Eqb.list_eqb sym_eqb) BB25.q_eqb.
Lemma q_eqb_spec a b : Bool.reflect (a=b) (q_eqb a b).
Proof. apply Eqb.prod_eqb_spec;[intros;apply Eqb.list_eqb_spec,sym_eqb_spec|apply BB25.q_eqb_spec]. Qed.
Import HashConcat.
Definition q_hash '(w,q) := list_hash sym_hash w ## BB25.q_hash q.
End Boot.

Module WestDFA <: CTLCtx Uint63_K Boot.
Local Open Scope string_scope.
Local Open Scope uint63_scope.
Local Notation int := Uint63.int.
Local Infix "+" := Uint63.add : uint63_scope.
Local Infix "*" := Uint63.mul : uint63_scope.
Local Infix "=?" := Uint63.eqb : uint63_scope.

(* Read from the west end towards the head. Start from the regular
   grammar of left checkpoints, forgetting credits and call contracts.
   Append (131313131301313130130)*, take the prefix closure, determinize
   and minimize. Contract the paths between branch points into words.
   Row 0 is the start, row 180 the sweep loop. Each pair is a path
   label and its destination. The grammar is not needed for verification. *)
Definition arcs : list (list (string*int)) := [
  [("0",0);("1313",1)];  [("1313",2);("3301313",3)];
  [("0013",4);("131313",7)];  [("013130",12);("13",5)];
  [("01313",11);("13",6)];  [("013",10);("13",8)];
  [("0131313013",18);("13",9)];  [("0131313",15);("13013",14)];
  [("013131313",20);("13013",14)];  [("013131313",21);("13013",14)];
  [("1313013",18);("33",13)];  [("013013",14);("1301313013",26)];
  [("013131313",24);("13013",14)];  [("013013",14);("1301313013",29)];
  [("01313",19);("13",16)];  [("0013",14);("131313",23)];
  [("01313",23);("13",17)];  [("0131313013",37);("1313",28)];
  [("01313",19);("13",22)];  [("01313",28);("130131313",28)];
  [("013130",17);("13",25)];  [("01313",32);("13",27)];
  [("01313",23);("13",23)];  [("0131313013",42);("1313",28)];
  [("01313",34);("13",22)];  [("013",31);("13",23)];
  [("01313",35);("13",22)];  [("013131313",28);("13",23)];
  [("01313",36);("13",30)];  [("01313",38);("13",22)];
  [("01313",39);("13",33)];  [("131313",28);("33",19)];
  [("01313",28);("1301313",43)];  [("0131313013",41);("1313",41)];
  [("01313",28);("130131313",53)];  [("01313",28);("130131313",54)];
  [("01313",41);("130131313",55)];  [("01313",47);("13",40)];
  [("01313",28);("130131313",59)];  [("0131313013",41);("1313",48)];
  [("01313",39);("13",44)];  [("01313",52);("13",45)];
  [("01313",36);("13",46)];  [("0013",37);("131313",33)];
  [("0131313013",69);("1313",41)];  [("01313",57);("13",49)];
  [("01313",39);("13",50)];  [("01313",41);("130131313",68)];
  [("01313",52);("13",51)];  [("013131313",62);("13013",62)];
  [("0131313013",77);("1313",41)];  [("01313",57);("13",56)];
  [("013013",62);("1301313013",62)];  [("013130",44);("13",58)];
  [("01313",65);("13",60)];  [("01313",52);("13",61)];
  [("013131313",78);("13013",62)];  [("013131313",79);("13013",62)];
  [("013",64);("13",33)];  [("01313",71);("13",30)];
  [("013131313",48);("13",33)];  [("013",66);("13",63)];
  [("01313",76);("13",67)];  [("013131313",88);("13013",62)];
  [("131313",48);("33",70)];  [("01313",41);("1301313",82)];
  [("13",72);("33013013",87)];  [("01313",80);("13",73)];
  [("01313",52);("13",74)];  [("01313",81);("13",75)];
  [("01313",41);("130131313",95)];  [("01313",41);("130131313",96)];
  [("0131313",90);("13013",62)];  [("013131313",99);("13013",85)];
  [("01313",72);("13",63)];  [("01313",86);("13",49)];
  [("013013",85);("1301313013",109)];  [("01313",89);("13",75)];
  [("01313",76);("13",83)];  [("01313",76);("13",84)];
  [("013131313",111);("13013",85)];  [("013013",87);("13013",97)];
  [("0013",69);("131313",63)];  [("01313",101);("13",73)];
  [("013",94);("13",73)];  [("01313",103);("13",91)];
  [("013131313",124);("13013",62)];  [("01313",108);("13",92)];
  [("01313",76);("13",93)];  [("013013",87);("1301313013",62)];
  [("0013",87);("13",98)];  [("013",104);("13",100)];
  [("01313",115);("13",73)];  [("01313",116);("13",73)];
  [("13",102);("33013013",129)];  [("01313",52);("13",105)];
  [("013130",49);("13",106)];  [("0131313131301313130130",180);("13013",62)];
  [("01313",119);("13",107)];  [("01313",122);("13",110)];
  [("013",114);("1313",117)];  [("013131313",137);("13013",85)];
  [("0131313",132);("13013",85)];  [("01313",117);("13",112)];
  [("01313",125);("13",113)];  [("01313",128);("13",63)];
  [("013",118);("13",63)];  [("013",120);("13",73)];
  [("013013",129);("1301313013",109)];  [("01313",122);("13",91)];
  [("013",104);("13",113)];  [("01313",133);("13",121)];
  [("0131313",140);("13",123)];  [("013",126);("1313",117)];
  [("01313130130",180);("1313013",141)];  [("013131313",148);("13013",85)];
  [("013131313",138);("13013",85)];  [("01313",136);("13",127)];
  [("13",97);("33",81)];  [("0",73);("1301313013",109)];
  [("13",102);("33",108)];  [("013",134);("13",113)];
  [("01313",117);("13",130)];  [("013130",180);("1301313130130",180)];
  [("01313",76);("13",131)];  [("01301313130130",180);("13",180)];
  [("01313130130",180);("1313013",150)];  [("01313",142);("13",135)];
  [("013131313",98);("13013",62)];  [("01313",144);("13",91)];
  [("0131313",140);("13013130",180)];  [("01313",102);("13",73)];
  [("0013",129);("13",138)];  [("01313",117);("13",139)];
  [("01313",149);("13",113);("3301313",117)];  [("0131313013",147);("1313",147)];
  [("01313",147);("130131313",55)];  [("01313",154);("13",121)];
  [("01313",155);("13",143)];  [("0131313",161);("13013130",180)];
  [("01313",157);("13",145)];  [("01313",159);("13",146)];
  [("0131313013",147);("1313",48)];  [("013",156);("13",113)];
  [("01313",117);("13",151)];  [("013",158);("13",152)];
  [("01313",142);("13",153)];  [("01313",162);("13",45)];
  [("01313",163);("13",110)];  [("0",123);("13",180)];
  [("01313",136);("13",146)];  [("0131313",166);("13",123)];
  [("0131313013",147);("1313",41)];  [("0131313013",69);("1313",147)];
  [("01313",117);("13",160)];  [("0",100);("13",160)];
  [("01313",149);("13",113);("33",144)];  [("01313",147);("130131313",173)];
  [("13",142);("3301313",41)];  [("01313",147);("130131313",68)];
  [("01313",167);("13013",168)];  [("01313",169);("13",164)];
  [("013013",62);("13013",97)];  [("01313",117);("13",165)];
  [("013",170);("13",152)];  [("0131313",175);("13013130",180)];
  [("01313",136);("13",171)];  [("0013",141);("13",161)];
  [("130",180);("33130130",180)];  [("0",153);("1301313",176)];
  [("13",142);("33",172)];  [("01313",142);("13",152)];
  [("01313",147);("130131313",95)];  [("01313",177);("13",174)];
  [("013",178);("13",63)];  [("01313",179);("13",145)];
  [("0013",69);("13",173)];  [("0",49);("1301313013",62)];
  [("13",72);("33",81)];  [("01313",147);("1301313",176)];
  [("131313131301313130130",180)]].

(* A pending word is a ternary number, least significant digit first,
   with terminator 1. The low byte is the destination, 255 is dead.
   The five symbols nearest the head are stored literally. *)
Fixpoint encode s : int :=
  match s with
  | EmptyString => 1
  | String a t => (match nat_of_ascii a with 48%nat=>0 | 49%nat=>1 | _=>2 end) + 3*encode t
  end.
Definition graph := map (map (fun '(w,j)=>(encode w,j))) arcs.
Definition advance (x b:int) :=
  let dst := Uint63.land x 255 in
  let pending := Uint63.add 1 (Uint63.lsr x 8) in
  let digit := if b =? 3 then 2 else b in
  let take u := Uint63.eqb (Uint63.mod u 3) digit in
  let pack u j := Uint63.lsl (Uint63.sub (Uint63.div u 3) 1) 8 + j in
  if b =? 2 then 255 else
  if pending =? 1 then
    match find (fun e=>take (fst e)) (nth (Z.to_nat (Uint63.to_Z dst)) graph []) with
    | Some (u,j) => pack u j
    | None => 255
    end
  else if take pending then pack pending dst else 255.
Definition config_t := unit.
Definition global_state_t := unit.
Definition global_state_init (x:unit) := x.
Definition dfa_state_0 : int := 0.
Definition dfa_trans (x:int) (b:Boot.Sym) (_:dir) (s:unit) :=
  let y := advance (Uint63.lsr x 15) (Uint63.land (Uint63.lsr x 12) 7) in
  (Uint63.lsl y 15 + Uint63.land (8*x) 32767 +
    (match b with S0=>0 | S1=>1 | S2=>2 | S3=>3 | S4=>4 end),s).
End WestDFA.
Module Check := FAR Uint63_K Boot WestDFA.

Module E := Check.TM.

Definition turn := @option_map (Sym * dir * Q) (Sym * dir * Boot.Q)
  (fun '(b,d,p)=>(b,dir_rev d,([],p))).
Definition boot : E.TM := fun '((w,q),s) =>
  match w with
  | b::t => Some (b,L,(t,q))
  | [] => turn (tm (q,s))
  end.

Definition lift (c:D.DH_config) : E.DH_config :=
  let '(l,r,q,d):=c in (l,r,([],q),dir_rev d).
Lemma lift_halt c : D.halts tm c -> E.halts boot (lift c).
Proof.
  intros [n [e [M H]]]. exists n,(lift e). split.
  - clear H. induction M;[constructor|].
    eapply E.multistep_S;[|exact IHM].
    destruct H;destruct sgn;cbn [lift dir_rev];
      (apply E.step_through || apply E.step_back);exact (f_equal turn H).
  - destruct e as [[[l [s r]] q] d]. cbn [D.halted] in H.
    exact (f_equal turn H).
Qed.

Lemma start n m :
  D.DH_cconfig_steps tm D.cc0 n=inl (west,[],B,R) ->
  E.DH_cconfig_steps boot E.cc0 m=inl (west,[],([],B),L) ->
  ~E.halts boot E.c0 -> ~halts tm c0.
Proof.
  intros W U F. rewrite halts_halts'. apply DH.map_nonhalt.
  rewrite <- D.halts_halts'.
  pose proof (D.DH_cconfig_steps_spec tm D.cc0 n) as H.
  rewrite W in H.
  eapply D.evstep_nonhalt;[|exact H].
  intros K. apply lift_halt in K. apply F.
  pose proof (E.DH_cconfig_steps_spec boot E.cc0 m) as J.
  rewrite U in J.
  destruct (E.evstep_multistep J) as [i P], K as [j [e [M T]]].
  exists (i+j)%nat,e. split;[eapply E.multistep_trans;eauto|exact T].
Qed.

Theorem nonhalt: ~halts tm c0.
Proof.
  apply (start 3859957%N 2863%N);[native_check_eq|native_check_eq|].
  apply (Check.FAR_decide_nonhalt_spec boot tt 65536%N 400000%N 200000%N).
  native_check_eq.
Qed.

End TM25.
