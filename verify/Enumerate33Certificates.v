From Coq Require Import List String.
From BusyCoq Require Import Individual33 Enumerate33Proof EnumerateInstance Enumerate33Reduction.
From BusyCoq Require BB33_400 BB33_494 BB33_543 CTL3x3v1 CTLCert3x3
  Ind3x3v1 Ind3x3v2 LongLoop3x3v1 Loop4_3x3 RRBA3x3v1 RRBA3x3v2 RWLAcc_3x3 RWLAcc3x3Haltv1.
Import ListNotations Enumerate33Proof.Enumerate33Proof.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module L := LongLoop3x3v1.LongLoop62.TM.Enumerate.Permute.Flip.Compute.TM.
Module B := RRBA3x3v2.RRBA33.TM.

Local Lemma run_IL tm n x y : I.multistep tm n x y -> L.multistep tm n x y.
Proof. revert tm n x y. cast_run L.multistep_0 L.multistep_S (@L.step_left) (@L.step_right). Qed.

Local Lemma long_nonhalt tm : ~ L.halts tm L.c0 -> ~ I.halts tm I.c0.
Proof. intros H (n & x & Hr & Hh). apply H. exists n,x. split; auto using run_IL. Qed.

Local Lemma run_IB tm n x y : I.multistep tm n x y -> B.multistep tm n x y.
Proof. revert tm n x y. cast_run B.multistep_0 B.multistep_S (@B.step_left) (@B.step_right). Qed.

Local Lemma rrba_nonhalt tm : ~ B.halts tm B.c0 -> ~ I.halts tm I.c0.
Proof. intros H (n & x & Hr & Hh). apply H. exists n,x. split; auto using run_IB. Qed.

Local Definition from_mirror s tm (H : ~ I.halts tm I.c0)
    (E : forall h, U.P.E.Permute.Flip.flip (TM_from_str s) h = tm h) : Certificate :=
  from_nonhalt s (nonhalt_mirror s tm E H).

Local Notation "'nh' H" := (from_nonhalt _ H) (at level 10, H at level 0).
Local Notation "'ih' H" := (from_ind _ H) (at level 10, H at level 0).
Local Notation "'rh' H" := (from_halt _ _ H ltac:(reflexivity)) (at level 10, H at level 0).
Local Notation "'rn' H" := (from_nonhalt _ (rwl_nonhalt _ H)) (at level 10, H at level 0).
Local Notation "'bn' H" := (from_nonhalt _ (rrba_nonhalt _ H)) (at level 10, H at level 0).
Local Notation "'mir' s H" := (from_mirror s _ H ltac:(intros [[] []]; reflexivity))
  (at level 10, s, H at level 0).

(* References to existing proofs. Only named tables and mirrors need a code
   here: for literal tables the code is inferred from the proof's type. *)
Definition certificates : list Certificate := [
  nh CTL3x3v1.nonhalt1; nh CTL3x3v1.nonhalt2; nh CTL3x3v1.nonhalt3; nh CTL3x3v1.nonhalt4; nh CTL3x3v1.nonhalt5;
  nh CTL3x3v1.nonhalt6; nh CTL3x3v1.nonhalt7; nh CTL3x3v1.nonhalt8; nh CTL3x3v1.nonhalt9; nh CTL3x3v1.nonhalt10;
  nh CTL3x3v1.nonhalt11; nh CTL3x3v1.nonhalt12; nh CTL3x3v1.nonhalt13; nh CTL3x3v1.nonhalt14;
  nh CTL3x3v1.nonhalt15; nh CTL3x3v1.nonhalt16; nh CTL3x3v1.nonhalt17; nh CTL3x3v1.nonhalt18;
  nh CTL3x3v1.nonhalt19; nh CTL3x3v1.nonhalt20; nh CTL3x3v1.nonhalt21; nh CTL3x3v1.nonhalt22;
  nh CTL3x3v1.nonhalt23; nh CTL3x3v1.nonhalt24; nh CTL3x3v1.nonhalt25; nh CTL3x3v1.nonhalt26;
  nh CTL3x3v1.nonhalt27; nh CTL3x3v1.nonhalt28; nh CTL3x3v1.nonhalt29; nh CTL3x3v1.nonhalt30;
  nh CTL3x3v1.nonhalt31; nh CTL3x3v1.nonhalt32; nh CTL3x3v1.nonhalt33; nh CTL3x3v1.nonhalt34;
  nh CTL3x3v1.nonhalt35; nh CTL3x3v1.nonhalt36; nh CTL3x3v1.nonhalt37; nh CTL3x3v1.nonhalt38;
  nh CTL3x3v1.nonhalt39; nh CTL3x3v1.nonhalt40; nh CTL3x3v1.nonhalt41; nh CTL3x3v1.nonhalt42;
  nh CTL3x3v1.nonhalt43; nh CTL3x3v1.nonhalt44; nh CTL3x3v1.nonhalt45; nh CTL3x3v1.nonhalt46;
  nh CTL3x3v1.nonhalt47; nh CTL3x3v1.nonhalt48; nh CTL3x3v1.nonhalt49; nh CTL3x3v1.nonhalt50;
  nh CTL3x3v1.nonhalt51; nh CTL3x3v1.nonhalt52; nh CTL3x3v1.nonhalt53; nh CTL3x3v1.nonhalt54;
  nh CTL3x3v1.nonhalt55; nh CTL3x3v1.nonhalt56; nh CTL3x3v1.nonhalt57; nh CTL3x3v1.nonhalt58;
  nh CTL3x3v1.nonhalt59; nh CTL3x3v1.nonhalt60; nh CTL3x3v1.nonhalt61; nh CTL3x3v1.nonhalt62;
  nh CTL3x3v1.nonhalt63; nh CTL3x3v1.nonhalt64; nh CTL3x3v1.nonhalt65; nh CTL3x3v1.nonhalt66;
  nh CTL3x3v1.nonhalt67; nh CTL3x3v1.nonhalt68; nh CTL3x3v1.nonhalt69; nh CTL3x3v1.nonhalt70;
  nh CTL3x3v1.nonhalt71; nh CTL3x3v1.nonhalt72; nh CTL3x3v1.nonhalt73; nh CTL3x3v1.nonhalt74;
  nh CTL3x3v1.nonhalt75; nh CTL3x3v1.nonhalt76; nh CTL3x3v1.nonhalt77; nh CTL3x3v1.nonhalt78;
  nh CTL3x3v1.nonhalt79; rh RWLAcc3x3Haltv1.tm1; rh RWLAcc3x3Haltv1.tm2; rh RWLAcc3x3Haltv1.tm3;
  rh RWLAcc3x3Haltv1.tm4; rh RWLAcc3x3Haltv1.tm5; rh RWLAcc3x3Haltv1.tm6; rh RWLAcc3x3Haltv1.tm7;
  rh RWLAcc3x3Haltv1.tm8; rh RWLAcc3x3Haltv1.tm9; rh RWLAcc3x3Haltv1.tm10; rh RWLAcc3x3Haltv1.tm11;
  rh RWLAcc3x3Haltv1.tm12; rh RWLAcc3x3Haltv1.tm13; rh RWLAcc3x3Haltv1.tm14; rh RWLAcc3x3Haltv1.tm15;
  rh RWLAcc3x3Haltv1.tm16; rh RWLAcc3x3Haltv1.tm17; rh RWLAcc3x3Haltv1.tm18; rh RWLAcc3x3Haltv1.tm19;
  rh RWLAcc3x3Haltv1.tm20; rh RWLAcc3x3Haltv1.tm21; rh RWLAcc3x3Haltv1.tm22; rh RWLAcc3x3Haltv1.tm23;
  nh RRBA3x3v1.tm1; nh RRBA3x3v1.tm2; nh RRBA3x3v1.tm3; nh RRBA3x3v1.tm4; nh RRBA3x3v1.tm5; nh RRBA3x3v1.tm6;
  nh RRBA3x3v1.tm7; nh RRBA3x3v1.tm8; nh RRBA3x3v1.tm9; nh RRBA3x3v1.tm10; nh RRBA3x3v1.tm11; nh RRBA3x3v1.tm12;
  nh RRBA3x3v1.tm13; nh RRBA3x3v1.tm14; nh RRBA3x3v1.tm15; nh RRBA3x3v1.tm16; nh RRBA3x3v1.tm17;
  nh RRBA3x3v1.tm18; nh RRBA3x3v1.tm19; nh RRBA3x3v1.tm20; nh RRBA3x3v1.tm21; nh RRBA3x3v1.tm22;
  nh RRBA3x3v1.tm23; nh RRBA3x3v1.tm24; nh RRBA3x3v1.tm25; nh RRBA3x3v1.tm26; nh RRBA3x3v1.tm27;
  nh RRBA3x3v1.tm28; nh RRBA3x3v1.tm29; nh RRBA3x3v1.tm30; nh RRBA3x3v1.tm31; nh RRBA3x3v1.tm32;
  nh RRBA3x3v1.tm33; nh RRBA3x3v1.tm34; nh RRBA3x3v1.tm35; nh RRBA3x3v1.tm36; nh RRBA3x3v1.tm37;
  nh RRBA3x3v1.tm38; nh RRBA3x3v1.tm39; nh RRBA3x3v1.tm40; nh RRBA3x3v1.tm41; nh RRBA3x3v1.tm42;
  nh RRBA3x3v1.tm43; nh RRBA3x3v1.tm44; nh RRBA3x3v1.tm45; nh RRBA3x3v1.tm46; nh RRBA3x3v1.tm47;
  nh RRBA3x3v1.tm48; nh RRBA3x3v1.tm49; nh RRBA3x3v1.tm50; nh RRBA3x3v1.tm51; nh RRBA3x3v1.tm52;
  nh RRBA3x3v1.tm53; nh RRBA3x3v1.tm54; nh RRBA3x3v1.tm55; nh RRBA3x3v1.tm56; nh RRBA3x3v1.tm57;
  nh RRBA3x3v1.tm58; nh RRBA3x3v1.tm59; nh RRBA3x3v1.tm60; nh RRBA3x3v1.tm61; nh RRBA3x3v1.tm62;
  nh RRBA3x3v1.tm63; nh RRBA3x3v1.tm64; nh RRBA3x3v1.tm65; nh RRBA3x3v1.tm66; nh RRBA3x3v1.tm67;
  nh RRBA3x3v1.tm68; nh RRBA3x3v1.tm69; nh RRBA3x3v1.tm70; nh RRBA3x3v1.tm71; nh RRBA3x3v1.tm72;
  nh RRBA3x3v1.tm73; nh RRBA3x3v1.tm74; nh RRBA3x3v1.tm75; nh RRBA3x3v1.tm76; nh RRBA3x3v1.tm77;
  nh RRBA3x3v1.tm78; nh RRBA3x3v1.tm79; nh RRBA3x3v1.tm80; nh RRBA3x3v1.tm81; nh RRBA3x3v1.tm82;
  nh RRBA3x3v1.tm83; nh RRBA3x3v1.tm84; nh RRBA3x3v1.tm85; nh RRBA3x3v1.tm86; nh RRBA3x3v1.tm87;
  nh RRBA3x3v1.tm88; nh RRBA3x3v1.tm89; nh RRBA3x3v1.tm90; nh RRBA3x3v1.tm91; nh RRBA3x3v1.tm92;
  nh RRBA3x3v1.tm93; nh RRBA3x3v1.tm94; nh RRBA3x3v1.tm95; nh RRBA3x3v1.tm96; nh RRBA3x3v1.tm97;
  nh RRBA3x3v1.tm98; nh RRBA3x3v1.tm99; nh RRBA3x3v1.tm100; nh RRBA3x3v1.tm101; nh RRBA3x3v1.tm102;
  nh RRBA3x3v1.tm103; nh RRBA3x3v1.tm104; nh RRBA3x3v1.tm105; nh RRBA3x3v1.tm106; nh RRBA3x3v1.tm107;
  nh RRBA3x3v1.tm108; nh RRBA3x3v1.tm109; nh RRBA3x3v1.tm110; nh RRBA3x3v1.tm111; nh RRBA3x3v1.tm112;
  nh RRBA3x3v1.tm113; nh RRBA3x3v1.tm114; nh RRBA3x3v1.tm115; nh RRBA3x3v1.tm116; nh RRBA3x3v1.tm117;
  nh RRBA3x3v1.tm118; nh RRBA3x3v1.tm119; nh RRBA3x3v1.tm120; nh RRBA3x3v1.tm121; nh RRBA3x3v1.tm122;
  nh RRBA3x3v1.tm123; nh RRBA3x3v1.tm124; nh RRBA3x3v1.tm125; nh RRBA3x3v1.tm126; nh RRBA3x3v1.tm127;
  nh RRBA3x3v1.tm128; nh RRBA3x3v1.tm129; nh RRBA3x3v1.tm130; bn RRBA3x3v2.tm1; bn RRBA3x3v2.tm2;
  bn RRBA3x3v2.tm3; bn RRBA3x3v2.tm4; bn RRBA3x3v2.tm5; ih Ind3x3v1.tm1; ih Ind3x3v1.tm2; ih Ind3x3v1.tm3;
  ih Ind3x3v1.tm4; ih Ind3x3v1.tm5; ih Ind3x3v1.tm6; ih Ind3x3v1.tm7; ih Ind3x3v1.tm8; ih Ind3x3v1.tm9;
  ih Ind3x3v1.tm10; ih Ind3x3v1.tm11; ih Ind3x3v1.tm12; ih Ind3x3v1.tm13; ih Ind3x3v1.tm14; ih Ind3x3v1.tm15;
  ih Ind3x3v1.tm16; ih Ind3x3v1.tm17; ih Ind3x3v1.tm18; ih Ind3x3v1.tm19; ih Ind3x3v1.tm20; ih Ind3x3v1.tm21;
  ih Ind3x3v1.tm22; ih Ind3x3v1.tm23; ih Ind3x3v1.tm24; ih Ind3x3v2.tm1; ih Ind3x3v2.tm2; ih Ind3x3v2.tm3;
  ih Ind3x3v2.tm4; ih Ind3x3v2.tm5; ih Ind3x3v2.tm6; ih Ind3x3v2.tm7; ih Ind3x3v2.tm8;
  from_nonhalt "1RB2LA1RA_1LC2RC2RB_---1RA1LC" Loop4_3x3.TM1.nonhalt;
  from_nonhalt "1RB2LA1RA_1LC1RC2RB_---1RA1LC" Loop4_3x3.TM2.nonhalt;
  from_nonhalt "1RB2LA1RA_2LC2RC2RB_---2LA1LC" Loop4_3x3.TM3.nonhalt;
  from_nonhalt "1RB2LA0LA_2LC---2RA_0RA2RC1LC" BB33_494.nonhalt;
  mir "1RB1LC---_0LC2RB1LB_2LA0RC1RC" BB33_400.nonhalt; rn RWLAcc_3x3.nonhalt1; rn RWLAcc_3x3.nonhalt2;
  nh CTLCert3x3.tm1; from_nonhalt "1RB2LA1LC_1LA2RB1RB_---2LB0LC" BB33_543.nonhalt;
  mir "1RB2RB1LC_1LA2RB0RB_2LB---0LA" (long_nonhalt _ LongLoop3x3v1.TM1.nonhalt);
  mir "1RB1LC1LC_1LA2RB0RB_2LB---0LA" (long_nonhalt _ LongLoop3x3v1.TM2.nonhalt);
  from_nonhalt "1RB0RC---_2RC0LB1LB_2LC2RA2RB" (long_nonhalt _ LongLoop3x3v1.TM3.nonhalt);
  mir "1RB2LB0LC_2LA2RA1RB_---2LA1LC" (long_nonhalt _ LongLoop3x3v1.TM4.nonhalt)].
