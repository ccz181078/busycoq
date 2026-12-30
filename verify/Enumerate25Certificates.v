From Coq Require Import List.
From BusyCoq Require Import Individual25 Enumerate25Proof Enumerate25Reduction.
From BusyCoq Require
  BC_2x5 BEC_2x5 BMO3 BTC_2x5 Bouncer2x5v1 CEC_2x5 CTL2x5v1 CTLCert2x5 FAR2x5v1 Fractal2x5v3
  Fractal_2x5 Fractalv2_2x5 Ind2x5v1 Ind2x5v2 LA2x5Halts LA2x5Haltsv2 LongAcc2x5v1 Loop4ExpList_2x5
  Loop4Mono_2x5 Loop4_2x5 RRBA2x5Haltv1 RRBA2x5v1 RRBA2x5v2 RWLAcc2x5 RWLAcc2x5Haltv1 SOBC_2x5
  SOC2x5v1 SOC2x5v2 SOCSS_2x5 SOMDC2x5v1 SOMDC2x5v2 SRec_2x5 Sk17_2x5 TC2x5v1 UBRRBA2x5Haltv1
  _1RB0LB2LA4LB3LA_2LAHHH3RA4RB2RB LA2x5_4 BB25FAR BB25Line36 BB25TrinaryFast.
From Ltac2 Require Import Ltac2 Env Int String.
Import ListNotations Enumerate25Proof.Enumerate25Proof.
Set Default Proof Mode "Classic".

Ltac transfer_run H :=
  tryif exact H then idtac else
    lazymatch type of H with ?src _ _ _ _ =>
      lazymatch goal with |- ?dst _ _ _ _ =>
        let cast := fresh "cast" in
        assert (cast : forall tm n c d, src tm n c d -> dst tm n c d)
          by (intros cert_tm cert_n cert_c cert_d cert_run;
              induction cert_run as [r0|nr a0 a1 a2 cert_step cert_tail cert_IH];
              [econstructor 1 | destruct cert_step;
                [econstructor 2; [econstructor 1; eassumption | exact cert_IH]
                |econstructor 2; [econstructor 2; eassumption | exact cert_IH]]]);
        exact (cast _ _ _ _ H)
      end
    end.

Ltac certify H :=
  lazymatch type of H with
  | not (?halts ?tm ?c) =>
      refine (cert_nonhalt tm _);
      let R := fresh "R" in let E := fresh "E" in
      intros (?n & ?x & R & E); apply H; exists n,x; split; [transfer_run R|exact E]
  | ?halts_at ?tm ?c ?slot =>
      refine (cert_halt tm _ ltac:(reflexivity));
      let K := fresh "K" in let n := fresh "n" in let run := fresh "run" in let stop := fresh "stop" in
      pose proof H as [n K]; inversion K as [? ? ? ? ? ? ? run stop]; subst;
      eexists n,_; split; [transfer_run run|exact stop]
  | ?halts ?tm ?c =>
      refine (cert_halt tm _ ltac:(reflexivity));
      let R := fresh "R" in let E := fresh "E" in
      destruct H as (?n & ?x & R & E); exists n,x; split; [transfer_run R|exact E]
  end.

Ltac2 resolve (name : ident list) :=
  match Env.expand name with
  | [r] => Env.instantiate r
  | _ => Control.throw (Tactic_failure (Some (Message.of_string "certificate name is not unique")))
  end.

Ltac2 emit (h : constr) (tail : unit -> unit) :=
  Control.refine (fun () => open_constr:(@cons Certificate _ _)) >
    [ltac1:(h |- certify h) (Ltac1.of_constr h) | tail ()].

Ltac2 rec emit_range dir prefix suffix i last tail :=
  if Int.lt last i then tail () else
    let s := Ltac2.String.concat "" [prefix; Message.to_string (Message.of_int i)] in
    match Ident.of_string s with
    | Some id => emit (resolve (dir :: id :: suffix))
        (fun () => emit_range dir prefix suffix (Int.add i 1) last tail)
    | None => Control.throw (Tactic_failure (Some (Message.of_string s)))
    end.

Ltac2 rec emit_names names tail :=
  match names with
  | [] => tail ()
  | name :: rest => emit (resolve name) (fun () => emit_names rest tail)
  end.

Ltac2 Type proof_group := [
  Numbered (ident, string, ident list, int, int)
| Named (ident list list)
].

Ltac2 rec collect_certificates groups :=
  match groups with
  | [] => exact []
  | job :: rest =>
      let tail := fun () => collect_certificates rest in
      match job with
      | Numbered dir prefix suffix i last => emit_range dir prefix suffix i last tail
      | Named names => emit_names names tail
      end
  end.

(* Index the existing proof modules by theorem name. The machine and its code
   are taken from each theorem's type, not from a second table. *)
Definition certificates : list Certificate.
Proof.
  ltac2:(collect_certificates [
    Numbered @CTL2x5v1 "nonhalt" [] 1 510;
    Numbered @RWLAcc2x5Haltv1 "tm" [] 1 598;
    Named [[@RWLAcc2x5; @nonhalt1]];
    Numbered @RRBA2x5v2 "tm" [] 1 380;
    Numbered @Ind2x5v1 "tm" [] 1 170;
    Numbered @RRBA2x5v1 "tm" [] 1 19;
    Numbered @RRBA2x5Haltv1 "tm" [] 1 3;
    Numbered @UBRRBA2x5Haltv1 "tm" [] 1 92;
    Numbered @TC2x5v1 "tm" [] 1 3;
    Numbered @Ind2x5v2 "tm" [] 1 5;
    Numbered @FAR2x5v1 "nonhalt" [] 1 4;
    Numbered @Loop4_2x5 "TM" [@nonhalt] 1 26;
    Named [[@SOCSS_2x5; @TM1; @nonhalt]; [@SOCSS_2x5; @TM2; @nonhalt]];
    Numbered @Fractal_2x5 "TM" [@nonhalt] 1 3;
    Named [[@BEC_2x5; @TM1; @nonhalt]; [@BEC_2x5; @TM2; @nonhalt]];
    Numbered @Loop4Mono_2x5 "TM" [@nonhalt] 1 5;
    Named [[@CTLCert2x5; @tm1]; [@CTLCert2x5; @tm2]; [@CTLCert2x5; @tm3]; [@CTLCert2x5; @tm4];
            [@CTLCert2x5; @tm5]; [@CTLCert2x5; @tm6]; [@CTLCert2x5; @tm7]; [@CTLCert2x5; @tm8];
            [@CTLCert2x5; @tm9]; [@CTLCert2x5; @tm12]; [@CTLCert2x5; @tm13]; [@CTLCert2x5; @tm15];
            [@CTLCert2x5; @tm16]; [@CTLCert2x5; @tm19]; [@CTLCert2x5; @tm20]; [@CTLCert2x5; @tm21];
            [@CTLCert2x5; @tm22]];
    Numbered @CEC_2x5 "TM" [@nonhalt] 1 8;
    Numbered @BC_2x5 "TM" [@nonhalt] 1 3;
    Named [[@SRec_2x5; @TM1; @nonhalt]; [@Loop4ExpList_2x5; @TM1; @nonhalt]];
    Numbered @BTC_2x5 "TM" [@nonhalt] 1 4;
    Named [[@_1RB0LB2LA4LB3LA_2LAHHH3RA4RB2RB; @nonhalt]; [@Fractalv2_2x5; @TM1; @nonhalt];
            [@Fractalv2_2x5; @TM2; @nonhalt]; [@SOBC_2x5; @TM1; @halt]; [@SOBC_2x5; @TM2; @halt];
            [@SOMDC2x5v1; @TM1; @nonhalt]; [@SOMDC2x5v1; @TM2; @nonhalt]; [@LongAcc2x5v1; @tm1];
            [@Bouncer2x5v1; @TM1; @nonhalt]; [@SOMDC2x5v2; @TM1; @nonhalt]];
    Numbered @BMO3 "TM" [@nonhalt] 1 3;
    Named [[@Sk17_2x5; @TM2; @nonhalt]; [@Sk17_2x5; @TM1; @nonhalt]];
    Numbered @LA2x5Halts "TM" [@halt] 1 3;
    Named [[@SOC2x5v1; @TM_3RA; @nonhalt]; [@SOC2x5v1; @TM_2LA; @nonhalt]; [@SOC2x5v1; @TM_1RA; @nonhalt];
            [@SOC2x5v1; @TM_0RA; @nonhalt]; [@SOC2x5v1; @TM_2RB; @nonhalt]; [@SOC2x5v1; @TM_0LA; @nonhalt];
            [@SOC2x5v1; @TM_1LB; @nonhalt]; [@SOC2x5v1; @TM_2RA; @nonhalt]; [@SOC2x5v1; @TM_1RB; @nonhalt];
            [@SOC2x5v1; @TM_1LA; @nonhalt]; [@SOC2x5v1; @TM_0LB; @nonhalt]; [@SOC2x5v1; @TM_0RB; @nonhalt];
            [@SOC2x5v1; @TM_2LB; @nonhalt]; [@SOC2x5v1; @TM_Sibling; @nonhalt]; [@SOC2x5v2; @TM28; @nonhalt];
            [@SOC2x5v2; @TM32; @nonhalt]; [@SOC2x5v2; @TM38; @nonhalt]; [@SOC2x5v2; @TM54; @nonhalt];
            [@SOC2x5v2; @TM55; @nonhalt]; [@Fractal2x5v3; @TM60; @nonhalt]; [@LA2x5Haltsv2; @TM507; @halt];
            [@LA2x5Haltsv2; @TM231; @halt]; [@BusyCoq; @LA2x5_4; @TM4; @halt];
            [@BB25FAR; @TM25; @nonhalt]; [@BB25Line36; @TM36; @nonhalt];
            [@BB25TrinaryFast; @TM1; @halt]]
  ]).
Defined.
