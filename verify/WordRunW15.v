(** * Halting of 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---

    WordRunW and WordRunBoundary prove the tape transitions.
    WordRunPacked computes the initial queue and the sequence of writes.
    WordRunFold bounds the read head throughout the long prefix and
    connects it to the last 78 pairs checked by WordRunWindow.
    WordRunSeries and WordRunLocation place two Fibonacci numbers in
    the required intervals without constructing the numbers themselves.

    The two witnesses at the end are checked using integer arithmetic.
    No files outside Coq or native compilation are needed. *)
From BusyCoq Require Import Individual62 WordRunNum WordRunSeries WordRunDigits
  WordRunLocation WordRunFold.
From BusyCoq Require WordRunW.
From Coq Require Import Bool ZArith Lia List.
Import ListNotations Digits.
Local Close Scope sym_scope.
Local Open Scope Z_scope.

Module Check.
Import Series Ratio Location.
Definition root_test M a :=
  (0<?M) && (0<=?a) && (2*(a+1)<=?M) &&
  let p:=mulZ M M in
  (5*mulZ a a<=?p) && (p<=?5*mulZ (a+1) (a+1)) &&
  (16180339*M<=?36180339*a) && (36180340*(a+1)<=?16180340*M).
Lemma root_ok M a : root_test M a=true -> root M a.
Proof.
  unfold root_test,root. cbn zeta. rewrite !andb_true_iff,!Z.leb_le,Z.ltb_lt,!mulZ_spec. nia.
Qed.

(* At h=223 we know both Fibonacci values by ordinary addition. The
   shift r=15099 makes the required ratio w^m/2^(E+r) close to one.
   This lets [Ratio.powers] use first-order Bernoulli bounds. *)
Definition starting s r :=
  let '(p,q):=pair_at 223 in
  let C:=1000000000*2^r in
  let x:=mulZ C p in
  let y:=10000000*mulZ C q in
  (35189155*s<=?x) && (x<=?35189165*s) &&
  (16180340*35189155*s<=?y) && (y<=?16180339*35189165*s).
Lemma starting_ok s r : starting s r=true ->
  init s (1000000000*2^r) (WordRunBlocks.Bounds.fib 223) (WordRunBlocks.Bounds.fib (223+1)).
Proof.
  unfold starting. rewrite pair_spec. cbn beta iota zeta.
  rewrite !andb_true_iff,!Z.leb_le,!mulZ_spec.
  change (Z.of_nat 223) with 223. unfold init. rewrite !Z.mul_assoc. tauto.
Qed.

Definition compare_test n a k m :=
  let M:=2^(bits n) in
  let L:=log_two n in
  let W:=twice n a 5 in
  let d:=err n in
  (94*M<=?10000000*(mulZ k (L-d)-mulZ m (W+d+1))) &&
  (10000000*(mulZ k (L+d+1)-mulZ m (W-d))<=?96*M).
Lemma compare_ok n a k m : 0<=a -> 1+bits n<W ->
  compare_test n a k m=true ->
  difference n (2^(bits n)) k m (binary n (2^(bits n))) (golden n a).
Proof.
  intros A H. unfold compare_test,golden,difference.
  rewrite log_two_ok,(twice_ok n a 5) by (unfold W in *;lia).
  cbn zeta. rewrite andb_true_iff,!Z.leb_le,!mulZ_spec. tauto.
Qed.

Definition test n a m s E :=
  let M:=2^(bits n) in
  (2^150<=?s) && (0<=?m) && (21000<=?223+2*m) && ((223+2*m) mod 6=?1) &&
  (1+bits n<?W) && root_test M a && starting s 15099 &&
  compare_test n a (E+15099) m.

Lemma test_ok n a m s E : test n a m s E=true ->
  Fold.strong s /\ (0<=E -> Fold.location s E).
Proof.
  unfold test. cbn zeta. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq,Z.ltb_lt.
  intros (((((((S&D)&A)&B)&H)&R)&C)&K).
  split;[exact S|]. intro P.
  pose proof (root_ok _ _ R) as U.
  pose proof (compare_ok _ _ _ _ (proj1 (proj2 U)) H K) as L.
  apply (Location.box s E (223+2*m) S P A B).
  apply (locate 223 m E 15099 s ltac:(lia) ltac:(lia) D P ltac:(lia) (starting_ok _ _ C)).
  exact (sandwich n (2^(bits n)) a (E+15099) m eq_refl U ltac:(lia) D L).
Qed.

Local Opaque Fold.summary.
Definition check n a m :=
  match Fold.summary with Some (s,e) => test n a m s e | None => false end.
Theorem check_ok n a m : check n a m=true -> halts WordRunW.tm c0.
Proof.
  unfold check. destruct Fold.summary as [[s E]|] eqn:C;[|discriminate].
  intro A. destruct (test_ok _ _ _ _ _ A) as [S H]. exact (Fold.summary_ok s E C S H).
Qed.
End Check.

(* With n = 6510 and M = 2^(2n), take floor(M / sqrt(5)). *)
Definition root := chunks [
  0x000000000000000000000000000000000000000000000727c9716ffb764d;
  0x594a519c0252be9ae6d00dc9194a760ed9691c407204d6c3ba95cc6ad54b;
  0xa97cc67b601be24c700ff9a3692d0768013344d88eb0e6c7af27c602abca;
  0xc3c6fcfcc3567d892ccb2324f5b87a8ba4ee2d5cdeabed1eb98ccb18d5a9;
  0x27b16b9b7b47a4b2fb1ca056ec9721c71b77b2bb2344265e8696025b78f8;
  0xf294aa4a0c7ddb8adcfdf4ec7adf6db0fb1e3a2838e76c3c8a7c9a5e00ae;
  0xa568fb973b9ce70c05ddb349e1545717879fb502493dd2c8e8210d254d25;
  0x0516ca4121e86ec71410beaa74111a905d5c2c1dcf5c906e8c8c89cd10b9;
  0xdebb1729e9012ec9a014044c4a19aec2d2da269e68d77a4d845fa5e585fe;
  0x4fa6e1f8602c5677fe323913db3d33ef59583844778518145de0cb29a9b9;
  0x4481e4129aeb56a174a5dc9c21b4c8371affcfb445236f13236482987441;
  0x9ed09fad25451325e177e173aecfe1c47efbccb34ccd6cf8d6298804e416;
  0x3aa75f92c777be55c357d3be2276e66caa901f84a95458beaf209bc922fe;
  0x287780570a3c7c35c01a1060521a94e23c591454de96a55b7d4289c06af1;
  0x6f1c70abf7d1f4361427b527a5570f0a27a737a41e80fc721bb91c9fa0e3;
  0xb197b7821a36c23a07efe7bb4d93bddaea6d4cf9af2ccf981789398055ae;
  0x0b5ee972e9b7fb0b7fe56f28f527d7f7f1be03f0bbe396a0257002500a3b;
  0x5654e8439d46f84f0549e17424fa1e5d21a76f52a2db8014af61d11e4df3;
  0x584462e31d55a78f5019736030a3dfe8343d53c671c5ef2dcb8dad62d08e;
  0xee72f2dcfd66132b7f09b87b48b8ee9836b49b5c5a9c20e229b21b4ff514;
  0x76230679bd1da0aa0194b10e35b6e1166a986788d7b9e732dcd88bedd4ff;
  0x0e8db7e4fe97d508dc6fdf876816f1b460ee4d661d4619a4af80976f1add;
  0x5e1a8579bdfdd2978755a450d95322c05e233013f4cda997debb5ccc9e33;
  0x01af9df9607022f4853861a36ccdf25cfcfbc91c13f9e3da2e4d5e338ff0;
  0x80b3a9dbb383a547da57939340dd6927e95c0addcae2ebe69234a28f0c06;
  0x590afe1a580b179fb43d05520edbd35e595b75f757a23faabfcb69b1f6b5;
  0x0037714f916f3961a3a66d0277ed8135b99e8fd573743f2ea7b88113db3d;
  0x10cb1de553f3d0310d305e594e87892cb0543b6bd0300ef8de91ae583843;
  0x7229f35df77eef7ea6ff2a7489f4e7e229400be5a8c02a94ed7615e08532;
  0x7dfb49ba73cf541f122a6021e271f193e43dbb94f996410d8ed06c040f8b;
  0x296292b2e682f0dfa29115e096d79f8d150568e4d0633708fde904089dc4;
  0x85f98ecac3913ee11fdc41bc7b5d1a1619a0f44496a1746b79a20e8afc64;
  0x091fd0be3af4fe49527567129cdb2084ce1b2cafd37aefc1a6f4dd22c3ce;
  0xf8b9c85f5fb3a5f3e258775c6b85a0de635d19009ba8c03957d14bd4cdba;
  0xb0217c750434aa88d5a0609748cb67f54ddd531e2d5d51a772ca395361c4;
  0x0381985695841e3b87d37e41a5c232da36de2c59f960201511eb4f981f3d;
  0xfcc3dd399701fe737f08a2a7f0f191dcd737823d6e980c8c5e609e091d5d;
  0xa1311f6e200a29e8a4d5fcb8a129dbd21c747bf00917e358d8440e5eddc0;
  0xb80524b149337d17b308f731af067b64b5b2eb58b7d7aa9e6fb784abe592;
  0xff22710ebffbd97b1250e1e16655531f18c4900e6f76a5f1c22eeaabddb2;
  0x255947716ddd6a9f9d1d22af3d6591d7c1435c2e54074a96abe2c08de3b0;
  0x033c345a21bc355f7509e5f4ab3a401668030501a913f9177132a1dc0113;
  0x78413f1e954ace3894efb1d08914c295280a6089ab24bdee795ddd4a41ad;
  0xc17f9fb4e022527cc0d74fecc237af4073343c13559fb6e3190e8bdcc77a;
  0xf6d62752a2710afe9c57fdc23e6b20407cd7ee006d2ba1ef1b17f575efb4;
  0x2b4b5fcdd59bb8d4c76203c003903feafc166b05fd52e86fc642f92a2839;
  0xcbebeb7e4f29498e93f64d3dbb2df9e6eb3bd8d6660aa5f622bb734cb12c;
  0x45b0eca80f9c0389e8e53ae5769feffd8b53460e2a96f7500a0619e6961c;
  0x1cdbb8dff18c6850e75f3861d12f343b9067e4e334c07b6e748e0346ffaf;
  0xd80cb481480a58e8567518b3eca85cef22d5cf23c5c1540bcaf0e27fc3d7;
  0xa9f8b5a8052a85a5cf365cf3ea3405efc487e6be1e8d5fff1a4e4c44e75d;
  0x7f6932ea78ed9c8d506b74abeb20edc654f3565143d5b63ac63c564e748e;
  0x81dc4ba261b815ceed67ffa2716998732f719dcef7f20edcc3f9098a7ce6;
  0x6314af0825d4c63899836cc9074821f2d3b5d3efe9d781448aa9439e538e;
  0x91b7389bad62def9f1f704cd60c2a5dbcf016957a5aad66421d169947d56
].

(* Number of two-step Fibonacci updates starting at h=223. For E from
   Fold.summary this is the integer quotient
   ((E+15099) * Ratio.binary n M) / Ratio.golden n root.
   Checking adjacent products avoids a long division in the VM. *)
Definition cycles := chunks [
  0x00000000078b57b2d9ede4662fa64d8c6046496e6b4ba514abb0202fda52;
  0xb7cd8682ca3d451ed5d2030be740ec050b851bf9da138cab10cdc190c708;
  0x0f0e678e29dca41843d0b8f1416f48c0543cd1f90e357bb5b74aa6cc8106;
  0xc7fa7a4fc0993dce44e5da86d02ad48049a2e627a25c1e840ecc59adbe9a;
  0x94dd6613704cb2f769b7409f09d5c2697d495d5bcdf228614b2445aaa582;
  0xab04cc80c84d3361c6d7927784d11b332d4bfc27a209d7d9ca9e4d0bf43f;
  0xa47b61cbbc4aaa5a6d31bf4ec8d630004216a4454ca55a6f6fd678925990;
  0x922cbf39c969a3848d1e7efb188877d33de3c94d9afa02ae8d313b5b2872;
  0x6a583f8a6ec2ee4c1a11be2aa2f2fa6af2120f2afcd1b504937acc12ff98;
  0x4ec17cd94ca4a71598504a458724fab725c91de87e647c980ac6e57159a2;
  0xe30e506883d8cc4a4b3e2a07865690e9091bb6c9b77fa04befdc4bc43972;
  0xc6e0ffb0039e754bcbdc5a8008ccbec2e6f682239ad76138b7de674656d5;
  0xf22c9d7cf85d8b1d6cef49c67816d9441c55f92709b8be261b612c4045e9;
  0xb80824872eacbacb202eeb56383abb1631c119735e163c8f211aee67895a;
  0x89cf02f73198ab381b238e01d223840103936576aad45088086bd515ac57;
  0x18f9ba692de0347ad26aaa82847327786a0414b447bf16fb5615c41451e1;
  0xec5611bc923f1acafe6e0a28cb066b061c9186c5dee6ffc786fc133847bc;
  0xc53841d482950228f8b23b1dcf505017e5786a5002b1dc518918f3076680;
  0x8b09921978f5391a67b628170acfb56f36f869b9ac693332706887c282f8;
  0x13be1c4d9ec4b77096828ec52934ead4e64e53122b4f9caf708c801cf44a;
  0xea020a57d30f1b0419d6cd8c9d89dd9e57c0213d2eb07d395241b211db0d;
  0x2a4889c36584ac53970a7772722e0ad7a1c9663d2d4aef6533ea6978ecc4;
  0xb3bc402b5f9c72789d29d47f367d71a7d88025c5d20f8386690bf81fefc6;
  0x4adb4f7b65343d6c742047b94660f583a0748cedf842e90e5b866b115600;
  0x63b76f958e9801e26774d96eb675e2f6315a52fe4b717a955e8f8a869ba9;
  0xff377ff4bf73fe9798d88d52db92a27edf20c64429a26377b65a057ada8b;
  0xba705f06d5bd2e17fea7a9e8fe2cd66952c4c7878969b7c9b269b83c6436;
  0x5adb85ebb796985e21872ddbb97f8167784ab1b1a2656fe4e932c04a12ee;
  0x997c1fd2b5feec52aae650ba096a53a5e99cd820e9a10f800ff2dcad2e2b;
  0xbaac2db75ff2c9115e4c7db36e2d9c22237cc839643f889f3366f0f330b0;
  0x85c3b8c91a4027e0542a45b8dc1e6ab04dd34a09ed9196b379d780a25f71;
  0xf167354360464b5c2740a77cbcbe29ce3d7561f13fd2fbea68b1e36f7213;
  0x72fe0b2dcab9e7984e8ccbb7b9d4099b973e2a5310d8a6cdf3fcdf3ac966;
  0x3d6c9104fc3554e56be6fef8bd58ab5a922d518a0c2ae5760a25c5c2846d;
  0x9ada3d316773506f90f6663894b55bcb08d9abc81d97532810062f36956d;
  0x5b06ba9321ea2dfb1f12a1fb167c911451c37fb3b2b0160d2ba70602df9b;
  0x3b58978a5762407fcb1bb2b32b32ef945a33d984453d58209f03bc81e6b5;
  0x466154343d391f1605d841df639b0210e7e04ad75ce7c785b345f1915d24;
  0x301eda6d0fd66c7ecca508fa6d13a94caea3d44f4f8247fe393a821b2d4a;
  0x7cf342ec1d9a8bb5b8b912dd662c6bcd79ef785aed0a3c04f5e13c3fbabb;
  0x989a7d55547e7e3e9f76693e1de3c9fe8060f1070b713e9de19e6a350e13;
  0xb917ee44d6248041b2359a40dfdc17681bf3c142334f8c4cabef49313d67;
  0xfcf57e16e81d9166f4e666db11afa75a8182ce6efe7c7544854676f9562a;
  0x171fa0358463efa397760bec632183f13757d0595f9e8b492733dd360f28;
  0xe050e4be4761cdc3f0aa2137cb086c2afa6d26195d2f76300dc91a36d63d;
  0x7d1232523cd0ff35959a6bee224d4353dc013e2a83128cdd3a6287c8a243;
  0x50742a984a7d3c0dfa748596a6306ceb3a9574decd7e6f629076c6dd2454;
  0xbf4dd1213332d115e1365e393546773015f4b54dd0b285d1f96dce70b0ab;
  0xc40c11534ae3012598bb0da0ecff51c86e255176b50685ec0d7fb5e63ec9;
  0x416771c15f23f4a8d1861e6318b455a06f65139b2211947edabacc94dfd7;
  0x8b722146baa2b733035cd434f837e041269c880923b8e1c860db3f942c00;
  0xc76229516452bf3086fec9315732115e3c1c8e874a0cefcd6ab108737ceb;
  0x066226082b8f3acf18718f41b9ad189727f27cdc4561ba5bd116ba541e89;
  0x5a0eb15c876b6493d044b91292e586e06e009d4e3f8ea8ee12fe1d8bc5ca
].

Definition tm := WordRunW.tm.
Theorem halt : halts tm c0.
Proof.
  apply (Check.check_ok (Z.to_nat 6510) root cycles). vm_check_eq.
Qed.
