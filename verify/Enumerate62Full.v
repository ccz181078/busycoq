From Coq Require Import List String PeanoNat.
From BusyCoq Require Import Helper Individual62.
Require Import Enumerate62Data Enumerate62Fast.
From BusyCoq.Enumerate62Parts Require
  Slice000 Slice001 Slice002 Slice003 Slice004 Slice005 Slice006 Slice007
  Slice008 Slice009 Slice010 Slice011 Slice012 Slice013 Slice014 Slice015
  Slice016 Slice017 Slice018 Slice019 Slice020 Slice021 Slice022 Slice023
  Slice024 Slice025 Slice026 Slice027 Slice028 Slice029 Slice030 Slice031
  Slice032 Slice033 Slice034 Slice035 Slice036 Slice037 Slice038 Slice039
  Slice040 Slice041 Slice042 Slice043 Slice044 Slice045 Slice046 Slice047
  Slice048 Slice049 Slice050 Slice051 Slice052 Slice053 Slice054 Slice055
  Slice056 Slice057 Slice058 Slice059 Slice060 Slice061 Slice062 Slice063
  Slice064 Slice065 Slice066 Slice067 Slice068 Slice069 Slice070 Slice071
  Slice072 Slice073 Slice074 Slice075 Slice076 Slice077 Slice078 Slice079
  Slice080 Slice081 Slice082 Slice083 Slice084 Slice085 Slice086 Slice087
  Slice088 Slice089 Slice090 Slice091 Slice092 Slice093 Slice094 Slice095
  Slice096 Slice097 Slice098 Slice099 Slice100 Slice101 Slice102 Slice103
  Slice104 Slice105 Slice106 Slice107 Slice108 Slice109 Slice110 Slice111
  Slice112 Slice113 Slice114 Slice115 Slice116 Slice117 Slice118 Slice119
  Slice120 Slice121 Slice122 Slice123 Slice124 Slice125 Slice126 Slice127.
Import ListNotations TNF62Data.
Local Open Scope nat_scope.
Local Close Scope sym_scope.

Module TNF62Full.
Local Opaque Run.holdout_i Run.holdout_list.

Local Lemma join :
  Forall certified (seq 0 128) -> Run.holdout_list = holdouts.
Proof.
  intro H. rewrite Forall_forall in H.
  assert (B : List.length (fst Run.q_0) <= fold_right Nat.add 0 sizes).
  { apply Nat.leb_le. native_check_eq. }
  rewrite (Run.holdout_chunks sizes B).
  change (List.concat (rev (List.map part jobs)) = List.concat (rev blocks)).
  apply f_equal. apply f_equal.
  apply nth_ext with (d:=part (0,0)) (d':=[]).
  - rewrite length_map. reflexivity.
  - intros i Hi. rewrite length_map in Hi. rewrite map_nth.
    apply (H i). apply in_seq. split; [apply Nat.le_0_l|exact Hi].
Qed.

Theorem holdouts_exact : Run.holdout_list = holdouts.
Proof.
  apply join.
  exact
    (Forall_cons 0 Slice000.checked
    (Forall_cons 1 Slice001.checked
    (Forall_cons 2 Slice002.checked
    (Forall_cons 3 Slice003.checked
    (Forall_cons 4 Slice004.checked
    (Forall_cons 5 Slice005.checked
    (Forall_cons 6 Slice006.checked
    (Forall_cons 7 Slice007.checked
    (Forall_cons 8 Slice008.checked
    (Forall_cons 9 Slice009.checked
    (Forall_cons 10 Slice010.checked
    (Forall_cons 11 Slice011.checked
    (Forall_cons 12 Slice012.checked
    (Forall_cons 13 Slice013.checked
    (Forall_cons 14 Slice014.checked
    (Forall_cons 15 Slice015.checked
    (Forall_cons 16 Slice016.checked
    (Forall_cons 17 Slice017.checked
    (Forall_cons 18 Slice018.checked
    (Forall_cons 19 Slice019.checked
    (Forall_cons 20 Slice020.checked
    (Forall_cons 21 Slice021.checked
    (Forall_cons 22 Slice022.checked
    (Forall_cons 23 Slice023.checked
    (Forall_cons 24 Slice024.checked
    (Forall_cons 25 Slice025.checked
    (Forall_cons 26 Slice026.checked
    (Forall_cons 27 Slice027.checked
    (Forall_cons 28 Slice028.checked
    (Forall_cons 29 Slice029.checked
    (Forall_cons 30 Slice030.checked
    (Forall_cons 31 Slice031.checked
    (Forall_cons 32 Slice032.checked
    (Forall_cons 33 Slice033.checked
    (Forall_cons 34 Slice034.checked
    (Forall_cons 35 Slice035.checked
    (Forall_cons 36 Slice036.checked
    (Forall_cons 37 Slice037.checked
    (Forall_cons 38 Slice038.checked
    (Forall_cons 39 Slice039.checked
    (Forall_cons 40 Slice040.checked
    (Forall_cons 41 Slice041.checked
    (Forall_cons 42 Slice042.checked
    (Forall_cons 43 Slice043.checked
    (Forall_cons 44 Slice044.checked
    (Forall_cons 45 Slice045.checked
    (Forall_cons 46 Slice046.checked
    (Forall_cons 47 Slice047.checked
    (Forall_cons 48 Slice048.checked
    (Forall_cons 49 Slice049.checked
    (Forall_cons 50 Slice050.checked
    (Forall_cons 51 Slice051.checked
    (Forall_cons 52 Slice052.checked
    (Forall_cons 53 Slice053.checked
    (Forall_cons 54 Slice054.checked
    (Forall_cons 55 Slice055.checked
    (Forall_cons 56 Slice056.checked
    (Forall_cons 57 Slice057.checked
    (Forall_cons 58 Slice058.checked
    (Forall_cons 59 Slice059.checked
    (Forall_cons 60 Slice060.checked
    (Forall_cons 61 Slice061.checked
    (Forall_cons 62 Slice062.checked
    (Forall_cons 63 Slice063.checked
    (Forall_cons 64 Slice064.checked
    (Forall_cons 65 Slice065.checked
    (Forall_cons 66 Slice066.checked
    (Forall_cons 67 Slice067.checked
    (Forall_cons 68 Slice068.checked
    (Forall_cons 69 Slice069.checked
    (Forall_cons 70 Slice070.checked
    (Forall_cons 71 Slice071.checked
    (Forall_cons 72 Slice072.checked
    (Forall_cons 73 Slice073.checked
    (Forall_cons 74 Slice074.checked
    (Forall_cons 75 Slice075.checked
    (Forall_cons 76 Slice076.checked
    (Forall_cons 77 Slice077.checked
    (Forall_cons 78 Slice078.checked
    (Forall_cons 79 Slice079.checked
    (Forall_cons 80 Slice080.checked
    (Forall_cons 81 Slice081.checked
    (Forall_cons 82 Slice082.checked
    (Forall_cons 83 Slice083.checked
    (Forall_cons 84 Slice084.checked
    (Forall_cons 85 Slice085.checked
    (Forall_cons 86 Slice086.checked
    (Forall_cons 87 Slice087.checked
    (Forall_cons 88 Slice088.checked
    (Forall_cons 89 Slice089.checked
    (Forall_cons 90 Slice090.checked
    (Forall_cons 91 Slice091.checked
    (Forall_cons 92 Slice092.checked
    (Forall_cons 93 Slice093.checked
    (Forall_cons 94 Slice094.checked
    (Forall_cons 95 Slice095.checked
    (Forall_cons 96 Slice096.checked
    (Forall_cons 97 Slice097.checked
    (Forall_cons 98 Slice098.checked
    (Forall_cons 99 Slice099.checked
    (Forall_cons 100 Slice100.checked
    (Forall_cons 101 Slice101.checked
    (Forall_cons 102 Slice102.checked
    (Forall_cons 103 Slice103.checked
    (Forall_cons 104 Slice104.checked
    (Forall_cons 105 Slice105.checked
    (Forall_cons 106 Slice106.checked
    (Forall_cons 107 Slice107.checked
    (Forall_cons 108 Slice108.checked
    (Forall_cons 109 Slice109.checked
    (Forall_cons 110 Slice110.checked
    (Forall_cons 111 Slice111.checked
    (Forall_cons 112 Slice112.checked
    (Forall_cons 113 Slice113.checked
    (Forall_cons 114 Slice114.checked
    (Forall_cons 115 Slice115.checked
    (Forall_cons 116 Slice116.checked
    (Forall_cons 117 Slice117.checked
    (Forall_cons 118 Slice118.checked
    (Forall_cons 119 Slice119.checked
    (Forall_cons 120 Slice120.checked
    (Forall_cons 121 Slice121.checked
    (Forall_cons 122 Slice122.checked
    (Forall_cons 123 Slice123.checked
    (Forall_cons 124 Slice124.checked
    (Forall_cons 125 Slice125.checked
    (Forall_cons 126 Slice126.checked
    (Forall_cons 127 Slice127.checked
    (Forall_nil certified))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

Theorem bb6_from_holdouts :
  Forall (fun s => Run.E62.subtree_known (TM_from_str s)) holdouts ->
  forall tm, Run.E62.I.halts tm Run.E62.I.c0 \/ ~ Run.E62.I.halts tm Run.E62.I.c0.
Proof. rewrite <- holdouts_exact. exact Run.enumerate_correct. Qed.
End TNF62Full.

Print Assumptions TNF62Full.bb6_from_holdouts.
