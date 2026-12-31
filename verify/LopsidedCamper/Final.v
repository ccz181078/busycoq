From Coq Require Uint63.
From Coq Require Import ZArith.
From BusyCoq Require Import Individual62.
From BusyCoq.LopsidedCamper Require Import Rules273 Fast Link.
From BusyCoq.LopsidedCamper Require
  J000 J001 J002 J003 J004 J005 J006 J007 J008 J009 J010 J011
  J012 J013 J014 J015 J016 J017 J018 J019 J020 J021 J022 J023
  J024 J025 J026 J027 J028 J029 J030 J031 J032 J033 J034 J035
  J036 J037 J038 J039 J040 J041 J042 J043 J044 J045 J046 J047
  J048 J049 J050 J051 J052 J053 J054 J055 J056 J057 J058 J059
  J060 J061 J062 J063 J064 J065 J066 J067 J068 J069 J070 J071
  J072 J073 J074 J075 J076 J077 J078 J079 J080 J081 J082 J083
  J084 J085 J086 J087 J088 J089 J090 J091 J092 J093 J094 J095
  J096 J097 J098 J099 J100 J101 J102 J103 J104 J105 J106 J107
  J108 J109 J110 J111 J112 J113 J114 J115 J116 J117 J118 J119
  J120 J121 J122 J123 J124 J125 J126 J127 J128 J129 J130 J131.

Local Notation "P ';;>' R" := (segment P eq_refl R)
  (at level 80, right associativity).
Lemma orbit : done (Go (Uint63.of_Z 0) (Uint63.of_Z 1) (Uint63.of_Z 0)).
Proof.
  exact (
  J000.ok ;;> J001.ok ;;> J002.ok ;;> J003.ok ;;> J004.ok ;;> J005.ok ;;>
  J006.ok ;;> J007.ok ;;> J008.ok ;;> J009.ok ;;> J010.ok ;;> J011.ok ;;>
  J012.ok ;;> J013.ok ;;> J014.ok ;;> J015.ok ;;> J016.ok ;;> J017.ok ;;>
  J018.ok ;;> J019.ok ;;> J020.ok ;;> J021.ok ;;> J022.ok ;;> J023.ok ;;>
  J024.ok ;;> J025.ok ;;> J026.ok ;;> J027.ok ;;> J028.ok ;;> J029.ok ;;>
  J030.ok ;;> J031.ok ;;> J032.ok ;;> J033.ok ;;> J034.ok ;;> J035.ok ;;>
  J036.ok ;;> J037.ok ;;> J038.ok ;;> J039.ok ;;> J040.ok ;;> J041.ok ;;>
  J042.ok ;;> J043.ok ;;> J044.ok ;;> J045.ok ;;> J046.ok ;;> J047.ok ;;>
  J048.ok ;;> J049.ok ;;> J050.ok ;;> J051.ok ;;> J052.ok ;;> J053.ok ;;>
  J054.ok ;;> J055.ok ;;> J056.ok ;;> J057.ok ;;> J058.ok ;;> J059.ok ;;>
  J060.ok ;;> J061.ok ;;> J062.ok ;;> J063.ok ;;> J064.ok ;;> J065.ok ;;>
  J066.ok ;;> J067.ok ;;> J068.ok ;;> J069.ok ;;> J070.ok ;;> J071.ok ;;>
  J072.ok ;;> J073.ok ;;> J074.ok ;;> J075.ok ;;> J076.ok ;;> J077.ok ;;>
  J078.ok ;;> J079.ok ;;> J080.ok ;;> J081.ok ;;> J082.ok ;;> J083.ok ;;>
  J084.ok ;;> J085.ok ;;> J086.ok ;;> J087.ok ;;> J088.ok ;;> J089.ok ;;>
  J090.ok ;;> J091.ok ;;> J092.ok ;;> J093.ok ;;> J094.ok ;;> J095.ok ;;>
  J096.ok ;;> J097.ok ;;> J098.ok ;;> J099.ok ;;> J100.ok ;;> J101.ok ;;>
  J102.ok ;;> J103.ok ;;> J104.ok ;;> J105.ok ;;> J106.ok ;;> J107.ok ;;>
  J108.ok ;;> J109.ok ;;> J110.ok ;;> J111.ok ;;> J112.ok ;;> J113.ok ;;>
  J114.ok ;;> J115.ok ;;> J116.ok ;;> J117.ok ;;> J118.ok ;;> J119.ok ;;>
  J120.ok ;;> J121.ok ;;> J122.ok ;;> J123.ok ;;> J124.ok ;;> J125.ok ;;>
  J126.ok ;;> J127.ok ;;> J128.ok ;;> J129.ok ;;> J130.ok ;;> J131.ok ;;> I).
Qed.

Theorem halt : halts tm c0.
Proof.
  destruct orbit as (n & H). exact (halts_of_orbit n H).
Qed.
