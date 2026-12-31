From Coq Require Import ZArith.
From Coq Require Uint63.
From BusyCoq Require Import Individual62.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Import Rules Map HCore HTop Runner.
From BusyCoq.Halt_1RB0LF_1RC1RA Require Cuts
  J000 J001 J002 J003 J004 J005 J006 J007 J008 J009 J010 J011 J012
  J013 J014 J015 J016 J017 J018 J019 J020 J021 J022 J023 J024 J025
  J026 J027 J028 J029 J030 J031 J032 J033 J034 J035 J036 J037 J038
  J039 J040 J041 J042 J043 J044 J045 J046 J047 J048 J049 J050 J051
  J052 J053 J054 J055 J056 J057 J058 J059 J060 J061 J062 J063 J064
  J065 J066 J067 J068 J069 J070 J071 J072 J073 J074 J075 J076 J077
  J078 J079 J080 J081 J082 J083 J084 J085 J086 J087 J088 J089 J090
  J091 J092 J093 J094 J095 J096 J097 J098 J099 J100 J101 J102 J103
  J104 J105 J106 J107 J108 J109 J110 J111 J112 J113 J114 J115 J116
  J117 J118 J119 J120 J121 J122 J123 J124 J125 J126 J127 J128 J129
  J130 J131 J132 J133 J134 J135 J136 J137 J138 J139 J140 J141 J142
  J143 J144 J145 J146 J147 J148 J149 J150 J151 J152 J153 J154 J155
  J156 J157 J158 J159 J160 J161 J162 J163 J164 J165 J166 J167 J168
  J169 J170 J171 J172 J173 J174 J175 J176 J177 J178 J179 J180 J181
  J182 J183 J184 J185 J186 J187 J188 J189 J190 J191 J192 J193 J194
  J195 J196 J197 J198 J199 J200 J201 J202 J203 J204 J205 J206 J207
  J208 J209 J210 J211 J212 J213 J214 J215 J216 J217 J218 J219 J220
  J221 J222 J223 J224 J225 J226 J227 J228 J229 J230 J231 J232 J233
  J234 J235 J236 J237 J238 J239 J240 J241 J242 J243 J244 J245 J246
  J247 J248 J249 J250 J251 J252 J253 J254 J255 J256 J257 J258 J259
  J260 J261 J262 J263 J264 J265 J266 J267 J268 J269 J270 J271 J272
  J273 J274 J275 J276 J277 J278 J279 J280 J281 J282 J283 J284 J285
  J286 J287 J288 J289 J290 J291 J292 J293 J294 J295 J296 J297 J298
  J299 J300 J301 J302 J303 J304 J305 J306 J307 J308 J309 J310 J311
  J312.
Local Open Scope Z_scope.

Lemma segment {z b u c} : run_seg z b u c = true -> good z b = true ->
  forall {x y}, Rch (Uint63.to_Z u) (val c) x y -> Rch (Uint63.to_Z z) (val b) x y.
Proof.
  intros E G x y. exact (Rch_trans _ _ _ _ x y (run_seg_sound _ _ _ _ G E)).
Qed.

Local Notation "P ';;>' R" := (segment P eq_refl R)
  (at level 80, right associativity).
Lemma orbit : Rch 6 1 (val Cuts.a_halt) (val Cuts.a_halt + 3).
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
  J126.ok ;;> J127.ok ;;> J128.ok ;;> J129.ok ;;> J130.ok ;;> J131.ok ;;>
  J132.ok ;;> J133.ok ;;> J134.ok ;;> J135.ok ;;> J136.ok ;;> J137.ok ;;>
  J138.ok ;;> J139.ok ;;> J140.ok ;;> J141.ok ;;> J142.ok ;;> J143.ok ;;>
  J144.ok ;;> J145.ok ;;> J146.ok ;;> J147.ok ;;> J148.ok ;;> J149.ok ;;>
  J150.ok ;;> J151.ok ;;> J152.ok ;;> J153.ok ;;> J154.ok ;;> J155.ok ;;>
  J156.ok ;;> J157.ok ;;> J158.ok ;;> J159.ok ;;> J160.ok ;;> J161.ok ;;>
  J162.ok ;;> J163.ok ;;> J164.ok ;;> J165.ok ;;> J166.ok ;;> J167.ok ;;>
  J168.ok ;;> J169.ok ;;> J170.ok ;;> J171.ok ;;> J172.ok ;;> J173.ok ;;>
  J174.ok ;;> J175.ok ;;> J176.ok ;;> J177.ok ;;> J178.ok ;;> J179.ok ;;>
  J180.ok ;;> J181.ok ;;> J182.ok ;;> J183.ok ;;> J184.ok ;;> J185.ok ;;>
  J186.ok ;;> J187.ok ;;> J188.ok ;;> J189.ok ;;> J190.ok ;;> J191.ok ;;>
  J192.ok ;;> J193.ok ;;> J194.ok ;;> J195.ok ;;> J196.ok ;;> J197.ok ;;>
  J198.ok ;;> J199.ok ;;> J200.ok ;;> J201.ok ;;> J202.ok ;;> J203.ok ;;>
  J204.ok ;;> J205.ok ;;> J206.ok ;;> J207.ok ;;> J208.ok ;;> J209.ok ;;>
  J210.ok ;;> J211.ok ;;> J212.ok ;;> J213.ok ;;> J214.ok ;;> J215.ok ;;>
  J216.ok ;;> J217.ok ;;> J218.ok ;;> J219.ok ;;> J220.ok ;;> J221.ok ;;>
  J222.ok ;;> J223.ok ;;> J224.ok ;;> J225.ok ;;> J226.ok ;;> J227.ok ;;>
  J228.ok ;;> J229.ok ;;> J230.ok ;;> J231.ok ;;> J232.ok ;;> J233.ok ;;>
  J234.ok ;;> J235.ok ;;> J236.ok ;;> J237.ok ;;> J238.ok ;;> J239.ok ;;>
  J240.ok ;;> J241.ok ;;> J242.ok ;;> J243.ok ;;> J244.ok ;;> J245.ok ;;>
  J246.ok ;;> J247.ok ;;> J248.ok ;;> J249.ok ;;> J250.ok ;;> J251.ok ;;>
  J252.ok ;;> J253.ok ;;> J254.ok ;;> J255.ok ;;> J256.ok ;;> J257.ok ;;>
  J258.ok ;;> J259.ok ;;> J260.ok ;;> J261.ok ;;> J262.ok ;;> J263.ok ;;>
  J264.ok ;;> J265.ok ;;> J266.ok ;;> J267.ok ;;> J268.ok ;;> J269.ok ;;>
  J270.ok ;;> J271.ok ;;> J272.ok ;;> J273.ok ;;> J274.ok ;;> J275.ok ;;>
  J276.ok ;;> J277.ok ;;> J278.ok ;;> J279.ok ;;> J280.ok ;;> J281.ok ;;>
  J282.ok ;;> J283.ok ;;> J284.ok ;;> J285.ok ;;> J286.ok ;;> J287.ok ;;>
  J288.ok ;;> J289.ok ;;> J290.ok ;;> J291.ok ;;> J292.ok ;;> J293.ok ;;>
  J294.ok ;;> J295.ok ;;> J296.ok ;;> J297.ok ;;> J298.ok ;;> J299.ok ;;>
  J300.ok ;;> J301.ok ;;> J302.ok ;;> J303.ok ;;> J304.ok ;;> J305.ok ;;>
  J306.ok ;;> J307.ok ;;> J308.ok ;;> J309.ok ;;> J310.ok ;;> J311.ok ;;>
    run_halt_at_sound Cuts.z312 Cuts.b312 Cuts.y_end Cuts.a_halt eq_refl J312.ok).
Qed.

Theorem halt : halts tm c0.
Proof.
  destruct orbit as (n & r & H). destruct (halts_of_Reach _ _ _ H) as (st & Hst & _).
  exists st. exact Hst.
Qed.
