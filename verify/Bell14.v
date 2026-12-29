(* Both blank inputs reach a common regular invariant.  The DFA is read
   from right to left; its two entries describe different turning points.
   The only trust placed in the compressed data is the check below. *)
From BusyCoq Require Import Individual62.
From BusyCoq Require Eqb.
From Coq Require Import String List Lia PrimInt63 PArray ZArith.
From Coq Require Uint63 PrimString.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Unset Lia Cache.

Module Closure.
Local Open Scope array_scope.

Definition vertex := (PrimInt63.int * PrimInt63.int * option Sym)%type.
Local Definition table14 := array (list vertex).
Local Definition size14 := 131071%uint63.
Local Definition slot14 (x : vertex) :=
  let '(a,b,s) := x in
  PrimInt63.mod
    (add (add (mul a 1234577) (mul b 293999)) (match s with Some S0 => 0 | Some S1 => 1 | None => 2 end))
    size14.
Local Definition same14 :=
  Eqb.prod_eqb (Eqb.prod_eqb PrimInt63.eqb PrimInt63.eqb) (Eqb.option_eqb sym_eqb).
Local Lemma int14_spec a b : Bool.reflect (a=b) (PrimInt63.eqb a b).
Proof. apply Bool.iff_reflect. symmetry. apply Uint63.eqb_spec. Qed.
Local Lemma same14_spec x y : Bool.reflect (x=y) (same14 x y).
Proof.
  apply Eqb.prod_eqb_spec; intros; [apply Eqb.prod_eqb_spec; apply int14_spec|apply Eqb.option_eqb_spec; apply sym_eqb_spec].
Qed.

(* Buckets contain the full keys, so a collision never discards an edge. *)
Local Definition seen14 (t : table14) x := In x t.[slot14 x].
Local Definition add14 (t : table14) x :=
  let i := slot14 x in t.[i <- x :: t.[i]].
Local Lemma add14_spec t x z :
  PArray.length t = size14 ->
  (seen14 (add14 t x) z <-> x = z \/ seen14 t z).
Proof.
  intro W. unfold seen14, add14.
  destruct (int14_spec (slot14 x) (slot14 z)) as [E|E].
  - rewrite <- E. rewrite get_set_same; [reflexivity|].
    rewrite W, Uint63.ltb_spec. destruct x as [[a b] s].
    unfold slot14. rewrite Uint63.mod_spec. apply Z.mod_pos_bound. reflexivity.
  - rewrite get_set_other; [intuition congruence|congruence].
Qed.

Section Search.
Variable next : vertex -> option (list vertex).

(* Each pop, including a repeated vertex, costs one unit of fuel. *)
Local Fixpoint run14 (fuel : nat) (t : table14) (todo : list vertex) : bool :=
  match todo, fuel with
  | nil, _ => true
  | _, O => false
  | x :: xs, S n =>
      if existsb (same14 x) t.[slot14 x] then run14 n t xs else
      match next x with
      | Some ys => run14 n (add14 t x) (ys ++ xs)
      | None => false
      end
  end.

Definition check (fuel : nat) (root : list vertex) : bool :=
  run14 fuel (make size14 nil) root.

(* Previously seen vertices owe their closure obligations to the caller. *)
Local Lemma run14_spec fuel t todo :
  PArray.length t = size14 -> run14 fuel t todo = true ->
  exists P : vertex -> Prop,
    (forall x, In x todo \/ seen14 t x -> P x) /\
    (forall x, P x -> ~seen14 t x ->
       exists ys, next x = Some ys /\ forall y, In y ys -> P y).
Proof.
  revert t todo.
  induction fuel as [|n IH]; intros t [|x xs] W H; cbn [run14] in H; try discriminate.
  1,2: exists (seen14 t); split; intros z; cbn [In]; tauto.
  destruct (existsb (same14 x) t.[slot14 x]) eqn:E.
  - apply existsb_exists in E. destruct E as [y [M E]].
    destruct (same14_spec x y) as [->|]; [|discriminate].
    destruct (IH _ _ W H) as [P [incl closed]].
    exists P. split; [|exact closed].
    intros z [[<-|Hz]|Hz]; apply incl; auto.
  - destruct (next x) as [ys|] eqn:N; [|discriminate].
    assert (W' : PArray.length (add14 t x) = size14)
      by (unfold add14; rewrite length_set; exact W).
    destruct (IH _ _ W' H) as [P [incl closed]].
    exists P. split.
    + intros z Hz. apply incl. rewrite in_app_iff, add14_spec by assumption.
      cbn [In] in Hz. tauto.
    + intros z Hz M. destruct (same14_spec x z) as [<-|D].
      * exists ys. split; [exact N|].
        intros y Hy. apply incl. left. apply in_or_app. auto.
      * apply closed; [exact Hz|]. rewrite add14_spec by assumption. tauto.
Qed.

Lemma check_spec fuel root :
  check fuel root = true ->
  exists P : vertex -> Prop, (forall x, In x root -> P x) /\
    (forall x, P x -> exists ys, next x = Some ys /\ forall y, In y ys -> P y).
Proof.
  intro H.
  assert (W : PArray.length (make size14 (@nil vertex)) = size14)
    by (rewrite length_make; reflexivity).
  destruct (run14_spec _ _ _ W H) as [P [incl closed]].
  exists P. split.
  - intros x Hx. apply incl. auto.
  - intros x Hx. apply closed; [assumption|unfold seen14; rewrite get_make; auto].
Qed.
End Search.

End Closure.

Module Certificate.
Import PrimString.

Local Open Scope uint63_scope.

Module Pack14Data.
Definition data : PrimString.string := "u<\tPM9?^o9O*LP0g(C2Xbaqrvd)Y27f5)5Q#2TnK+LVX&L4ue9jB>s1HT4'7MZh[QkYk7\w\18uHEB;\T9E1ZXqs>8Ii`qJirfe^;v4Y=zf,Bp?S0cO(KW~zE_P\*1SPiK|?Fq)1>ukSSD|=D7{^5R+#O4cN*[PCJ[V]Q`%u9:cJ4uAmo;hJ]G4@,Ye[ib_f$'9h;E(AbL)3CCm:Oy?yn3>|VZ`*dONyYQ52V'Qmr$TJ@fM5Ck[]mj.96yPHy,E&He=#9'#S*XP},*X)S[O7QJZI\ewA$m8ZA6rR:X*G6*==7~eG.5[Oja,=^-Ps?i9NdjZ]H5?VLnPHL(/<_`5.&K>=}YO/|XB~Rzh>XklZTAk@@ffY>VJ8F)L$I8(28M@Z;@|E+I/NicPpKR<-0buS=.iS]bRlQ$KbHCg2B8txk4duu{4wYUHh}bd--(A;<0t.=38?/AFXZTpV3fh_`e/vw*w4+Rv'+B:,$e/>y5mCH.Il>,;|$Fp4/hPAsBCL9ik:GqA4ZT[jihU'5bPNg'd)(]&GMR4LtPMUdS_w@z}BKCC:a1r47\i<t5HboCd4qV>R@7I)sNIf%:h7.s~jS|w6sR_\;_P+~5G(eL5zBfGkX{4TMb1v|`sH7?hse8KMoZ)kGtd<\%CqqZxh>S7/hDz_{6\-M|6%7E.fgo-7Jyo[y2JnSW]G(n+W@Q#*yZQ4/720xt(I_gtd;5UueOv7)u?)mlf]h2oJU?$00E3u}t>{u@sprbxZ-'#Xfx?4`4DV\LwP7XKuhtDf}G?W?H,jgjiMUs3~$x#X;zZY##8u\qQy#|^P4-~&;x3C)o,M~U9KoC[@z5Sn}B-K,N[Z9CDA5t_\\b?1nHTwpFS=;Zv'%$*indr[oxN/ATVWCT]>0tNwqIyUkoDS1e?2y_(c9*uQc?YpV3nJ>p%}~.E]9*-6dwedwEZv{Z7OE[pA\npg[09^r8Kh<zp|gjZj~b{O?XIv6@&xak}WzZI.mSy\|zThhM]S?Vn:?n:IZ8O]k7oh-[}.NO&OaMifUq`t{S8w=n42VxlpU9=CmPCNuvR9RCm)cLX`@7]Qx6x-']{?;@W\3xicFo]z&J+BiFrf'YtT/xZiQ{0l#bPvj6:~xUx\cb}jo|3<uT.P>0or7#)oR8RK.'A,*f<0D?&nI<V'?lDhS\>D4^SP2Zm00w.Rz30uwZ/`/~=Rco>SAfC&$\9m#kDJQg>M)XlQ0V5[uOL]3N]QAfvI/-Co[jIy.e?0>,*=N&+mza8#9Upq]>_:rr2vRsv'q:@D8[BEa}NZ^cE.6GF*l2PO>M2eq`'prhz`'M'`x>hZcAfU`U,l)?oQ;E-3&:bN*cN\3bacs5U*XVj.U2>1=]rz)[yhZ106Fn)_k,>n|5SWAp)HA',=#XHqV[QZwv&{RNoCTbm%(G#'Y0);tM>_0DZm+yOIFhW9);k(FBsLc'c7>^`qSc2ou.QkN~E*4%j=NqpimCG1bI#*s;k6,^=pr*Na~AWM]J&#V8-%0S]x5H{e5~J*37tU`L;C~p+p08xrTP|pp8nR;zXb_ZFGIu;o}5Mu@DeKjH.w5E`V$B:,wt03^8<-H|)LljVG|I>2>gZZQn<cT$I+n^'OYCWmx%\s.4eu.:%xA5T,/GAVbd{P(M`2;{amh;oXC=)'&]Or}GN,%2K]5fQ{$E_=~51%J]9l3X/O:1XT9}P4)`7X/(>P&`^M|f57<$}Etmr8*DO:f)dmNV,VN_$=Cx*,.n&NNiUoJHRH`SK}98mn#lM16S4c#|;jt~UkC%8)%Z7Dj;|K^ay>V986^w5a[}N(T3;qgaQ'Xji@{KbR80U5-7te6\F5#g/i2.]jTUlA{#\d=Z<0:A.mr#/c?&T~g/UEOG2A1}e,_QvVAu@.OzNi-`GSajdxYHNm]v\AU.f^@qS]iQ5~oYX+M4ck8Us%ML&#e}b3Kji/wi|`vkVRe~[i;l=31eOOV[Z+16)7C9y<UVP@9|gaY.HS$]DIr@4HfW-8e>GTLn3BW0FDyiJwR1$woD^rD@f}pj9J#hJy-zA*$Q.fA&jRQ6wcF//=mR>{'`X$[9{cc1|Q;pOq,NG;9Tl(o4E;^]YfsW7]{?p+|0-l%q4qm<Ceo74G)UxKe|$AYTdi@Bz%KDldHKhSWV2^O[%%p.'[b6wUl2TV5JP/i{-mTETQi:\bQe.=Z0h,4f4HOPM%jmb:)[G+a*La\/=4i??:EH]{T(#5[h:I_63:SNDo'mLRCVAPHTzsEV%[zz;3UT$O<'x'cJE@VGgL9ne.%&N-m#c\Ktaee\IS.FCivwBf\(u-`v&J(S[*)Mf6mvr0q=F,FoW]0j+sCle~=k&%xh]7P)-rI|BG?Uo7?Ddprj<%V7uXf=}tQMauct{Sp^8$OEU/8wd>)^[ka53Z#`tH<T5A<alZR_-/L~icT'XN'eZj@8|?[*;>noMw~t)Lp=yx8}tsEuh]IHFRe%zdG?[_=XfYKc0v6t,\Nlv;a/(:duWgT_I)D1UPH8G5P~RIqYx%Nru$RB|SY-|I5<EnWJ86)E=C;}5?I=G*fjF0I>r#LG^gM}kTF&^'AQZ,wEy$uaAqCRcI\m>).]Ch^}=CrMd}gF.UoYMGC]A~lQbuY'GJYe]KpCQ^+&</R0y#IixY,=PU8?p8I>(\]e,IC8TLeAm5}C+*=`~m{4N2/lWr6`38?@+AR4Taw[&SGaCsX3=*#YV1WTYMO\H)(NOq3+;caF=A]xoui}34xb-q3a7cXSB(NaB<[bP(v6F+Ad'qN#=liVEN|#\qRY9xm^-n:1~zijtu,?n~#T}'%mXL36J)lwC0KNS^#[P,lyfwhDIm8YSaZ>UhynP)yeDyhuhN0@Dv57ONG+}`jEv?C1=1hWEqDL.(Rk|X4g}pe#;gY_/,+p`4-_$^3L'Xc8U&H/AT.w0zv=LM(9<Vlt`{z.)Xa@^7aAN^Sr7+tOJix}E*c#N;.gT}6sT|}B&BEA4.+w/#^^MEZb^#{%KhO8';m.8KRn~h>a}C6Stfj~pp5^)S=ve[M5~kg\*P&c5Ambg$r~.m<U5B}'bLX*K%($'DPQX>H/`}y@L:93SK86>ABIGH7VpgiV239ZRyn%7&=(3?m;^|tSV@I*@p'_7W.S\@s7DckEfw4|>;F|5Yq#4Jr5<w>LWGET#Uy.9U)O(tz<HH$#H2JRk6t&^%}YrVaO-8n|z:;S@c<;(f/{ah:lO89.2ie{YwR>J3q6hh|5W~Z&vM?|-VkXNT>2,;d_7K^YaQ\y*4d7+-jAx(+}^z>wxxvMQ4Vc~{5U}*f#.S{#AmmjSALtt;DGX,z\tgb(nJr|$51|vF:PgmV}h6(u9-wNTbBS5(=Z$02I[kl*qiezyp\Z{0qk)SMk3e3n81S,+-K2Euz/&[G%EDO3RY#1QGw?Ty/8]J+t~>4V)8:x6o4}g2(1enO^d4[]Ee&rTTtuw+Sg.Tx/+<FI9ahTk@0f7FIq&?#V9}JRn;Zrx9@If28ILTSv<:IoU[JkmJOC3-H,bj/.=dY&\i9Pzkn1O?@UYk^h~$#XwEgc#:@A$m$>xT6p]Y*}sp'gue*lgI#|3u9o@6ml$u{.g1~?*{~M|}3<IbK6yxJy9U(Suu$MG,?uj;xGe{w:$3lwQ]g~CAf6ywY1RE|>S+8/Q.dFKeoklj/8444$0*cdi-WwCp-da*U_^{~OwEzm$*~>h`3'#sQf./.G$(7L&*QatJ>-l1]cC$9.^8GWFuxnOSJ#-d)1J]gTFhl~NVcNX#.Qp*D>cP6VHqP,m&|6m6~Ob7UWfKomJmd](1i5.k95x`aB-J3<~kwE9-C$S)D|'vf/K`1)&mHhKA0eb92BYd/e^BU,U%:&MlI}RL)'^*/d\[l.gm-:3u[.M*S4()_p\v3|E,(m<T;2U63.:XbSI6,eWE`|#tgeVYUeg^H+2vF];3w37bZ6qp}e^|1+:Xs0s%p{{\v,5H>kogrn5Y*G`B6Fg?0h+e3/'O6':&tqTLmQeb`fpi+.1xu'+x>;>/mtD7g)h^YQGRdumqXI-t;C<zN7/j&MAPY`20DZ%oBMU{]D`taUi[XYi]1#lt[o*GP&R@s#U}ff%oJ1<Y*hFd`8m0AqFPtSWqp$/aE-~wc7f:%+?O;YSEZEAZuAfE6+9Ud|N_H6qN*b+r\#}E=m_?+0*B%_hUh95D[r,)iwmX#8X0.T]eYv_D39zVNoMPmbrn_D'BRX(G8,-8ZR&A;_S>(3qg,bJW?;WI\48oU<dVuB6M9qb'/*;%F#RXPD{9EB}vx,V5w]8%kwMbE<f_or8QLCsP{{{o.r1-\96v+q\Iu;~Nd_kKX|v'}8YkFjL[6F_y#`_]W2N`@.,<?B>)gw&qV,MTN9&Q#}0;mj*:t`\=#MUif%,*R3kJDI4So.JD9<dMWx})Fgo5+Gi>hz#n<H)FuNoe]T0.PH@aa?UQh|Q4r~h0L/Acy1v>:r'/qwDdCNoZqf\^$YOdq}RRBK5||~/D*A{[nWvcVOwxUVg}KQwMs5Q~G\^#]hBgy:8<w]96/zVe64F}+LoK/xwz^xAC'I@42Q|Hn6g3W^UXu)W:6%VB#jPYjr7M579M`|v'VJ+6D;uaMzD*XPD},2Myeo@D2aC8J#[t&=yH{)e<xI||kqv&A,x7nSyDb,yt65DL[9CnGebOPJCX%Eol#TE6%fLM65QMfyIuL7AFhK'Yag4ci/gnb*NaygS<s8b\rz3gceYK@cV]3UOe}{)S_~UjDH9M,GLihcq<S?3Vw;qhlgM6A=wNsa:aVXmsMr+;&M{9=fcOz(c`Dl{zvk&0d8U2$V&e=g0*I-&*8_w~`;z_g.<o.4HXGX5Wg1?9uL<um118d&rrE.#\-J$i4O~mhgQXz^|#CvEvVpG0qDLz%@eQso>H'6K;HY4?;yu;>TT7<NeOVRL>B2qCUO]C=Q[qX(ALpGoM,iQFDsg3-N*q*y+X$yp--l7:DO%7*wtpWT#6tWhada~e>ct[vwStklXf6Q\kZ{#fY%(KINz{B;D;&KC*&pq-wLzo&qXK2f?K3dYvSY=YOHlH{x@U/LgKGa:VicJS?CFs6>OR7V:['?A#`Cxp2~)=D`Ym+M&GFA6z:~_GxuHIz?Dy*^D)AK5oX,-x7<ll}.>?PS80rJ-%};_Kz&Un+sR+.f}K9%-%=o5W8'JZ_PIRry.U=n>|ZL:d]Md_CMu@[J>3X?9%;CG=`<VMP|cuF=P{$8&&sWA%k01nX3-NilOo)#Ka[bN`XoQ/95Y~IqbCEntTJ\LE.VDMRuJ8~fpzGIMMvpV9rq@<r'TQR1^.J)V,}s;HQ/2{.^kKKkwn_5Zce^x(t?ASN'QtZdDgT1rfr9Nr]X@J3OnMu_}8T@pC'8lC}%Qg=_&]kW[sZfY7[6Kw$c?L+~FOsx]pt3)6,6vt7lA@)n8)Z1=|FtSYQ%~'?BI]&^1SV}#3^gva;K0hF0_sy&G.$j-kV*GjJfzP@})bb$(i/+N^kH&mcYic5:Z#-EX|y{i+D3p9sU1$Y#7yY@5{$)$^O8nLJoc`5if38u^;h4j~'??pEUtus|Wa0LNnp=,lUB.dS?bB]WA$_bJ6O/q#SH7KZldHFpoy4)-q?.(-PrCNDK\cJ(&`}@#VLVXF`9;[,,wlc04O.qt}|L7_=R'Ugnd4xdsa.eJcEgttV`Qj5GCSPX_,Qysx)qlAJWa3H[it3W`RYof(g5j@Uxuvy]WK[5EK7\:@-G&3ZmP@pKlE=#j:Vk+9y3c5HBjkw0R&:lQGHwtUo=K&vQchRv:\BIf=J,]p[NX>RAPuidSW9~bezJdDY9?5+U4+_2vuje9pG?2<Y$@x<~YJ#GO)EtI)D:UL=BL:&vv6=4QMY'n2vbJAU)WJRDfcM^,AW/@0n3#u%|]pB$/QH%I04~Y{_3,b$j7{#W&\+9w7sE~@uQ{%O/x<2nSink`r80.__XGM{7QwbgA]*{bD$P\^)B|'d*\%2J8Q%{n)=6S6;yxwDZKf}3~jPqxZHSjYUn{3KbHcc>7hUdJ-zXbJ2w&7LyR,)hoL_22Q%{t.uto0_[.sl#'s/JH8&Fbe1QKl@Q9c;IunsXb_@|08o6-/v/K%EpDe^f=4.dH0t@5eU:u$;{nbkU608D#DTf&|hJly[WJPZ*<-;o,S<u)7+d})Hx+$9@rJcyxS3}E2%E4mdet9taM[svvB@4-*0,>?+`fls7]KS<rOP\$b)1RD]tG^k{#9d=wEr3aSl,MA5CN<*.gBMu_mA\=7v<]~/#&2?oe3`>c'Wr]$Z)5wzdz@C]|tA*5Fh6?J}J;Jbt4V)Kl_i9*fyBz><Qg`Nemhu}uHIQ5eP\`AB{P.bOWPYTUB~,EHQj1R$e#WvVHo7Qbu`/Z2Re6J7&/pngWDABU33%A[EHQK=;8>MdB2NLH^i;m@G7GY=m|6uzlJo}.+U3?~8]v4d3GVUT[O,)7c}8zUEP]gBJ|J\MrK/+1vP&,E-/cxl)p47O]<b-I$O*['D'<$ljIjs|h{[r#G]{2)1PXAQyt`RCkHW~*0]nK.DXnFr</Aq4:-9w^gFj:ayMxe~GQ+ymdt<>UL@Y?Z2tN.l$#.-28qNyXp`h^&owp}+hTo`5U23a+#g)qc&4:\='Z)0&ID/>Eo&tMg0JIwZ`+N]'ZWh@)3FT4sej7=G[9NA.*LU2cLmL8Xkj%%=6fJ*et0QZKV)1L#$?pAFl#'u+k*^NxDc^o+7<[a2YZdU2G76Ez0k0$%4@0=rN?9K*y[HNA:mGs?8g(\u_}#J74{n%<];RkQE=:{qpt^0Kp]\oFx]cizX,FcHeE'$#1e]|>F^:Rk4dZA>{yB:[HDuYEcSZ4q1--2H/7|dKyq:2a&(g$\up62Un+CwQx.H'hH+;N@VmM'.0g^/qx^40aoS_?u=}1x{6~tcLH?cT@R[sA4DPZc80`$8CqW5NQM=MpHhAp$'xi1@%+vm>iQDY;(-+/4&TWM.f]%@PN&s=H1k:Gdsjz^{&6M2S#P@&+eTpig/{c^0V'C450?JG'AC/@%xh,}v.):qVCugV0-NK\nfa\_Z+_K4p^wj]?>TKT4uj.Tea@csz{hPxj4{xQpq9QuZSO)`?Iyyyu#9RfUs:Pj7x_\C]X{K<eDe&U_eNp,Y=OsN_`'rW[]{.'^*vK[ZlRdd({4?FI<N`v@ck|9qk{CO'1q'zWx,lV6yqjp>(>iwpGmv@L&K>Ov=yg&Qcww{[UFN3C&M+3,*@T[9DWs?THCoJ+H&$N=KlEEL5i4/{JZ9I.,Du@j'ly-h}2AYiY4[<w9G:m~e/%_;ob84*CQVC:`iv9Yxpq*dh,G-|C<a<PbEYbN\TtS@FRU'6q^rv4q~*T>$-:rJKircH7f0Ph@W|-a1>o,`I7/u6A[tukp`l5:=c>P>plYnscm<A>%uB4pFOdXTZ4B?~H.]gi}wx9t:BdgA:r^;G[Je<c(~{*+`s'=_i:JFO3zYufVG|=n}M~shT?emvtq;6*zNYZ)x~69gB3^C^.I(@1_CG%mP/EdExli.V~]ct;MoaB3w6ez)Ceq}ajW5NDSF`(Rj.qY0,+Fb[@$TMA)bk5*=G/`i+u'zsz7RQ`oDk?o1{i-S;k5wr-a}2:%KghWkH7~hZg)?Jh/'gaW+d#9=<P7Y.m&&,){]\<bIzN/7~lwEMmcVy:=M8T.SCMq:`um>/1R$hkfGGbR|gr(y1PYXFBjE;S5t?8fZ0jh>Z5m5+i*nH#9Yb:@qoM|oxUg*RuCv.+V:i.R:-f9_A$;:=H:OfwQj}([ClRd2w\,CUVyGcFoNy_M`$r[dV0f8I)O+}&n+N9Y~v28Gi(V&O~tB<IHTY9%U+gA}MS3x9{t_ro>~55~<Bkx)+qA>yOI{[F1q6]hZX*`cn'WKgvppn42H3?oKB4;/5;;Jlchz7pvUhF@4)('*g%$NP9u{N@V(yxO/pXQyOq\}r,;kmn(6vSnY>[@&%B0}|qF/>o1Ft\FRLxnpX\1QeG(86Q~.&E%V5@S~8gWa)^~Uv#y,E]{=S,#K]EF:yAEzpC,n$QIJSE0l\9($@=>u>Ei9{^%aaVi?v:lna~y%iBtipd%{<=XY/?CV[ojMF/>XNiRxD'C[opca.9Dej[xDym@T3KGi'<5]qRP+#9^S&*[8%VzraeSrMntPKz,*>wJAt{<ZU10%GX.OQl?aC[E<QZeO$`zKcKz^tpRcS=m<dQ(.9GjX3G;8m%SvBOo~n.nk6)+^gRDC?SVL?+XJXn|oX\[C+u@l|0Z9u-HkRp+[P&bs=[,eDk)eVu:@G@9kJk78V<:yfH[`uC{w/DfGxD3EBlgU{yA[F$~K{KD`=;|;{|[QfYHN6*s*HoJ?ctK-gOD46'xX?UZ0kDm1/f[TKs]|-RjClui*$J`+&N&Xa{jkr$/xqJ?$WqL0gE^u+#349**dZnGN1>xi\4ZYY;0t>D,2U{i*q$*NSz\>LcJxD*42]P5X'q8D:cf-^9[Z`X7IBWhTJx+t$bk8<1:E/::a^m>LIUNq?G8%it6;/v-K&tq*m^<9#845|W:IQcU>|5%(:$7@/Em6UrK[YT4N5$d`eA13[)_Z9\etChT82Qk]Uxu*des@nyJ<J)+V)t_\+7'1nssjbXR>Iv/,wKJ`I(#(9U[6};AW:%q#oC(Fd?>Q79<1'HlW=hbRQXAnWfp6+)pCCq`ckCm$_u`+q:IW%(coypw7B7=G@T7Jl,('X51UJe]bbGVY~uU)#oLnb61BbRJZIbc@aho;4u[k5NNO(F3UOE_k]9(0`cPc{ezsnJwcC2FPg>?Xh'U{>L|f3X[lHPRMZyZuQ5{D+LmbHI=]{:c+b6D*+[utA?bN@?908|DW*DN3x##L&rE8(b}D%$d\wla<~{hf47uswU&)a)NeuY6or(k?P39gL++gILAp~r6'@Qm\mNsz$q~|`vt7=mlj8&)>[]1#Z-jx--0o|OpRSiBM8v\3FHgpN#Q+tGj-w'}Y|@\YO26iN@sM47*CCa$aY%^ba4D@_l*hx$OQc8n;KS's(;5uN@t*z`^)O:63E,L$j5OnrUE)HU:q<ma_{jVxY}e{H5Hq':9ja/@RL5PfOYwZ49pEE^K8*9s[zJ{.S?fo>.R2qAn;G$^xa#y'S`$U[b,yjCYuaiw?&E9}ohj32AM/\xvu4ye1l3#9^-q`Wt%*}sJ*e`d0ilyC~e1ZN&wB[>OcSoI<nOd[NN8BtaXy=-+<xM9n>9oC_8.A+I\?s?LV$GL%}8-Avogm]YL[fWj18,$jiYF$&`iXw/FydViF.nNWy;h;\q9/l[o][Z}v;5-:3_Fy+=@=&zh0E&('=aHC.yj-s5X&/=.7$,l]FtuF`]I^Yx__59oyAElURA@eS;oTZs89+>gA,.w{f).._gy>,a:9YI41e9\UlcXo*~Ofw\)L=4fcY,A|X16XDLyGl.::;J*7,wxFr$P|txj{d6z7mP)*~]mt%{xK[wsX7gAk[QztCYd,;@T.i<G`x~rhhb5mqg[<VB5S(h8PA>4ahzcV9hj#6jv<7{Z{F'&/MVKQRu7$ZLZv'tw]lUzI&;CK(Vl/I=qy>YpZHL6D\sA~R`=(O:>O_;X$A]rrjW7)Sgy72}JDvoC}WMqB7Y;6S_nA*2IjaL9GY'UchxxP1P0*;$H;8ec|*0FQrvimk<yG$`K4H/Xb6%vY`1z_'NvQ+^,0CH#aKr_f`f5MyubS5tvt-j\B{D4l@qIp>8j7#&RWxEwDkkC=`4u399_us\LBYNi7?1ugFRBXNiB>,lw$w$LG'B$M0,4WrSwg+Mdd6OJ:.:|]V*d-f8Jm6iB/;fw{kv3zyjWkGqYN1)>M/O=QM#ZgvkdjFG29-J}&knwXeNI^yh(,k@U>^%yU8GOa'la|ru,~jz0&TYDaGf,xkjzV*?=sLusZ5fn6Q0KShG[(;L&}Mi8T:_1`%K36:/]%p.Wc0eBKJ3hv/WU}sMmKnV#YSyrT^?Nrj]i}{JkRY^ga#NwSj*2(QdXOtJb_(-l`r<5X5:mbkRMVJA3=L,$y):/,^qEd<{+~8WW=F=BQU}BgO~5{W[/Mr;}&:SdQ;Lf9}&O+[??A-SEuU~|@(2E#t{xg)@0B2.E=)aH-0ihckiZ0|L?*kJvV<i1sDMn+c]#7zg9(,q[VC)6T\4}Wu@.C\7n+XyGT;=p8|`OlJx_YQ8RiE[lvhxjSpJy5S+92&sE1ZsdZQ3<AYMruiSn.)NPFQ;HEzO`0@,*vC@HAz[*\S}4DK1%ilyx8lDjR0o}R3J?X+]B9^$r%%w2aeh|n+B$`21_|:#wL'Nw/Ukc64WjI|I1>)}Ct4LwQ)LP^0\ig5FMAF0WnS<0Q96Um^ZW$S6}K^N*Vr}.|>0`@F$grWwB@#kjH8mRl~^jtp8L[U5LWr-EnD0Fs90<<6gV*2E1g-8w~^_IGCxSv,N-3o0g{]TPbEr)~d;Mb11AAENouI\>]4TfFrDQbK[uEc4SPN}PmhX*qdayz9S]#q3kqga9'oqN(anKC'-`%H3hA;nfTpw^sjwTcRjyQ[X#>3>nkK;M,,F(laG.\OX>@s~31F%BI+x*t6%QKWXx0m.IYGZOMh`v{X>W#EEw&7Xe/:.`^1_xrAqjf=KoyWJ(VtBHAZVYe%GxnYX[Qo{s#BK15ORh+i018UY.JB@i&l]OGD.&c%LWML$g7>P=FSR^?0Z~1wRhGN`~w%@PL-/<<.'Kcy&nj7][`E1=2Qq9/[xEpC}6H]ii^q|ylKemnF,^z(Xup@<I0mt%x&dZ`B)cCj>Hgnq:a|qJOMcW{FK\GH\fo.;[^1S.qmXrud=11bRAY4cg@vR]*iMe-8l<R%tmF#Zt4<RE-Dqr}.FcP,p=iHuk_{N.XYg9wXqu98*8e}#G)~WVG<-7OshYuNSrk7+YTAsTKy;-'&W`y<Vmk+Cjgm&}4b-ez-|'R^YC<KSQj)}Z+Yu3/HS&q$S;q'GN7<J*,s/31y`Ac\LZ0{w36,_]LW59Co/}-:E&-H1:G.Kq\z\1@.t;YWL.&*1tB9#E@825WIL\*>)G-w%a&Ky;a0kP:KP]I4Y24(/k(W?h[l~OUKb78ef%adl?Mzp~xGGJH}FK#a#AIM{OI14gXIJZ$$-)533%Q~|6^$=nZ\5F9~O`<-yOoP#Q=JIh2-}zw/~w.4zfBJ{)uggaGcT}d)}>=N9H7~0cT:KoXfM&fl,^/h?+7~,kO/\h`Q:n@2),K1Ph5%pM-btsxR^)'-.q\o{T/O.RIA~3RsS-ouA8$KYf43:FW(-xSF6mcjuRgs%QXT`a7[V25/>;4-rCo{#4C%3FoO8:D.cl~3CKICtE$x%uw,V7:$)vv\6W..tjR8:RtPIeU1Naq}wwYmc5yY=8}Tp?7`@8)Fzp#$d`zJ:9Lwhp6[iMM$HYfL\})wL(-^|D_,#4ir:pqiID:{v|ZuMO'7qu+sm-yvb'y`krNQh`}y.e8*z_ydIt2D&yhO^RxyD(PglL~-')YLifKoV(oG\(`hixq{J4D+XRW?o*hkWv^5c}0X?eYD-/C@B)gAQjh{2x>8(A7?tp`K{NL&J&/djD2TCO(Sr4`n%>-Z-D34K<C.+Vrlgx`@^[{nFu;wZ-WT=%8^d:EB5*(m^E<-o|X??a$jThP>E`j/|te>x_WuBYRJ?9V~-@N-6ne+]/L8_M80*f+Dnxp\wNX<=ztKg][MRfbjPA:54tW]<?_FpAo#C$LY-G+lvRg;O3m.P#Ao#xXxN?`VR&`0EL+6SrP[fOrG%.@hWB$|/QUK`61IfNBVjZ#$`krdr<pM<^m/v_\SV7E}x?0UQQ9ctVJ2qv5,*0YB736HL9TcAAZF#C#\@pPCV#Wvb\H8G#EI5]-Q=wNi=f*Fg?m/CYb%b>vM9)WJNz<MzO$^`VE6f.7l+{rs:Vg5VB<xUg<.CS67p;su5Ti&Md']D,n3vnHyMowSlz#GOgphRd'SO;jKleA/:~lubL;,&(f*Iw7u/:.wi,FpJ}i0)$)r:[[9,>&D19w`S;E9b~V~nx/iB;P=VXEp'HA(j_[=ff.4o0E>[B.EfR,wC.#-/<Z_eP/|umyr?p28}n\wd2U$#yj-gX(VvXHb0V<#&9::w]6b5phBj2'-\jiKcCkp_+1QG1V_#myXSRR}MN.cUw%8_hUaLP9[UK{+kk2I&.bH>`d-y0ok'0{JTkk}sZF/=y5O^Ho_z>#2Wf(PT}|}+>urPjX#HR?nkW7dH*=cTv|7/vqRX~XOm#/<#M4f{UfXH4aY[\JYc.=SwyVejrygN7=KPd$NY{YKd)n:82(4,LRQpDAH*9>:P?|i$;vCNJ4J<'0x{rIkM6`M>MGLkt%:3_lyFkF570l2jv\5vDO5F{vYKzK$axUow8pHU]z7<f+ln4ker;Jk]0$t]8E6O2_3Ev18e{Re}xO>b|Su~rs7R0_~(T^&7T%ECHj_sF3V*A[<XFToEHhI{w{p>L_,/6*mi=o\JV?y\]CTOZ)E;gnV'\5^Rh}1L=79M72(,215r+=5<Y:O97-_FgIvNXPaAuY@OHb]^\m.kXUZ}1F/V;Hg3)&T@;G6c3vq{;rG+xhq4G'P?VXPURKk8mXGX8_e#OE`{3T3$y;~IZq?@/.cQ9z^n\^pWraFCg~MC8n{]]j*;oe(wILl7#d-=IDrt|_av/HAehv[4T<zsm?-w*~[Q|5J%d{g\~)mDeidkM+8&UdT&<Iv-2Yt&Z~$zNg=?q;f.N4w[pXPGO7N%j54_]iwSDy4w2=XO9t<Hsi#J.{SvKv@myiV2y[CkV~D/V>3E@~T4A.}wr3M|48v]Lz`,hAR-[p\pL^)_z{S|=^dnSM&kFG/o~UX6tdxfrRN?5}TC$snOt+*1jV[<jd51la?'Dh5AUteWO@YFuS-kP@gy}@]/cWT[],~tF.>6<mv-B(?|gSU_y:NO1T<0}4CN&alD-F8nf:ETyBv89z;HVz1lo~VqRU@4#c/g@LjC:1AK,SO_<g1sm'Sqd[/oc)Rhsw*5qm1<+Nrd/tsSuLGbrX\DH%7@]Lc_sdz#?=0qqItgqKL3{95h/jK3K-qVWw)ima_'}2f[k&m|ak1;Fw$4xeg@6%DtgS|%qGZ{+QXBOANH'lEj2lmo<&BjPDvEko?L7|8/*bU(Cc;+iN<pe$Gl/af/sEetn58j/QWTyl_iDZa\?1Sqq3,C9NbTfwbiU\RhC~N0mJ|_n^]:7Z#-|ZkQqFB8m[5HWq7~%tGBx3j_Xt<?@kTz$Y)MW)B1+iSGC,5l~>A]:#7U74*^nMgt(4MaoQQoFRH7S{zp=~e(>.p\J{8nG`8xeAS#iyp[~GI&lvNTyN_9k.@0^-^S^`1\='Q=dNyg=^'OI9^]{9F7;0ngZD^QO?es3HX)}9f(?hXs$^`jp4%lYFqMa?>Kar6tTY57-{dQe^TiWNCKOY\w<VO>Ai;zNh_#,2|$pEK$G.UtS0&5wk39]N\D[%7q\)UkBMa1xfK+..Adz=t77KN5#if`mvlA\?@.1-Cy7DgL$t0[i,CZlmg1{mjd[754jU\BENXqB*);4<meDh_o1&K/r5ThSirdyjg$2fwO&sgyWt`Y~i7i+)hnn3HoC~=x(<8G{\/-V1pYZn.5o/t\HAOE)lBDF`|Hs:C*cUH9qz`p/z0h65tpBb23V+L?kU+g4Aq9tHw|RE>YCju>hm>]ls.b6a,_+ffH\AWHY`@W8\_82`R(gR&qPx7)<CRw4Tw2X3c%se-S('T*e_lp89I4/pNBp7aaR,L7%o:#en9{*s]'_.'fGxCJ:gR0RKi2NkdkCRRa_:s844w@Rp|pAQ$F{#AC}X~fSdz<?pgfb;g%+H}VLegez3}y5okT9jRpAYjkNThL<di+?u[a(zcg^L`r8~^&'fPYqMkX[0yPy.OgFamOx3nm+qdh(uwVM`=@zYy2<spV8:<d,{htdiv$>xJ{g+kpOa{N#lIC-X[$sW6m,azpQL'|nEOGfBm}Tga#SYYRX0Zi%6.:Y{PC+TNExx8V[C*:R87xY8`$OFQ~fM/KiHAD10z<>&1G=(Ch?@Wg,d=Wa3z}ZP7*l/Ip#5VJyC8*bnfTfBAW&=j/`?Mt2>0<y]V:Xx&F&V]BlxKEX&8sue(WunKvmn9=:[Be?mdLmQwP~&Wf,o=;(C^Rk#1)kNQNUmUO0sJw3Df9Rfi2nw/E1)O)w||SOV,]dd51K8|u1g7K_VT`gH}BKl0a3]xtCMa7QFYXqaY4NkvR,7rr(QCY1kj1:ypHM&$WfYz.1psjBm=L~S8t=X}R7GEq_mtu=T4B1f:STR*$PP26qzMQy=i2wd=i?LtcW&=Z.{xK\w-,i3?g49KBFZSzC>seVkdo~-zfb`a|G(Q6opKBDWmu84\kk+n{)H><DF00I6[x7i{57|_*td:\GG1If{^u80xnBo4VFiq'`]y`emNu6\}QR;|,-x,Z?fw^W=Rf3kM.7S}78I(n|F[%nwnq=#h'EHogMG4?1,3sVW2yZ<rOWmEd`T;Hq-$V5GqCQ[<EuHv`.l|V#@+&-F?t$zIb)'G9qlcRqrYet*z|Q)1')D_JcJH+i?1J7j&N~),4>|2cB\=Vei`<\D,Pa9d%5R3%,|N;~qH*#z^@}9xkk\J:Mk;.gPtDX=fklVL;mO*dmg'juws+ej)r*>f+Pdu_k2=i*1o0E&9/2*Rs>y9guOl\C|7KZ6;Y.64fo[ldc>_(^wI%u;4km=ur-Wtr#*\?zu3;'f>0x(Mw8d,i^?an>ndm]WwngG2%ugS'K4}j/0'PoeTK|i6lBhdW>]\7^lS?'&4m6b]?M6GdfjyX%#WblSkn*o46]t.@Rr\<];tsVsV&ul?S[e?>sMT#z,/SZSR\qzWS&WRt=R(z+=(|kn3?|9+w+@gM$D:EHT7;_o^'2X%/,v}xws<gOPR?vifQx)s>.;FWg;-&[a3IgJ-^=7R%0acDlSG9n02)hiHP?2IX#{P>mHP0R::Wnu{r(~Nm*kHY?KbpQ3'oX)(O>1Z-='.Ur>Yj-Or$;vb.I5:]a,K]:qK1<0$+Yg|>F8E~)l#Mj\Cx@wZxie.aoc3Jp$,C|&-r:%92)2H~/$?(pV]gO5.I{Gx;IK0?u@emp,7=ADQt('88@IRKkBdo)+t+/'e/YWaW2&LE0=Aa<IPg;ZWU<CU}n^*Oy:lg~|>+%7qVR_UaK(%+6GHlDBS|f:rt7YIBj2RP`Qrsq0e:@8kgM=SAbHRFhl;H*|=xX=./<Fz&3fcJ[GG+d9Kh&VuiEa,qBvYQ[7hL7h7n'Okmno$ds-Pau#I'gsb[Z:r1oa?/YTj99L^dFZ@@<4e//j:\Ht~,<a*:|FOFpd'RSq(1zz(}Da7p?Kw)@QiW`0^kl[hyD)|7}38Y$`E/CT9Y0/ao_HNVb&j#xBdu$#wv15$\~hFydHmedOhB3nZw~|`h~7o,hw5}Ye0\ernVfX(JsORu5XWJ':t_~Z$UC6S{KUr+Z3cI)\w&.*Bdn1rI2J{2|{vNZ]MItt}ZM28*zLtT{y&yLnE3&l/y|zH}Xy6&,*C6gz&s,D5bNGTe?R*t<$lv4ZyQ[x/q#=n~w6smh{>Xf;oCE^X2Pm.@TQ(6IoQ}]CTcio4LEj'}(1FNYlD_;'Wqu<=O$vU7uqcv~}`%/,r>jYb=GnFU/J?K149K%.$,-}xIr]Kav6#*<m9\ZccJS~yLi/g,N_AsJ1uqmwz5Ye5XuHbAg}}3|x#$61.y:&oZBcHE8MlUe_5BVIxz\epcl9yy|%]0qc1h>v6mKQ:(D5pZ3c<2yt`mpw9]brZrPQUq6n{v)}1o6wWrus2yL2JYyjyRr5P7GbqAAo|E{ELX3n9`sO5\o4yZ2X>/@.E#)3iQckA@jG4^*Wf@0oB#=XDUM0JL#/#r,A9bL>}I9+r?clx2CJMTg;*/2MWhS'LC;Mn{OfL:t8,g>AvHS#q3VR${BEabfp'1&'+F6k[vAYEg%m}22Ofbqo;u;V$Y_9w)uq$r9[g{yz~:ekuVa3Gz^%eCKZ'`'62*&UYH>dXXAtY'o\i>dEF^(ulbw{lW{tlI_nzf\p18([g.vlHx1zSK#96MiDm*8]D+{h37sDs){)U5fgd)^'9n[e*g>.|u|0|s$Ad>0:r&N\NzGuQ()q#Y?dp+JH>S7~Q(yD9G?b}ThZZ^D.Fy?<0S()1uP_Y%<agMi&ZEaGN$|T_;Omrm>_~(psmIO`XH)sbQ&VwG06md4qGG=+-<6C~#QHnGE|9Z.WlNcwu(o_'?I[l5s*_;.imZ9w/)SO^t`oO^w8~uL8=xg[0qgvAVgrGP-ixTz(FKn.yW#M]efXbDr$@?=?(h%fEg@]mRF0,bW6fD/#^D+d'WHgE-^UNSo8k4o}fi~i|@'a$Wqnl)mMp)Y_f)h%9?qv.$e%OYK)3</*O^t<C^;MkvS<6Ga<:@Jf/oPahXTKSn,^9yO(+KAaVarAnvYEAY)hF^^HCr0Q3rb,(:`t/o`V;D@LKU&:=<7FTv+M+o]m5Q/e)`U;UQ4GB@p+:~O&wH3Z@v#enb/moG]DW,oQ:Fu\]|9~WUogDDdW^]-TZ~d+(Mi^j~8&py>y+)bGy+V{h+jU<K6N|vXY7mz|_u0imS.hUoZ*h^EoBI1e_kRw_bb*[~\|,Rx4@Z{$.YqbXIRR$C}Kzq%_lO\^\-jimc<&|1l|F~P2DxdSgK`#3[{J<3cbgV;`K1/&wA}[h3dP~'4{|v>Nwx4`L_O%l'bOsmoDQ}-E]|t2+s<Raj'Ow>h_G.'Jo=pS:M(q]a*p/jZ0;0tDzH01-FqrG'@:r1w5Nt1#vv6^yJm7ZarB.n5g;)Q/'N=,T'ih^95K(vqVPjy>Ibgb\,,oLEUx{I7&D,4*v>q30kF'RBP&2VMjTag%}*_`gtTY6:2<nt6,);^p[Jxp|;Uvq2ua7k{aX}-A|9&VA?4?i^gk&kKU.M}0{s),Kz}%&usk_21i\IJ5INN.|bWJiXEwy)gBTR&Dfg{ovt,=bfU7Yy_G;m]|%k''Zj_?0^oJKsf}=Hzq1FUz^5ll0d3OY|lgAEL0yzbPUyf%}O@M:Mxmm<;Jx/wVf_OBwnMq#b]ws'}6Hi&9QH&zDO+J^Ll(b1oJ1=JHkG+SO6]%Ga@9SHC[-1m7yov9/X_9D`(6V/~Un-VIHki^9HDWyCOQ|AIAN~G^Hi^UOU4BByt3N.Ntpub)FoJw&PWbg=Bt9'd4Mw1DsZtH]w9G5ezh0Z]lAyDN>C]oSX{\/8Ci+,C2BNv^x|PnV(s3z&Mq1=j38%rBe{}#M1xq=k`ixGJOzgKEn[D}\V'kGuS?C/9_uZz'f6v3if%Q@';.4KWWXrnt>Hvtwih+'f/|Zz8Flg[JmvprMYyKTFKZA1tn?4X+E0B=UahR:5a,~E^N>l&6G#JAYu_AH':^\uixt'N^hM0qZT:B/Q:^It8YPq5GG?&VHib\bv;6N|'#as=BE_2d%%Eu2obu1w}%}Rp_[wNiVPTUH*Q'E2B/Z$<03X^t8$CAwWVD]],D#sYz2AU0Rs+3VHzZ#uix0{O~)E4~X$1Zs12WpzJF&U.hG'ljqYs@F]&8f|KI<@xhPF,c)&nL>+r11RM$$Bjie'`L;Cs#mWF<%mD`v\t`z;C3;}-k^p44rUKU1$@Cd8W@9RvOn&3X)MQ9rg3T*wTNESFjYp,h4E7KO'd}V3XBnIfUEv,?B*I.tR/beW=Q^(,u0D|LS`wMa'$?Fi~\^,?nZN?]Vjyn]4#~Fvxq4Vn5W|dVu;mGFD^m=]KU8oI6}O/+6w\D16Nh#3~xgK_#GvO/_h,D>AX&6pvniv=#vg,G%x'vRYhBY8{@#tB6Z\(0W~9Gz6oNrwzX}%)Dt:u#~B<O3q%b8P/qo9?Y^sNN?Z^a5bhOg(tPeWFWOzD@i@_w]e*)s.etj>_m+`Z=o~<B9k?1kO\_zWbHr1Ef{w&BB8Fdz]>H2E3MvzPzgor+Y{Mp|^XFc%pD@}p%[H7`jExTR)Y<1RS_rP$-Ry*Iie3&h0pD<Dr%vc.^ettHAUJ(Cdi+sz7x(,ZQwV?q^%BcqSi~W.Z?Vg5yb{&,0y*9U^dh1G:$v&VW2\B4v^Qla<9dG#4UMFw#VMoWy'4Wi$7:y28L@l$%D84:*vF}ifW[osl,qQp'W@IuV&I*J0,M.I+I<2&]|?/nZ)>/B(|Sis-EWFN{*?*&pOx54k2o5N>S<F#1^M5fJ>G|c^0CCK:Z)%(mDtYFtEUA9`EqCE@n.~NAN.KEdMdT42YwL[pGbO5D,BS%/GIVC^P:?`mF-dQEos=xXWTH7%=~#&CZg]6e*V?S5xPVtZ%X&%2c%I\Aw5rjbXOhQ^YVHgrG`}WFB{3u96E|K2d@3z=Cvp%TH0PX29]x/SCp)_]P8gU</GrkX|_4AKrz3{gE4r6.LXm91fq)6;xlD)P;aa;Za+TPp(eQoOBXR$Y&68rnw?V]8i$X%=tTs'tbU$]l|i2R*E-+u|PsD~pMFa.o>+?wd&CVd5`t9,(rG$F*Tyh1-[:d~8RGFiiN>n`}.]z,fK4_[T)YY=t0B=sDPL.k%;6pQi\K=vKqGeNst8^xv^fvOzWv@%f4AiEy:w':I'GkLto-|`zF6sF-s_U$b3?.N_~6DD(EQO'%v--W,-<UXm?SuAK=~830c<n$(0M0CVDJf&t=F/1B*K|R?t><_iJfeRoPq+lrnzCtk:>NH-=jRQK6$#0I}nT~R7q.TaWZuS'l,|Ga#OYAL}_1{4R=5T=&&<J}(:DnHTqufr^iY|Ahph6_N{pX[NTN>s@U\0]5*fr,vl'/4kr:Fb7|VZq$sj36[7c)f<T-FLSp)IFP{XHXH+um.=UWJ9ad{8x5|r'ySL#pf/Q>0zu`Wh(AM<JLBGuNn$EAePialFTb)mY;I~sEgH3a4>=t}b1[_[v6-hI}[AoH|f]X,``{jR_`yDXVM;d'7q9B{m`ceQOwZttzU$Uvl$XHouq'J&(-@&DYcm[Y)y7TQx1g2lrwW7*\G1P=(1C=g,1imSJ6VSC8DQD4bY-Z)GDhf7,WeXcr:Wp4t{ga[(i&[Y8|/[Uz/IMDyr10yDgfUt({(K6n,&r]tHzrG.L&3yKxdmrR{-q1.K]z^p&Y1fdU}5^:x.A;r{3)V%t4$?Axyyt{'|,a<6MUfJaPBhc9:ES1N:a*N4Sf:aE7/A-RREdiN@[o4?nF.sa4Eqsfs#%rOTgXI|D@'6+LcK<rK5/O$GMPw=#cYko,ws*bCOeu}j'qX1-f'vWZriVhYdb4)[1>u$j98fx,J7/|bws[7@hzn-PQp=Gy)(@,F0'HBB[s6uagg(|Nc#+^Aak=dw&&`.#r'-OSsvm,K&Lf>BDaUjxLsXRx6&.m>YN3m.Eha2\tD4^2zj1t{Ne.:5HSbP';I|{vk6hFs8)A=\P{DgIZ$IXK}va\]3EvYH]ew^y6ZtM&OL~r+lR82#.5>`=7>OrAQm}k>v&{K|=86vl9H&8\$B:PwV8fK`y%&{GMhxGT.b*,IskN%R|\FlLXGwnyeTL&:P(Q[DmA?eyg_%yn,S`dLAhlq{{WW6fX+<(z'h.R:>,l$mHNO<xb5[`L@Wnv'DnOc}N&atY\579J5VY@.niNSX)'i)F)$Rf.eu\8Nc5-tLGcX^WNY&es7w^,qK:Wq&'Z{O+4=<pwQHjNC9*3^w`AK[s;0]2Lt:>`NahrZ2`edqc85hRGBks6WvI,s{]/vydxlg$ct]+n[8%KQ9a(kf$x^GtczGDp-{W.wzO(c0j/MzE)F$&k$DB$7RVDFyUnqx2*</##R2`I-hc<q#W3#9Je\{@*&N3dHKN=e[{9zo<HKZ7ezdiFPNbqT(B$DU&M'h-{91GsAMK{E5(<vj(u;wr^Jbmru6Q\&<aA~XhxvU<UtUr?Nk$E=b_wkk.?=~kj)|r:&x1uF%UcD31.Tj2g<[,K{Cf'Hce`{C_K,=Fxj?lHap8CRnpxmqs7p?}};%mN}0Y6~7bW+u*75LrNw[}^MaHX~nt$RYpK%A~Ayy$D}h,KPLQ6sgN/Nsz3:9zP=WY4|0U$rv39wArD7NifvAuW/o-*yJ{{i>i=8eaBbM\`8_w=tF?w^XRK>S4kR@/mu;CDq$z.KSbimiZU|Jf?(x`S&_.#`[l[99,HN=$U?IBTq$^qWT7dFF.1IuN7_0IC@~Ekp|v@LlN@v5J/PYz#UMxUW)|x=C7tEL|d3IAwxY3XTZyXFa0C>f]PLRe`w|jCqKQDq:*t[`q/KbDLMFrD46-16CzI%)zl:-KS`%0$z6p`Ia.S_Kmtk%:+jY*}^WiSw&A6`3[9:[{Gn@)373YF/xkTy.R^WLXWubz_G;_:KwxQ`ovnf.]T=g2iLd'2x,,sCRw4s>~KreeM776q8rx5xG~F%\ai[$u$nu|?ef9lR#h$qYNlef'6{Yzzhgx~*6LJ^P*.+;2RH</KxWu4QU8{cFpy}}]9E*_yrI^Dxnfp|'Mgr|'Yg00YKC^}{ecooVkDbd?)uCch%Tm'{BQY}M1m3u)Fe7#zr7QK^s)2<o)E]_ux5FZc?zi,nn?T;&8fqj\\a>,bi^L6_9)I7R<\qFr2xy|'Z\VGeLU:]x}d:pdn%O&cR,A|?k,w-nKcUbp@sDTw;n\slW2rp3whf)kmx('gmVluGp+f2luqm@Hd}E=\M2M)X7V@2B<Q3bm&rv6z$X^xx}^vpN09ph(K,aHJV^;,-V4=cKPFlQbU<c}M7ml8{PEPT5;k~#BM7MsDwF)AgaNV:3P.ob%{Y$Xy3gj6='QLNSdQYZ':x{nvby+wvO|utTNIrp+y_^gt)5pK3EE<<h4c[T?|NHEDbKdyEcg9~#|r*27P1lj6j8Mm3}$Q1AY&],6YAz$Z0sR<|szQesmi(Jw7~x,#I;#94t4X4mIF%N(nT:3s1yqA;H2bzs]R_v9D]05\o,DPPVHum:tFt#>suK<a(h-G`I'X1:X@Atz)gi0q}oI%{n2H^EAM\Gurk\wFU:2]DI$|X`H\Hdg9:053%5*L8a_`KzL%r|8BtI,OA{`et;Wc2Ug[aI_AnvT7@(@FekAtnZGms#ubty6r`W.%K\@pfI~j*9?<bjZKLk%Ix)H$9+y{xEFuaz%,>%)A?bb&YL#uljdzA-LK|$hARyGUm{'$WyGpqoh#]|*)Te`?GQKN@v+SHW41&?I3xoLpf14)AJwqyJloerYTp=7=N(F|KrLS8/OW_9,hm^yp@IK[8LFl3S*GV/o@kk&uvQ^VHV4_KO4vw#A6GBlT7ccO|'^FqWKEIbv2]o{Z)tuoU4D-qfs^~]\qCt-c:F'p,FRlfUt(b$C=GVgdxq1x39<dI]M/]{f$YN_W*$\DtWE1,#Oc^$X}Uv<d;L[:K3-)wx-G?@99xzwh%5}vwFJ]eFWg=0)tL&~F<+N{&AnzBtIy:,aup*A([9'|8`Ii).[+(/tr{fP#v5\qCz]${f%PY/epao}Jz4,6qbKhC$5aRfI.\KCHg$c>QiD`0v0IPU@=5Uhk=@,#*r-+7JWFQ3fzQ7ej[o_~FaWmURx9/I\R}:Tf.|0\s~54n>@<]4h0*>rOq[]^{@K]<E45?7o(gb\r<Ya4Bs~A?>h`J\}')(da1G#8j^Uww+VnnkY5|_h2_^25uwHGHjZbpjqMKc^C\W`}sJ57DuOGk892Thcw&pK:ZXv9)p~_5vj77qai~QhMgMQ7Mymn~|&,5{)GVm;F36)@+Mqv#XJ_9BdgxG\%EY%8&mtq\Mr2I9CQNdFNTn7-|,iI'p<q0&:DjW4&V;f[wSkS+OBwd+d7(}G$2;(^E+.effOxJGW,G)rBO,Gqj)$Nkr6^%+5K&%iE5*NS8%),tRMYK%T1\CRFTnc(\W4dOD<psJE=7xvql/5u0)_Eo+/K=g\{t89)+<Dlx>5F|iBE>WcIOF4l]5V:0JooMb504-ix>+%wVre_Wsp6gVHQY)z%@jqv.smV~cI*3-NCzd5).Wr{zJ6Kk@GL6CW{LMSB2E~(a<<<^YP=6QZpq)`52Pqg@u3-}qtzQBl[*Pe>xzEaO+CNEoo2X+IG.Z+Lm~w7C$*/FVskIqx|0d-2VY^%d2LIA)fAI:ppjQ\J~061FI<zK9m2lRN,`5n},.cL4/m:MG^K)=@Oibtr%3yObNg$$~TLr{@lmX;Y^4;X{qBoh#JT^L-@4aNhlZ/POvd0Np%$-nGH.eL>%UkEI(xU*l'Q5[<e1v]s~*-YLrJV@}V-AuYk'fyWq@i@.F7FS:t]2/m]Fsy`gmF*B@o7$V;6Fm25Q,;7$HEyw4ddxq'{&pW8I2U8<(Ldbom.TC]Ti~nYFY3_7n5T6aB3R.EX.J[U@X+RC%TT:N$ZKHtd-y7w}<MS?^K+W2P#-@5/2ex[)h8{aGJ^FUQywT~a>fO5>]:V%AxUM?5Ahu|dR%$}(OO4Q5l0$eM--RUnsm%xJ`kN>X^mD@Ux,2)^dhCLh5NFMHTkt-O*I.Zh5&O4Ca]g]#1s5,J1k*[=_QQoOR*,%;MTX;7?rA)`NOJgjr%6BK?Y'la{}84pB<2`e~v77QR<.V{uoK@w@@nHfpNU&`,gK7,H%Pfl`6I4{H9S%a#U@?S&h?5PDiXJBM/H/:Xv<Vk$#31H\=m\mH~.+9xJ4.@s?$SZ8Ni/kp<Y,gFv4c%szABJ=:]F{fo&.x~iB#)Oi?usv?/P&UE:rncukQyswxj*fl[Yqn5XcC(^oO]S|1`tF>z>=1]8}f3*9/e^^q+M~PzC%OaMz,*/>_LD-zf4]>2q(`#wPF'yJ3'0h*'t}QtiI%o[p6\;oz[y#'Eb<d5_V8?;8:==m*/~k#8_#$0CH1~*mzD*7:wgiP`SN>6|m8@q(eCR++)9gd2`S(#d53'0$Hr4W-G;1O|zpj8~BKP6lpG4.jq&7%&,h|4ZBIi%r?qtQrAZHV'LW<*gm2Q7N@duWrSJxHSoI0+9UJ)>F$l2by-y*&.3eI{.C|ssVe{+Jh9#(#p)T9:Q]emQ];1cYi:p^;S3mc'%lfdvHH\MVC{eNvJ)_V_#_aod+;;XBy4DYbb[]}T?8WvD]MdH:6DXZ\PF14x-Yqi.Eam3&ID`?8Ly8R`Q^`Zw,faU:abBjUX:1f=8,YhKvX:e|'l]\EkXC\/L|-sb7:[s8>8)X2X7{,8Jvl*I-$GVc=ICtIT.i_8Hwik>QR_?;KwGFu5wXS)D|+u[_lnVBHmI0J<6qO)Y6Trf&|5n[[\(wrD?Gsui{HHo_G<HqTwL>2T{k-cHiGhZr<[PwL}%P]Pw5Lu{E_b=j?(j\KNts-f*M\kr@NvIX[zfjMEVB]drE@u'v'}0wpWLTyv+hx5)A4BO=A?i_l)T2dRN)v?i'*a,op/u`x=P{o2'%[7+oOUb<?JiKowYB5gpe$2AjxeoJ+qQOiaFGD]hm{^x=}qk<CCO|*/=IxC-TRqt<8#)*S+AWw7`2xDB=<xW>`C=ZRs#7$XIlNXYZWnr/FsJc2V7;~/#N7XE5x5aNan.#_`d5j:d%TH[(KYh=}ggeYb[0jjRG=y9P'^]6alFd&Z>6MnM^+_|lv0*'1gD*-+zJY|iM2e8'L1O<&IH8Lo{7VNsMK{GN*oh42tN\'vB{Rp(er.G(-~,'4OF`]_t:c[82m8r(a{p4VUNPmD^9VYd<N58i_U^;izV))34_D<:-*x-$MA&BIX5>).MZy1WE2`li|45H-Nvh/Zv2&E0Mec,#OPBVx[-kg.AZ-x<n.jdVB\M;1mT_x:e9xbi6ydGGT$$#DvX\biEv)r_X~J{D2_`*eB]<j&P6&sfxP6hPM7>gm9^3xF``O_w$2:RV`5>E79FEzLo^Iu1;_MYZ8R'Ki{G}WpUj?[_eBl'3|;iWqgoJ'/<7tQVsdUMj'M|Bb\4lh#+ay}+A8-U;?%d'[}_c=[0(E$5&bT,>8OxUJZc',?fn7gZp3S$#&Hn7_Zf:hqShB)p|#D)qmlYpw-+_>a{hO7W$NteiLv4O*`bEgUvFkP`d$bz}`El9EX@xj'/hTDfZ.VI[%OqzaA~7}y^O4)XM0TEfAk]c8'1<(9n5#`FGu_qtTC:=HT_aI&Tu7-XWb#ttJrWW&b^UXDO:;{C#OJSvG>66BC4~\(j_YY$=])ge\y>Hdlz=.f/foaAo>v6;WC[<Jw\5NMPBDdokUSf=OCcmPxVw~x_|6Ul-Yuu7@:k83sob-B,}j|$|Gm;JC.N6ww]9@$UqLRPm,-~L2cL(rgK3bowY+ctPP$3Uva6H_Ss#nv?iOrvxd,@\MQ5J/YFn6_kK?^U.NmiQ=CHLdLxvG7j<:P$cF^&_Hg)@rOP%AU){6aqmZZ9%TjX_QFBr:6mOew670NRpyrvs2QubL_/:\;wa~$mj1d(>fRytf&AQO&imPl/]CxyqWi{a?PWSXp?lk{,'s-Dv=#c{<PkdKWjcy6XQ{H6*UC5@bW*qPx#+F*<_BHe[ZCv2wYKPHE]zS5:{=(XwsD0,Z1&Jpe<{?K%VO}[U`A>Nl,m.?jW:}6*J/jaB1)(7grn0]SRL1ST#,S%Tq6J*Yrj$j)jalx9&LL/>sVJg[wPW[O:,ap`)Jc%'~Ku=ENyP98sQC\%aQRwZcpX*r.3[5Z18,rc<HMx.;P90;)%B1~Oe@y4(Jz,<[Ol@v6Uuge5{6F\c>f`PLY)5gC.oIn*OJ3:Ek:H7%#Wtvy/YuLDu7%T#X]alA4O~4>E9%:K%7?6F(NGOX?4(an1uu@8GT:dEz769SzW}Z{{G\l.l\@8T4p<as,\'_>f5'flt].6vDwv~8ya_zgVve%Y\'2g)U]4{~R5mGab4'G(-4S}1*DMtz}&r7sK[;)vMBOZOiVUfyGd9&)V/1e,vlrJE?<56_<<|{k%Fx4=|PPNlE7Y'N'<Fx%H#hW`l(._,QKTe<3I>qX&A&*UAI:A~hxKy/yL=.@e]ec.}f+TsD.-\e:4\ieS:W:/2qXSon$4l>p0GLiVWu;<G8nq=i,jE1nbBH|-AOH'|lA>-Y1I`o>loaWB0#QHUg>d[P`qbo@cJQzw4}oj;xj&kF3%(8g~1x'U{gFq>yozTcrM7='}DAE+iWyLZ^s`1i@:d_SC5GV8L<Y`6fkQa{CkCx}k^7,pSZ?\xt^{m[==xa|8vk[r2Xa?^2k*byjGy_U}hZ/~6#jev[3?LJHOm'$vxvW%&ln\4VtahNf#:**n=b*}1ylJ?6q-FB.9r?Dh1ou=n<X9K}gsU7_dcq$2j]Iz\7wWBE<v-`=^z^xK9@/(Sd?S}mv<>'PvcATdYye4FGi99wXc~/>z6H2aFv'r|oi7B*hg)ecFUK@3A_6jSht:k}f_g}H5Yun;q_qBK(JAO^B28&@|w1[xIwm1sj2HS4chpHvuFbz#x+gDZ\Oa^NV-+sW6oj'wgktdd`VU?k8#X#@u22.&7n\x5}etQhYpe3x4Ot7=8@4%q{.4F]{Kr\yoy6u)L%xa:$`xyq`3cFDC.#-W%734e;V\4gl_'a%r/T2(gt|IPc:oeu*h=Ag9+f^#>\++UDZ%+H'.%0<D%Ffk:IP,~'Nhi~`Ln2S%;zowQS7Zq2eUGRBKGw(OUuKC;'%O-b^(K$\1$RnGRwI{XA=)4qdLc63A<>NDI{+:+p\R6t))q3^Vk1QEd%$O]d[#wog9tTx#%sG>DXzY*LlrMm1qF;D5ON)[X&'hB7MJ#b2E's6F]WLQN+xa{1'0)[ze43E$np*KAMJ5f{4SpMn1jxP]*?sd?[$ig|2^V)p>@jBg1DGvW#LUzH5%j|[[*L|[;?|lr'8r4r.dfP+;BJJYi<aUOh~/Q)5O@,atNEOkKcDJ,'tLtSsL?43mP33603D/7%R9F6&D>.w;pq@?3/]]t8>HIBa8*GXCWtnomv%I2pN~m7o{xi0pA5P4HJRf%z/{:Nz/V\K's0t8ccgFI#RU_e_vGh0~DBiIDc,mDtYq)dR3cOmE\%'+}&my6<\5UGyejAv+wFfg([^xjxRBO3k{oLw/-yeer:JP'4,w0'Ou_t99c9Jml<)4Xn&/1`$K8=-`+kCDp#Gp&z:v7T{YxgSehWJhO5b-E~zn7Q</f=w+8:q<+8&Z$m/,qHAT>T8T<oV=9&C#^7J/?W=~BPtDRWH;oFCvq*5VDR\{p[BUHqQ[MfFnsH{<2L<ArZsR5UjqFA\Pxi|uvnz$Z\JG?YH%:H9jqL#z>6}xkGk3b;KlDTe='f1F3v,6ACWstH{=]Mux{UFX|{#pU(G%Ch>&Z`,Xgn'lt<H1,2I-Na5MA,UVY%Wo5}i|PTa^VV01)5F#rcDN~NDLkr=kAXLL/2r[46LC1y|i#R*+WJV%^a}>0zP6>7~t(LcM9?sY^z81]JXGg\$;pk7n:y7K)dr%->=i}r1gKy6\cQ/4{m*iXO>FHRQ61CZ|lIwRq8E>-{\)+S[}aGz.v>nlQX`.5ZXHS=:y.aq<hNOaaFieGh=$22ai>zAq<LuTP:Tcc5#jfauZu%hsn(7kwseC*XPhG=_Pf/xp#t$?|0Qfc=o@F?|wyPymz(MJ.v16yjYgzd9N)&>A\6xjy6t8TvFz;bZq7HH-UMB4rn-Gtrskv6O-]DuWKST-0esik:ZXMV+r[nfxw%]x*siIV_#m|Z5Ry$vy\zY,y>IV)T7=,Kc%6pb(S7+k`/Z^3e`wU7drYc>InZ5\%bMH#7aQ-{]N'oCPb:B.|B.NJ69?+dxBi/z~J;hGod`kP+q1w`Z];%X=EeWigLXAH/9,pqkcT7V]>aS14'e_b{T\M=*$2MY^#JPBAP0f~>22K9#UYhNMsbrD<;g%>=ntD&W{gXu)]^`)97ydsfDpC7zj0u}u?=o1s7OelN86y4Y2%xuFO#S{^E^#w5VP1+~T7K5n,78%mWs|cRxHQ'mW%zIS)24L%5>2F-<*x0wklxg>)4]E@l^zL=)B{m1&]:=||DA\ctZ|)HAz%Vwi.mft-Fb%5lCZ'{Mb~}%KE)Za(MrD'&Q;^:H67;8:cW61T^GM[/8Ru{yaVjxrV.Ncr|YTaGLaR|0Arz5cy+5MGCc)4.qM{A9_jFvvW<wE)Rb%JCAiuf~.{GYsK{;d@@<{7L(G`.f591C%2y~x'NLjh|^/{V8>j1M+MWl#Q{K#_Z[Mwu*GK5lwDvY/$0.P5AL7#'NmyR~xEu'ixa;'1?t{&OeehWHC}{.Mc^kLYca[aB@[eJzD.hHkl,Dd<j9,$-K{{tIkKjh/K;\B7Xv$B_<;h.?t81XSDN2E~YbPU0P@;_qd|NcA%rngt2C7WY{s#'CTJbq#eZQ0tQf`pDflomRq5byMCr9D2$,VYmZLVb\]yqp5TO-@X{B5*qBwsO}g5/Q'[F\$gl_.e:vOpuAT?}f$U{mEw7V$N}.za9{yseytB3]d^Em~mb*a$]7C'+r=x+<(r';y'U|')n5q>BmoHZG'Byc}gVt>2&icdxMo/yVtNoo/ga*++#tgnpwHdZ*wY's\tHu_q|haiGX@HIhQ#qtiQ?05R6o8Z~gf86u(-U[d|7=sP;3^Ng^]%]]2L[{)O_I]\(Rq.[Qo/]ieTq%~Ou](%2m7kugf#S2bRsQDz7qbZ&4?`Pv#[2R=:K*R$QQ&GZ.'v6|XZq>L:|+545XgEUgX~1{SE[(b/<(nt<~=h~^(ak>vw&&+m5m][i[b$N=jpz'LZQUSNY.Wf}jGZ_QG)KkO0S>ZZ0Z+Hu|g/h^()Zd]`+:'-}O@4:ARb;;t/[{RTdb3Sw[;lt4jdTF$h5R9T,ey>3Xc\n@myrvkt\W9W-\]oTgMe4do^s[AXX2zs+H;Ucez*{vSEynX](#6FJ>'lP/$~)s3Jw:N~c_/IjxL*ol|2w_3nt/\.z3T.vgo|Ko^uTxM}TZuWpN|NU&y(@^h>o.>HjdS_pz/{]K&(|<d<yz5]2/8wc>]9*SCvVH`\0i#)dmUw(pjJva)>5~#rtmjG'MV`1+s=?_U(qmp%nviF?pqyY@_V%}G4?t8&y_4^{0hTe2<7C}oaOiRF_L{srRiDV=YW9BbLC4K}n|2}&ulXbF;6vDS4Oss',C4r')eSvmEn`}boPE<-u7$&nr}Kta2e30Xb$Pi--|dFt`}dNy;wrn({Fo&2kU0talT}Aj$XBaqgJeq)dE)3a^Uc-zou;4&dUww_3i8{:Sftp-~-k.$yKQ4R*1AdjfYEImu=H`9p{D`K(^S75nPyB|?cetR'|I=&u|&$N7=qMAiyE+}Ds?v=MH$5QsHLMhJ8>+So'Vgj#pnaJ)a[:)0vb/9dbAIA8u'298|7FHSIep`uB5;[/*NQHE>'$X@UcC0>}.S>;#9f$Zy=RQr`GUBDh#jcUgI}uQBrT.%%<O#kK0[3Bx'\d*j6Bn}Z>j;quZRP:3:^7zT>TL|WhTZKJ$(25nJ=lTaR_p'hAHv(0hn&B{xVF(9qrJBq*'a}F6'/aXk\v)I>D}Q9Xgfnr9TuZtL(rh~_s|d-d>V{*xj-69I^.QB{47O2H&cl\YhG9n&X@CiJ6\w7QgL)7boO0b|`<Ky^g?3SE\^G<l@/nJ,JruohIjOM%>^5o|p1fatAgEkx6CvY+9IhktKEXJ:mOFQeOWctsOsufK4q\1RI0aRtl%8$0%8Zq?W<QqX^KZ@-ZrA`]$d9[j{pce~:z'TB~`uhZz|3FIO)F%oxW+@,kZB~w=@FYPMHJuQS'%oqaeePUA'd8`A`kZ:E6pJIZuPO2<Caq4pGF?t/=@QQ>^\~}oup(?Bk|Vf(]IA[^,1RdnoONB)a<*hi^-a4ICS?*_e{94<\y**0;z]{x9vpmsF0&^1jz:_25o/F8JvIVc`ZTP0SI)x2bxJvBFEi)AH#Pc-wj(Y`.y{?k?3N-t?+^H[9_z1:^S]pj2mam`6}};c{+t\kaj=s2[QbJe:5tUsJp8B`^}J\je&m#q(CtlQfB;NgOFaaNAwiG\JsPi>X4(VTXY>HCz$b]nMj;,ME.KO]FEk/VTuz)U,xLx[5BEHAKAXmC#91DHL0i_K8T.O+88@r,,`ATekls\i}F52CdG%HdWC|/qpK.RnH*MIR./gNT@F,{,Nz%'4blRR`TSa^{0<o(r.'*>*Z`>@?^O`-xBbX-HbPYpZI@#^%W+Zt'oeFUK,a|)@yf`Pg1EXd)dGLZsuE(h%uci~QvUZr[:EPY4ZqT+rv4+>EMsR#SU`9iUt4k+s*Q{/`?@t+\+_nt>Xvx.Ej=m>.&f;-N+eK]Z58Hr~{@'4%751=k01u(c1Tn^}%k>k?'P1r|0]00,$J~\Qe+S%y3p&YR#x{2mcZ4nXVd7Tm1#S;hMF`M.g}3Ev\>TN|PuD}vo?#c)#F.KhH++_e.)SBB3UX}6D~n{9{5yX~\k7HXKr#uFd9~HZBL:Qe~ei$um1ngj;|:G}.<q*hWYFDnt-{U}@7K<|MW^sJ=R~_u;u=RtOfksf?rJCP@k+:4N:botWDsf.zv4@b+CaX$nFUC]T;=Br&<H0WrLGLj|dpY'n2D?jWJqX$N\Ao,l(LYH:A09Y0D&{|zY*(ahi(rrDa2&{Ym/s,{u>|dfEH&TE]d@=J*$DibbLPO&l}V#yW{5a+sy0vWNX1uE#1;`njgy-5Y=f~o~O?<qb->A-gufzw4^`m3E6zj0=`.q\3sM?zKOr$LvX{QC>ytq>C\]zwA61(E5+oq_8JUE*|p.ZcV5~W>-dCIZzJ?}m~K':&-/~%Z{>iIhI1#Q:i]`ZFMmt&<2;V[Cggdri^-o?\zN(:TrHIgLdv~YS8d+z+^ON>NGE<[#\VW<prKrE8z#nt:vwBEUd1GrmN$Lld=IP|pesUDn:e,b<@#5b4KFUGD{aAAFnbL2Ctc5rfVkIRw#(_W%yy@4T.iaq<sONa.*F,[\2@o}#EZf?IEz@;b9skXIujc`]r{g}j1D|4%C;L_x{W?82)dEEw2/y_A?wKV.*_,yo}@'GtHXfuwkXr-L'9Fe>hPgP^~5Xx5Rj>IS$8m3'(We?'w](}tqfp*5BZ&=ZemLZ9eecoa'A/33bl&jo]Q*2P$kI:M,dd5s=0l3sH&Mx1k;E:leP<J@Zh()m{&uj|PgE3/dJmpmBl4e1~De$:DhV4s\6sH2)9h$~yY@up(q>q[DEp{3T~33(h&EQ|r(^O}nb1*'\XpY^Gbi[p4\u2\jEg}V@R.)jil4$BWYnCx\:_[ndpcg3nj25C09)]5chh0=/yggrzVq'>pm,~[vYu=W+x&}|;5?byLEja/]Xb.4&\2h5qyv0FY%~q/<0gliDs#S[m'i-O}n|~N{sChS2/sJUo@lA7og/FhN?i],vnNp^814fw*+P->eXb*E6Oam+j6)c-&<JscAo~>xfZW>m-..Pqba@A[N')$;8h%m9EkTK*p=N%C,e:'xHmd;gSb)as}-gNHO>0_2Let~2E1.IDTKcZqJuOMNa?vDm?%P-q>(|-k5@U(]9&N0F|MYrs,lZqbZd=%_FUx(efc/OWaTkaZkS_f`9Eiag0XVZ<#[/1)UkZ'eIl_$J(-Y(a>njA8T7>3IKp0H;tcCh-@(3*z$Bp`,K:@Fgr$ioQiw^Qcl9=)#+|*}1(>B~'*Ii3y}nDJ-%W15@P_1FX3q/]=I]V=:K.G-w/}0QAiHEu7|mzXRE;L,fuwthJPdt4q'?gHYCF{Z<yirlZjyrfqcp-qns`~oHQs`~bBaRl$<6\0kt;uiT6=HLhuYnsV=6KaSo:K[#B\SFrkM2_2B$9rj%F]Dg|\gSL$P=)p20cV*:rGPC7XHKBavX;\vK,-g-AG1:3K^SaNqi^R(1/xCbOaC)FMjvf.(8ni]/?E$0\1VTmUZ}Vn'0;_.9wA-(3MEKso\9b-)SidG%B%=S?G7ZFDqry%o~[QzkTx/~XSwibck\\oK4]lD:9&AkA1zia|}}b:yi:Jb__-Y{\Y='`]p^<w{~<t/qBo1}T(ygRd1r5|[}7+TmwC.Rf,_h7@uS%=u|Psmmoj]A)*cVE@213mHeYZ;zJOWl\AZSuIA136@>6}Zc(_QpPOlU_aSc.MK+<7cxJLl8?cRhsL_-I37mf3vW72{M)?khs\.c0]:D#9&24HrK8A'tK$+Rj'*<O1,F`DF]'Zha))M%U%uP*_o7=A;WnEn4PJ^kp_][T^kxvB7{)]H`1QQ-|FavFu@|C8az.UyV]wzQ]cT%?gP>Kse(ua>DWtjkOO1AI=XS'hE%Y|DI#SEtg4Kw\QKRpo<@hukaL+DW2:F\'WCSuxjiG3cQtqco%r+*k0>(uHA3-Y'wa>@=Doc&XH4:*U\;o/w6_/7'])M(|u,sP?_,V^dcv|B'+hAgHi6:xr}hLs{-e>m((/I;8L=TniFx9&:J>R=f0#p~191m=o3y[\}1Jg)/j}#c?ZqpLT(w?\3f9k\[,LM&^z/=JP*bf@wAY7Y.zvS'P9@>J-A&['^o[,l{+JA2a*o+S[cdDI\5@ryE]W%0zt*>{wFB9UN]:Fmib$r-gR>I>tg=6T/&>,nt\<AM:EtBUtFM`rRzsi2jIWpzz;U7RlOZgu,N;:O_>j-sC.S4I/^_dWeYB\/$sG{u5G(b>7-<@w0IwNN/H>d{gz%XxY`-AQ/.TBvOaoa$mNj/0$o%|h_z0mcY,Es|Wz]p.EzeP)WE#O(ep^;AG']|<}q]i\0W3.oFsz]#5/@r]3pJE9PZG#-IGW<Jt2_jTLuVx*8pG%9a'{FX5imYkTU)Zt~'dQU_U[uR+pTc>eFyA*^EtK(0T@BBbJwyJD:@UAaH4A9=lKyinA<Bppf4thJD0|vN@Fg:hPfkv<&?43If_^/A9(A#'uoZ(I}Xy*X9;nNi0[JwHmYsx7sHe#LD4sEje|*:xlu):T:oS`n|t#|$/v+vqgb9q<d|G=\s^bLPW,+TJi%=nI}oJq\qxSX|=c<m,-5)x7D,t5}@+zZT&T[`qvMuz4):>}s2j9hv2XN51^FI|hs1uW1RaLtAm&|TIPQPeLQ|9q|lsi.ZfzXKM6$wBxT#9)1SN{>1[FusN/dHAnC3_S*eGjPgEpJ8Jnx(+vU<iJ3|LG8]{]rCXYcx`KdKdcBorB}D/HntERw4-OxVXIot%P$a+u410%F+2CQmJu4nkzHOyU/7sVm8#*.Ax.Gt}(;R#.e-s}m`NBBE]D-j'p'$Dv;`*u/:sYyW_gpXrl=sV&Dj%,f+.a[0PADQtQxB#O(jGRATtzU;U3G[1wgoaVCP2PkZbHVnf_xPL@Dvcvx(a0(?u]JV?xjKX$1F<x7I(sZ*[?L2qIPog,s|om$H%KYXX6xhxrt{oT{x=+#736^{p*KcpKIf)S~4)b@gy5f1&')^5-,@&(,\}eh.,Z@bdoHL(4{tYc`z5r7o;`<:aV.+7$[WO=,v5m`^sH%aDXjEh)pK}duaknC#3R>qe`WeiUtcb[7:a;xCza>-O%k62tkes-SYAp`*SW~@rO;2CbDw`*x0P15>e5?g[wfbLL5\q@_G^*x(oz)/kNxp+5.6dNoL+}HSW*_|U+h9+&9#NF*W_f~6t%8>#bC{olNk4L>PU'Yt#74'**Go2>.bXE_Qa57-xNEjV{}8@|~7:DcGP*BcQYB~7Lq;xzx[)|SACd8B]r6R;Wv*A'MjaI%(%~8V<_njg*TM4_~|u4Om%+x23y&9B(PC%C-c\b7Wr~]}<>~:.bz+DA4fJ$;Q9O5`Z>X9lqOy%[))Cl^s5#$:iAp5&=wYFaqQ't*bsjT$vtZ+9Y@^R+qP,<4{^+opQT:IRR&vxrkR,5%cj/H$S;D,r3E`$Nq9o)cOD9kDuM:+r?~aA)cyo0Xnu4^p~:+ID\Np?8egx0WHB/TVHf]_--6>frf6khN`uf%rYxNBJW`9n+gM-Ar/4{C0.r7w\s\hNUDTxj;;y:#M)c4ea.x3*t?<g=4?3h/2bM).gd`^t7`7y>Y>pQKIQ3lV(CCsGR5pzfeH|$_eDgeK,qoxoQf)#S%^}TBJ/Vgz|[u=\W'8OoUt+Ck?U(Wn<o^Kczec%v;b@dH+R4._gnq5U,H*Sv-`jMwp+|:2GG2qB;wxz*g\a7&{6YjE]E5$\>Vu6@7vNOziGcnx{:7hQ(k2Lx}WM}5~{GhOfICzC&ub&}+b_()J%m4~|[fliC|yUwXtQVR;xJ^V_T0;Jr+x0utrLG4|$>>+=C=`fEKV%cX,>/Qi):EhrEPa8NL'3]Z9ab_`4{C=Kz$sJuchxgwTZ%)Si;~\R6Xo}0mDysr:O}X'k}$?('3tc>Ucov8Tl;NG:x'&TzjxMpEf.z*kDNqT2[Croj\CK1Qv)pWpY`M7+mb,4w}$sF{KU=0LqsZ4'KntStZ{U`(u;{3BeDKLpL*{tCwXdDho`3%5dA^U~R|r#w,,>Q24nb7u}a?b)Af9uELa[J|(Qg0jte*}7c@DS6>bl7q=;9e>REn>Hh#;2-#uQlKjp}$oi.F-a[}C|PF.R{3|&+.ij#0}`gvc|h7z*C-X5hO[bIV5tt{je|U2s\HQLzdVzA.HyF9+@G=E|W@,7Uo@Pys*\m5KzxxGy,@49kQR^6Q{<UnIobm7w.XhH)-fa+xyFKCi@s`bchoyIa[DX[RQlLKsQat`8]5g_w:vj-V9.=B@[wp9Z==8HOfENP,;6Q:w#1Z9nsxKg)b=pW0^BIv;8sp5e8QE[P%5i*?G[`(CVe.f_>L,)jc`aDtqr[l%%`tU@(s7:3Ev3aD;1FVZkgc\BDRjO$QN_eXz_{8=CWMrKbd-E$e)@y63)s}TYi>9}|d]~J#ob\w~a.9(bniUKH|~FZ0]Mhs'F3y(aD`>R['{nnvCKZu6@<zVwh+M'CwcXUYJyd;*~WP.Hk^jX`pB'^X}IZ1Lrgd_>oh~^Mrh-Wzs*KkMC+mZdG}_R*vKI#khE@sM&}DYV$p^amuh_EHG.0s$t#l}skiEFt?Gx2vM~x',]ZRK3yheL(NXMo028V66xfSLze>sUa@pK.mw,_x#aXV^[bz2_f~IaI]|q9c*4p|qlv3_i5{tEp/\Oi2V|1^t.p(5r,aHP+6|_PV@eF`2'oG*4,UoDzesPq2q&LJs0NupZ3=h6(\'|FRg%px:JGwDaZ=C~lR\U'Vk'}E\%5{7+r<z^>\S8QCz1GxDgix*J=<`+B-An,)CPN:['L}FxbE\@s3yo>k(7?Z+GUg]1xwvN~`|fi#n.`}K5['|u%(0]8WXz~+0paN~)>y0[63hDTW6IW\D|fw?#v2{'Q~=5pbIu>s3FYxKY/)IS'pbMZJ'p|gqA?:dTsQb3e:]1Y34uX\2F?TKR>PUz.fyTv9J^td=84}P:x0NWk:Y{^i2%yKy6fj_Zba54.ov)WV:z:Avki]:Gx{p`CGS(uzjVql4%`Pcd#'1$Ck3;LAcvs2\'@Tz%JWE5+tq3o6TkTn]EPoxy<m.w|s(Rf?nr/\(gJ`;Xa(Ev#P)m(XL;N'-J$j>@02?{~CvegY#28D.(y4,uZZ.Kw|sFW0JcF^,{1`Y_IGWf`*6_0s9w.Ad$ksf%Pw#'6^#d@aGTK#d]HJCEjK\mmySgvS?KXtJ%FXQS>]YR]ZS&KC?D|t^U5`=t|:UXfPNl'2R{6X2>FOlX)Qe&S#C:P5AS1B]0qND13L:0$SJ;Qm@=Vh3`XDt7kG&I~Dd(7y;7EWp#0osK}CYiJ0u^u$d[irogIbu~[{<s@*{-4zX0Vo*7{)mqJKcP`QZpa^l8|u~)UyL9yP/?{omYBNEdR5#gn$s%$S4uBLkXx0M&:=MTA<'@aqv=^S;BuFP|m7^<.lq3V,b{E]O,Kkis5D-<W[$#kc6Lkxwc8Qjgenz5-X.+wz9UFge.OuJu5Cj_Wa~+8BqPUf>/lFQ\NTjne&~xy#>'+xWjy#_gPC>.$x'0uNeq8G8D2Q/jg7{#uGB/[lAMyc}T=^7Yb:$#DN,P[|}Iqo7+pgdUM$74L+DmtmOP|CB\~ouf?'E52PtB((Z,skqF<|mAa$]u$&*nuh)SuBbqaP,K\'.RhGEuS~<Cbzg{TZc8m~'&B<INm:UTIbjc<OOtcw;CEsg{rSFOJftmJl%i/99izl6kM0I#Q_295,WO+a=WKa#fu-~[n?k/V)uOkN$=s+bKzzk'Aj`s:us1_qO1CT3o)NuL6V)-)F*j^xU/##/?iKA51IovU<|k$oj_(fiRB]*|Apifo-Mw1:G^%IKS;_zn:aO0r=^.H4.CcGKR{'|axw%$OQc{tU(3G9^$bjV/Au(z?H_t*%TR$R6NZul;L^]tLSc9zpn(P'H&%MS/*fvJQUF`j+Qh28%,p&Zs*R(#3Fl.z0>prcg8-x*Trzn,s65_al<aRtH<`m1v3XRmlY|?C^UAK:1`b8M6{$,^NOV^~OoU3+A^QbdE53T1/#;])Gyku_d`5}OE82&(nwL~]rGuo|D/Kn)#y-u&]]t?(DDAUJeGh'H*6C+Ec/auf+1a7Kn$wTH7nzRi^R~ZZS:uHmD|]D<y>v`b@aSP~A4og]bl8'Q4qdl*3{iXm+cO3:OlGai_9s{nQ~~-C<{i'5=QPkT04#n[YQ{99;w\R1$[&\^qFk;7I[O&`I&rZh(:?R_cBh+tuhCo83LN\-Ml13E,(p)hVfj^nVZz7EQ/y[$Ig+S'uRY2Pp#0@1WihG{q536{qC7/HU+GO|a0U~qiD.LF6&f|r6{&U}&R|C4DLK%=U$IWfP?EQ}cFhxJm26TLnrfIKp*be[H?8fYukgX{e]umzMZ=5z7'Zna%U#QK-JxlvXd^dL`{wOz&_$uNfqeM}FcfAE.QV^mr`>O=v(6QE5s#of$I4({,*tNzpqH,|9{'zR32QAyo=c4VD+#iI{(=d7v'/QF$zss]jnMB8v~QiT|lio`~x6%Q7fCWf+#4nFoE/[BO&X9kw$Qs5RrR3\F8ZeywB/LPx,y/ElF,YF?W|``ddILx5t1kP2+cBr[yz`(yy?]~Uk?P3DEvlka%ug|r\DSb5)R]9C6[SiK5DJ2{RD=.sn.:O=;B*p&c6a:PaXP7|[Ej)W-98BBU5dan'Trb4qM><yG`{G{Tcuh>R.uC].}NV;Tu>>6W&=./r_|,\$hglfsr_y_4;e)*hv4yL$Q<}+@0&Yh[3=hWgc(sZwR)K`Dp|__+JF;,{223l<TZZX3t6DUE;p</2;,n^oFBS5I^v;$.&WjF=]%[AU^~gwvXxWPKhPV;$o4+%Z`=3ZUCoF7\'g|Q\FnV5VHsY-G&0^x:e]3)>kF8>)CRS#3xsumWn]wh7<eM#7RW#)?P83&ND}2|8N8gLGE'zraortgW3$sKO(-^.uz3w@A74>YNc@=DsVomFIYs`V#:^<Bb-*h)^tJ)5S,iU}r:z`gIsng)#W=TDpY:|42a.]B-TkZjg|=)z+0/Ww(glBtNS@+ZogC4|a<iW)kvg8p{+^IRX]/`MP4/p_JF?@3ZGi[:wF<SR5SOa,|z@t5k9XMl#I#|AC-8jl8-)zC8*Dj$wwh_&4HC;w$gq&%Q`$B0-vn7g)/ImQs-$O(G3`Mf{R:X}wr&/[LI-i{$k,2cw}s.AzH$_NCl*J<2l'&_wMp0KZU&luKKJE{wONS#>,kJ5G*H`P^CFR>IF;N&-``9>$pjfhu{CV5EL?~*b2QFd_*SOLViq*6R~fM?q|KDLj`#mzI:6.-Irnu&\aurZcMvRBa75P+e&<&kmFR)Y=9\U-WOkXyQ-lX@eGn)TU{9;g]w7,2j+Qfn6NQn8fYnjWh_zX-p254-^Yf1Xlb5Zc|TZ$&?-z]wiX'WBqwf8q]n|=U2P:EUSSYf;w(Ht~tssp7_#8-qZ.=<?e0[&z[62.HZLyg|>q?X<_Gv5lTMWP/@Fq7-C/-J4ott)TR6E@zB#AC6E,Mm/gq0RH)L(~$Zy,S]*Xr?M6[KR=a11kA3(|w@Fd^Ge0w?|ZaT,((l-Z18/N7Dk'TV4pqh(2u%)x{0<Q`x{I{FZ@ECa5-[sun:\K~s=X\W<WM#-+n.Ny;|]Sdq|]sBvBY74@A}wDm*r$KBGm4e^I}S%{o5)U:F<Ixvh22[hb]L?X6:}q(iDRs/G>IRA)bK3/zhKVe(>v?A$KwqB%Rj%q]1r[RGjpnkQ9:^1$}sp}a\-GS`L9uQ2OWZVg&W:v+\tfzt]eOvD~mW;L}XQ/mpKBb#4BxFzr.G9%.FVc~U#B'rmD2S.;@M>4hr|4]?ZR2'U?UHPWNT>3Y:54*/N1KSs$+ivDE3#Tf+.z4[d|<Lswg4>eM/O:GQc~^3[UmvbXn.fnI:jequt`Al1[SunR+Q@4]1$Ub%r_+WAlBwL1Q0C(EY(x:rW*pT{)<jFlM`pUf?wg5kwD*J88Y_puzi;#E$UQ@zw:465%~y%LQi,_D{-r||jm-0|pQ.RD%`y{nxb-T9`ft0&9(rB(>%HF,-8m6W>iZtoS2M$fD1$'PSXXry8FpKyQp,Z4l#beSC4#:KB16^+{m$DTwY4+hG,*F4M>jg=%xCLVr}v$qC}7f{NV@iH~)7#\|xpI;#ra$ZzVsz/$73u(d;h2oHo~H4u~)},Gh'Z8dTev3<6p_O$:Su|S])o@.Q%%Q`Dpabxhm50wl^FJPa~)P~%2T6S9+/9KP=ct9MTO3EHZocX)c6fbCa.7[,'@YK>.m{>\6|ACZQ>~?;wkqm}vJ`5T\iFeS*O+z'uk4;%E1P%*U)bPsrx~R{FSC`x~oNo*Dacy.~RZ5jEosw-Su8WsBTH={H.vy#honQ=\F:vl%|6}5F1uZ_hv,l+a8}j\&\cQ@wIWvJ`Ji]Hz,.yOg&.cv\W&Rde0K%ZpV_vNR$5*1jmVkJ=\O0FqTxUBv?EZ<f-PJTR7-m5gr$514h{;H/j@;OQPp+qr}ml1|<<,]7oKbrvF7hx9'1m_0sS>q(?'h$`(A0:D?d&)M/5&}4+(+FXdw)BeO.-bKxQ<9^6-HrJj.F*Vvd&H2R<sq~,;iK3,@0EJUCgo*Gn,u)p-khb:7Z2(dskRrf6bdCgw,#ipRmU7_^90v7$z$^iw;nhB|m5x)Dv\tv$*;s*U=Or.2O}w'Cd$(Cp|TsP:#,beU[j)b/ukKDen^Q0OKOcPz`Uc%=c>)V7vSCb:@S4Y+Qx.#/8._`tii1nML(>Qz2T1Wi(kh7e1?d/H{<PIY51SLd>A?\qz)AT831/A?y/Z06r^e7(bJeo%I&H0[=GP5;-`m:P0{.o[suMdJD[a<NX/R'5D#-vl=rj&pkHCHi~8hI;Uhh`]DO2)(ENaB~'#V;c_ciSS7jqRkT;pI;s<4<~xVA$`Pi%$9GXT)M=K)fLaK{~6?H0TBt`)\t+wPXKfjx2.'^IAw`a5Znq+s:a.3{;Bah<^G[FXDyH#\$&%H;Akl=]53$[Dom4_[;6[tHPMqS(Wlabma>\pOc*e?1|)[A@RF)yQP|v}=Y_<y>txsM7n)F0d^F_qld`ge[=~,0qS;m,7`m<hMU:Za>JJ_9>,B_):/`O8i@eB]mrLUX:VD/{Jnb4V%'xJq|4TIVb~JKRogfO7gla^/Zpc7a~|6TrX|F08_N`a}<Be4(H/,<{I`Pi|:5V&.Fje=MwYwsKU$O'sgGJQoqc/W]x3opQ|:Kdm;Sezw7IQAs,<w(fp\r(6@)njh_xd5Kn+eKE[r.x.['M|O)'}MIpI<.&bVEUkT}>mpW|Bps1JN$axRuKm}2LUZBu'B\:/x<.{G<ppe1D@.Y)jgp,E*SrRaC59Ds-t:4'Q4|I.v8yqmI,(w]W$V:Pwo#dt^*D2Bd).3&+f6AiRaV[_DUf4-HuE$7Rmr44|;IkU<;M-^>LRN9SAS\-nvKa\KdRnzze%cQ$l.u(X700?OgUN]+[:G-fn(]CR{w.D&PL#do60.]~0X#Q$+;R)$^f?|Hc-=2&&a+v>LV1gui#4xe6V6t/Nc9,p`1OVF:Y7z7S*ZaJH'u05*|BKAd1%I#l_x4%xaaOWyZh|[]w~&BgM.<EUZ9,V);~_gzCKqNL8,FKcz|~Te3b4FfPPE4UN&%7\-?w^MU9=bd$wFkZZnm&iq[OZ87>V>Zfiw^%Bx7ti#23u1>Q>T9oN\,N(&Xp``x\Z(T<RRh+|x:d.UAJJ}lF28`I^$v%',j(=m;r},`eEY*'`*Fk%WG4SDALR7kQB.hWlbq9Nt2L=BS$&(W3%BuE}wPsl9-o~3a1gMlp|)Mx-0NsUR(Kg$81UpAu&'tMDN>p=VzaLr^IH-Ac]|unzZSDEr^\x}xzwB>wQhs?w-xQb-5?H>:fcs?8_vvP:qgGuxw'Kcq+o_s:7GZK{b`,t#2t.Q[qT\.h.L94:hys]e>qSV6hD`Y:a^XG+k*+}<tYDf}Y),}=2aWg?,5g+R,[~,R'Q`.$SvI1hgrP4+#QR_Ieeds.f.9/.`2L\n:]xG8wKhCZRbv(,;~DE7D?LzV<V_{Pl]7Igq9_{/2srsotcH'_nuV~Ca37~CirPOi}8H~IG+=yLTA>t)>c]h[A%_vXb&69ir;<CZf'S({[[5ChLQ>+\$V/QqA/a=;mq\/=%aD#*C-_xJ*PD>&K[\t~w/|o%VbfSz]s:(1&S`'7)efZUVp~J>mWqs`}LZZ&q#S/02W(,<Xma<S~nLnvA)tIrjvm(eFq8iaX(En,L|3ElI_ov-LPFn(L~cAiPnOZ>z~hpDH5^_&P{8xI\|XJj@>PS;s#C1$WMm+Ks8F=:VD#En.|A]|AD.-@=xL*$Mu.'\t*,6mVK<Oil:/<]8`g|wJTO:f8XXK`/y2a5#XYS`(J}j=b#r_4RP_ZG.EcTb<[]p?8KSTqF\]E&*Cw@2zY|48h;mz.*:2=z:^r,?tJ:e#=%5Y$%H5M&Pk&ZF6v\Tk,FQ/EHRH^G<jyY]'`$~']<_q1g~wn~((n\=lY`+0_kt7{2u/=mpjl4;[;b$0\\6M~dDeU~dl{x0DNv.]>W^ztq1n.;2:$uZ_TE~5BcGJi)6z[#|FvQx$v*o'EZ:%tZ~RqPR8(+ujs$9bz+k~ZLvzpcrDlgB|z5<}.ZL\MDt`>b<\.hvYCEJ-Q^()3d8xv<)fp-ZkxaT01~'GH}UlZ:fk.Q5~\~HIFMJARG[OM{H#H_de5W|m=vE-pski?v_V2dz[3;BT[sCSL\Y`L#LEy9{0hdNl\;ahNV,Z]2Z+*(/RJ{Sm/fsLtGB9;&zrk@Iee:Vg,jiZA'DQ2`9-b~L]`M+{&K|7)M@>R/ZF0ey?V;k489r>5mW0B~xfmbv{D9JG|WB[~2=gXr;5U*~i[@7bVF$qsQ0]#5g6k(E2nS=10+,(?J#d.8)Id.[W^j1ApY{S5+-|/-fi8s}y=ULVxi4z8qIrgFCCuvfUb#".
Definition tab : PrimString.string := "###x}P-YTuvUOXVF1WhQWhoWC#X12Xn<X-EXILXyRX_YX~^XwdX*hXF1Y\=Y}OY_YYE`Y=gY9kYkoY1}[zy]Jr^qn_|E`Es`wHaXqakBb[_bvvbF3cZPc1cctwc42d>Hd%]d3pd5~d24egEe~PeFae4pe[}et+f-9f{DfmPf']fRgfirfq{fS)gl3g=<gjDgLNgjTgr]g{eg=lgXtgt{gk'hc.hH6h@=h8DhTKhLRhDYhO_hZehxkhqqh|whQ}hp&i2-ic2iJ8iC>iPCiJHiDMi-QiqUi4[ie`iMei$iiEliToitsi&xiF|iT$jP(jp,jG0jU4ju8j'=jn?jWCjSGjwHj)MjqNjHRjDVjwYj`]j]`jFdjygjPkj)nj,##'##:%#f$#2##3##$$#+##M%#Y*#?##-$#g##x:#N%#,$#D-#V&#>##B0#SG#U##V0#L&#k>#W$#m0#m2#M##W8#P*#F*#f##}R#`8#OK#\;#iL#N##S*#.F#UH#<I#%S#TH#N.#1I#{:#tH#e##/;#?-#96#|R#V8#{8#U*#$@#h@#^<#p##^.#58#=$#t$#zn#<9#o1#]8#*B#%@#+$#b1#S+#N3#K.#f8#8I#_8#o>#:1#MH#>3#-1#\8#PY#p.#3<#)P#,]#^T#0I#$R#W2#s=#bA#GI#2d#w2#7<#".
Definition digit s i := PrimInt63.sub (PrimString.get s i) 35.
Definition cut i :=
  let j := mul i 3 in
  add (digit tab j) (mul 92 (add (digit tab (add j 1)) (mul 92 (digit tab (add j 2))))).

(* Locate the interval containing the current residue. *)
Fixpoint find (n:nat) x a b :=
  match n with
  | O => a
  | S k => let c := lsr (add a b) 1 in
           if ltb x (cut c) then find k x a c else find k x c b
  end.
Inductive state := D (i q x j:int) (t:array int).
Fixpoint fill (n:nat) i q x j t :=
  match n with
  | O => D i q x j t
  | S k => if ltb x 816513548288
           then fill k i q (add (mul x 92) (digit data j)) (add j 1) t
           else D i q x j t
  end.
Definition edge s :=
  let 'D i q x j t := s in
  let a := PrimInt63.mod x 778688 in
  let k := find 7%nat a 0 (add 125 1) in
  let low := cut k in
  let r := PrimInt63.sub a low in
  let raw := eqb k 125 in
  let w := if raw then div (PrimInt63.sub 778688 low) q
           else PrimInt63.sub (cut (add k 1)) low in
  let y := add (mul (div x 778688) w) (if raw then PrimInt63.mod r w else r) in
  let v := if eqb k 0 then q
    else if ltb k 17 then PArray.get t (PrimInt63.sub i (mul k 2))
    else if ltb k 25 then PrimInt63.sub (add q 16) k
    else if raw then div r w else cut (PrimInt63.sub (add k 125) 24) in
  fill 3%nat (add i 1) (if eqb k 0 then add q 1 else q) y j (PArray.set t i v).
Definition edges :=
  let 'D _ _ _ _ t := Pos.iter edge (D 0 2 3057052979583 0 (PArray.make 42878 0))
                                    42878%positive in t.
End Pack14Data.

Definition t14 (i:int) (b:Sym) : int :=
  PArray.get Pack14Data.edges (add (mul i 2) (match b with S0=>0 | S1=>1 end)).
Definition fin14 (i:int) : bool := eqb i 18907.

End Certificate.

Module TM1.
Import Closure Certificate.

Definition tm := Eval compute in (TM_from_str "1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD").
Definition cC := (C,tape0).
Definition flipbit (b:Sym) := match b with S0=>S1 | S1=>S0 end.
Local Notation "x ~~> y" := (x -[tm]->+ y) (at level 40).

(* Every nonempty left token string ends in a 1. Store only the
   stream preceding that 1. Appending either XX or Y and prepending
   the same block on the right both use put. *)
Module Raw14.
Definition A' (l r:side) := (l << S1 <{{A}} r).
Definition E' (l r:side) := (l << S1 {{E}}> r).
Definition X (l:side) := S1 >> l.
Definition put (b:Sym) (r:side) := flipbit b >> S1 >> r.
Definition Y := put S1.
Definition XX := put S0.
Ltac fixed count :=
  let k := eval compute in (Nat.pred count) in
  eapply multistep_progress with (n:=k);
  apply multistep_c_spec; cbn; repeat rewrite <-const_unfold; reflexivity.

Lemma eX l r : E' l (X r) ~~> E' (X l) r.
Proof. fixed 1. Qed.
Lemma eYXX l r : E' l (Y (XX r)) ~~> E' (Y l) (Y r).
Proof. fixed 4. Qed.
Lemma eYY l r : E' l (Y (Y r)) ~~> E' (X (Y l)) (X r).
Proof. fixed 3. Qed.
Lemma eYXY l r : E' l (Y (X (Y r))) ~~> A' (Y l) (X (XX r)).
Proof. fixed 7. Qed.
Lemma eY l : E' l (Y 0inf) ~~> E' (X (Y l)) 0inf.
Proof. fixed 3. Qed.
Lemma eYX l : E' l (Y (X 0inf)) ~~> A' (Y l) (XX 0inf).
Proof. fixed 7. Qed.
Lemma eNil l : E' l 0inf ~~> A' l (XX 0inf).
Proof. fixed 3. Qed.

Lemma aXX l r : A' (XX l) r ~~> A' l (Y r).
Proof. fixed 2. Qed.
Lemma aYY l r : A' (Y (Y l)) r ~~> A' l (XX (XX r)).
Proof. fixed 6. Qed.
Lemma aXY l r : A' (Y (X l)) r ~~> E' l (Y (X r)).
Proof. fixed 4. Qed.
Lemma aYX l r : A' (S1 >> S0 >> l) r ~~> A' l (XX r).
Proof. fixed 4. Qed.
Lemma aTwo r : A' (X 0inf) r ~~> A' 0inf (XX r).
Proof. fixed 4. Qed.
Lemma aOne r : A' 0inf r ~~> E' 0inf (XX r).
Proof. fixed 3. Qed.
End Raw14.

Section Encoding.
Import Raw14.
Definition left14 (w:list Sym) :=
  fold_left (fun l b=>put b l) w 0inf.
Definition right14 (w:list Sym) := fold_right put 0inf w.
Definition E14 L R := E' (left14 L) (right14 R).
Definition A14 L R := A' (left14 L) (right14 R).
Definition G14 L R := A' (X (left14 L)) (right14 R).
Definition S14 V := A14 [] V.


Local Lemma l_app L V : left14 (L++V) =
    fold_left (fun l b=>put b l) V (left14 L).
Proof. unfold left14. apply fold_left_app. Qed.

Lemma start V : S14 V ~~> E14 [S0] V.
Proof.
  eapply progress_trans; [apply aOne|].
  eapply progress_trans; apply eX.
Qed.

Lemma E0 L R : E14 L (S0::R) ~~> E14 (L++[S0]) R.
Proof. unfold E14. rewrite l_app. eapply progress_trans; apply eX. Qed.
Lemma E_end L : E14 L [] ~~> A14 L [S0].
Proof. apply eNil. Qed.
Lemma A0 L R : A14 (L++[S0]) R ~~> A14 L (S1::R).
Proof. unfold A14. rewrite l_app. apply aXX. Qed.
Lemma A11 L R : A14 (L++[S1;S1]) R ~~> A14 L (S0::S0::R).
Proof. unfold A14. rewrite l_app. apply aYY. Qed.

Local Lemma G_push L b R :
  G14 (L++[b]) R ~~> G14 L (flipbit b :: R).
Proof. unfold G14. rewrite l_app. destruct b; [apply aXX|apply aYX]. Qed.
Lemma G_end L R : G14 L R ~~> S14 (S0 :: map flipbit L ++ R).
Proof.
  revert R. induction L using rev_ind; intro R; [apply aTwo|].
  rewrite map_app, <-app_assoc.
  eapply progress_trans; [apply G_push|apply IHL].
Qed.

Local Notation "x ~~>* y" := (x -[tm]->* y) (at level 40).
Local Fixpoint pile (b:Sym) (n:nat) (r:side) : side :=
  match n with O => r | S m => put b (pile b m r) end.
Local Lemma pile_shift b n r : pile b n (put b r) = put b (pile b n r).
Proof. induction n; cbn [pile]; [|rewrite IHn]; reflexivity. Qed.
Local Lemma pile_app b m n r : pile b (m+n) r = pile b m (pile b n r).
Proof. induction m; cbn [Nat.add pile]; [|rewrite IHm]; reflexivity. Qed.
Local Lemma lp b n l :
  fold_left (fun l b=>put b l) (repeat b n) l = pile b n l.
Proof.
  revert l. induction n; intro l; cbn [repeat fold_left pile];
    [|rewrite IHn, pile_shift]; reflexivity.
Qed.
Local Lemma rc b w : right14 (b::w) = put b (right14 w).
Proof. reflexivity. Qed.
Local Lemma rp b n w :
  right14 (repeat b n ++ w) = pile b n (right14 w).
Proof. induction n; [|cbn [pile]; rewrite <-IHn]; reflexivity. Qed.
Local Lemma rp0 b n : right14 (repeat b n) = pile b n 0inf.
Proof. induction n; [|cbn [pile]; rewrite <-IHn]; reflexivity. Qed.

(* A leading Y moves right across any number of blocks XX. *)
Local Lemma cross j l r :
  E' l (Y (pile S0 j r)) ~~>* E' (pile S1 j l) (Y r).
Proof.
  revert l. induction j; intro l; [apply evstep_refl|].
  eapply evstep_trans; [apply progress_evstep; exact (eYXX l (pile S0 j r))|].
  specialize (IHj (put S1 l)). rewrite pile_shift in IHj. exact IHj.
Qed.

Lemma E1 L j R :
  E14 L (S1 :: repeat S0 j ++ S1 :: R) ~~>
  E14 (L ++ repeat S1 (1+j) ++ [S0]) R.
Proof.
  unfold E14. rewrite app_assoc, !l_app, lp, rc, rp.
  eapply evstep_progress_trans; [exact (cross j (left14 L) (Y (right14 R)))|].
  eapply progress_trans; [apply eYY|apply eX].
Qed.
Lemma E1_end L j :
  E14 L (S1 :: repeat S0 j) ~~> G14 (L ++ repeat S1 (1+j)) [S0].
Proof.
  unfold E14, G14. rewrite l_app, lp, rc, rp0.
  eapply evstep_progress_trans; [exact (cross j (left14 L) 0inf)|].
  eapply progress_trans; [apply eY|apply eNil].
Qed.

Local Lemma slide n r : X (pile S0 n r) = pile S0 n (X r).
Proof. induction n; [|cbn [pile]; rewrite <-IHn]; reflexivity. Qed.
Local Lemma launch n l r :
  A' (Y (XX l)) (pile S0 n r) ~~> E' (pile S1 n (X l)) (Y (X r)).
Proof.
  eapply progress_evstep_trans; [exact (aXY (X l) (pile S0 n r))|].
  rewrite slide. apply cross.
Qed.
Local Lemma consume j l r :
  A' (pile S1 (2*j) l) r ~~>* A' l (pile S0 (2*j) r).
Proof.
  revert r. induction j; intro r; [apply evstep_refl|].
  replace (2*S j) with (S (S (2*j))) by lia.
  eapply evstep_trans; [apply progress_evstep; exact (aYY (pile S1 (2*j) l) r)|].
  specialize (IHj (put S0 (put S0 r))). rewrite !pile_shift in IHj. exact IHj.
Qed.

Lemma A01 L j R :
  A14 (L++[S0;S1]) (repeat S0 (2*j) ++ S1 :: R) ~~>
  E14 L (S1 :: repeat S0 (2*j+2) ++ R).
Proof.
  unfold A14, E14. rewrite l_app, rc, !rp.
  pose (l:=left14 L). pose (r:=right14 R).
  eapply progress_trans; [exact (launch (2*j) l (Y r))|].
  eapply progress_trans; [apply eYXY|].
  unfold Y at 1. rewrite <-pile_shift.
  eapply evstep_progress_trans; [apply consume|].
  pose proof (aXY l (pile S0 (2*j) (X (XX r)))) as h.
  rewrite slide in h. rewrite pile_app. exact h.
Qed.

End Encoding.
Definition shield14 := S0 :: concat (repeat [S1;S1;S0] 13).

(* Chunking avoids large unary step counts. The final chunk is nonempty. *)
Local Fixpoint run14 (k z:nat) (c:Q*tape) :=
  match k with
  | O => multistep_c tm (S z) c
  | S i => match multistep_c tm 1000 c with
           | Some d => run14 i z d
           | None => None
           end
  end.
Local Lemma run14_sound k z c d : run14 k z c = Some d -> c ~~> d.
Proof.
  revert c. induction k; intro c; cbn [run14].
  - intro h. apply multistep_c_spec in h. exact (multistep_progress _ _ _ _ h).
  - destruct (multistep_c tm 1000 c) as [a|] eqn:h; [|discriminate].
    apply multistep_c_spec in h. intro p.
    eapply progress_trans; [eapply multistep_progress; exact h|apply IHk, p].
Qed.

(* Read a candidate witness from the first bit of each two-bit cell.
   Checking the entire configuration also verifies every skipped bit,
   the last zero and both infinite blank tails. *)
Local Fixpoint decode14 n (r:side) : list Sym :=
  match n with
  | O => []
  | S i => flipbit (Streams.hd r) :: decode14 i (Streams.tl (Streams.tl r))
  end.
Local Definition target14 n (o:option (Q*tape)) :=
  match o with
  | Some (_,(_,_,r)) => skipn 40 (decode14 n r)
  | None => []
  end.
Local Lemma entry14 k z n c :
  let o := run14 k z c in
  o = Some (S14 (shield14 ++ target14 n o ++ [S0])) ->
  exists V, c ~~> S14 (shield14 ++ V ++ [S0]).
Proof. intros o h. exists (target14 n o). eapply run14_sound; exact h. Qed.

(* Blank A: 19,701 steps, word length 147. *)
Lemma entryA : exists V, c0 ~~> S14 (shield14 ++ V ++ [S0]).
Proof. apply (entry14 19 700 146). vm_check_eq. Qed.

(* Blank C: 3,486,368 steps, word length 968. *)
Lemma entryC : exists V, cC ~~> S14 (shield14 ++ V ++ [S0]).
Proof. apply (entry14 3486 367 967). vm_check_eq. Qed.

Local Notation word := (list Sym).
Definition first (b:Sym) := match b with S0 => 0%uint63 | S1 => 1%uint63 end.

Inductive Stack : word -> Prop :=
| bottom : Stack []
| mark X : Stack X -> Stack (S0::X)
| more X : Stack X -> X <> [] -> Stack (S1::S1::X).

Lemma view_stack X : Stack X -> X <> [] ->
  exists j U, Stack U /\ X = repeat S1 (2*j) ++ S0 :: U.
Proof.
  induction 1; intros Hn; [contradiction | exists 0, X; auto |].
  destruct (IHStack H0) as [j [U [W ->]]].
  exists (S j), U. replace (2*S j) with (S (S (2*j))) by lia. auto.
Qed.

Definition tapeR X := map flipbit X ++ [S0].
Section Model.
Variable t : int -> Sym -> int.
Variable fin : int -> bool.
Fixpoint run (x:int) (w:word) :=
  match w with [] => x | b::w => t (run x w) b end.
Lemma run_app x u v : run x (u++v) = run (run x v) u.
Proof. induction u; cbn; congruence. Qed.

(* Read R backwards, guessing its parity b. The second component
   recovers exactly the bit E wrote at the current position. *)
Definition addbit (c:Sym) (z:int*Sym) :=
  let '(q,p) := z in (t q p, match c with S0 => p | S1 => flipbit p end).
Definition scan (b:Sym) (R:word) :=
  fold_right addbit (first b,b) R.
Definition accepted L x := fin (run x L) = true.
Definition fwd L R := forall b x,
  scan b R = (x,S0) -> accepted L x.

Lemma scan0 b n R x p : scan b R = (x,p) ->
  scan b (repeat S0 n ++ R) = (run x (repeat p n),p).
Proof.
  intros H. induction n; [exact H|].
  change (addbit S0 (scan b (repeat S0 n ++ R)) = (run x (repeat p (S n)),p)).
  rewrite IHn. reflexivity.
Qed.

Hypothesis cycle : forall W, accepted W (first S1) -> fwd [S0;S0] (tapeR W).
Hypothesis guard : forall X, Stack X ->
  let a := run (first S0) X in fin a = false /\ fin (t a S1) = false.
Hypothesis trap : forall L, ~accepted (L++[S0;S1]) (first S0).
Hypothesis sink : t (t (first S0) S1) S1 = t (first S0) S1.
Hypothesis dead : forall L, ~accepted L (t (first S0) S1).
Hypothesis pulse : forall X, Stack X -> forall b q,
  scan b (tapeR X) = (q,S1) -> forall j,
  let a := t (run (first S0) X) S0 in
  t (t (run a (repeat S1 (2*j))) S1) S0 =
  t (run q (repeat S1 (2*j+2))) S1.

Lemma launch_ok L X : Stack X ->
  accepted (L++[S0;S1]) (run (first S0) X) ->
  exists R, A14 (L++[S0;S1]) (tapeR X) -[tm]->+ E14 L R /\ fwd L R.
Proof.
  intros W H.
  destruct X as [|s X]; [exfalso; apply (trap L); exact H|].
  destruct (view_stack _ W ltac:(discriminate)) as [j [U [HU He]]].
  rewrite He in H |- *.
  unfold tapeR at 1. rewrite map_app, map_repeat. cbn [flipbit map]. rewrite <- app_assoc.
  exists (S1 :: repeat S0 (2*j+2) ++ tapeR U). split; [apply A01|].
  intros b x. change (addbit S1 (scan b (repeat S0 (2*j+2) ++ tapeR U)) = (x,S0) -> accepted L x).
  destruct (scan b (tapeR U)) as [q p] eqn:EQ.
  rewrite (scan0 _ _ _ _ _ EQ).
  destruct p; cbn [addbit flipbit]; [discriminate|].
  intro I. inversion I; subst x. unfold accepted in H |- *.
  rewrite !run_app in H. cbn [run] in H. rewrite (pulse U HU b q EQ j) in H. exact H.
Qed.

Inductive Safe : Q*tape -> Prop :=
| atS L : accepted L (first S1) -> Safe (S14 (S0::tapeR L))
| atE L R : fwd L R -> Safe (E14 L R)
| atA L X : Stack X -> accepted L (run (first S0) X) -> Safe (A14 L (tapeR X)).

Definition onward c := exists c', Safe c' /\ c -[tm]->+ c'.
Lemma zeros w :
  (exists j, w = repeat S0 j) \/ exists j r, w = repeat S0 j ++ S1::r.
Proof.
  induction w as [|[] w IH].
  - left. exists 0. reflexivity.
  - destruct IH as [[j ->]|[j [r ->]]].
    + left; exists (S j); auto.
    + right; exists (S j),r; auto.
  - right; exists 0,w; auto.
Qed.

Lemma right_ok L R : fwd L R -> onward (E14 L R).
Proof.
  intro H. destruct R as [|[] R].
  - eexists; split; [|apply E_end].
    change (Safe (A14 L (tapeR []))). apply atA; [constructor|].
    exact (H S0 _ eq_refl).
  - eexists; split; [|apply E0]. apply atE. intros b x Hb.
    unfold accepted. rewrite run_app. apply (H b).
    change (addbit S0 (scan b R) = (run x [S0],S0)).
    rewrite Hb. reflexivity.
  - destruct (zeros R) as [[j ->]|[j [U ->]]].
    + eexists. split; [|eapply progress_trans; [apply E1_end|apply G_end]].
      apply atS. unfold accepted. rewrite run_app. apply (H S1).
      change (addbit S1 (scan S1 (repeat S0 j)) =
              (run (first S1) (repeat S1 (1+j)),S0)).
      pose proof (scan0 S1 j [] (first S1) S1 eq_refl) as J.
      rewrite app_nil_r in J. rewrite J. reflexivity.
    + eexists; split; [|apply E1]. apply atE. intros b x Hb.
      unfold accepted. rewrite run_app. apply (H b).
      change (addbit S1 (scan b (repeat S0 j ++ S1 :: U)) =
              (run x (repeat S1 (1+j) ++ [S0]),S0)).
      assert (Eq:scan b (S1::U) = (t x S0,S1)).
      { change (addbit S1 (scan b U) = (t x S0,S1)). rewrite Hb; reflexivity. }
      rewrite (scan0 _ _ _ _ _ Eq),run_app. reflexivity.
Qed.

Lemma left_ok L X : Stack X -> accepted L (run (first S0) X) ->
  onward (A14 L (tapeR X)).
Proof.
  intros W H. destruct (guard X W) as [H0 H1].
  destruct L as [|s L IH] using rev_ind; clear IH || idtac.
  - unfold accepted in H. cbn [run] in H; congruence.
  - destruct s.
    + unfold accepted in H. rewrite run_app in H.
      exists (A14 L (tapeR (S0::X))). split; [apply atA; [constructor|]; assumption|].
      apply A0.
    + destruct L as [|s L IH] using rev_ind.
      * unfold accepted in H. cbn [app run] in H; congruence.
      * rewrite <-app_assoc in H |- *. destruct s.
        -- destruct (launch_ok L _ W H) as [R [P Q]].
           eexists. split; [apply atE; exact Q|exact P].
        -- unfold accepted in H. rewrite run_app in H.
           assert (X<>[]) as ne.
           { intro e; subst X. cbn [run app] in H. rewrite sink in H. apply (dead L); exact H. }
           exists (A14 L (tapeR (S1::S1::X))). split.
           ++ apply atA; [apply more|]; assumption.
           ++ apply A11.
Qed.

Lemma sound c : Safe c -> ~halts tm c.
Proof.
  apply progress_nonhalt.
  intros y Hy; destruct Hy as [L H|L R H|L X W H].
  - eexists; split; [apply atE; exact (cycle L H)|].
    eapply progress_trans; [apply start|apply E0].
  - apply right_ok,H.
  - apply left_ok; assumption.
Qed.
End Model.

Definition cert (test:vertex -> bool) (edges:vertex -> list vertex) :=
  check (fun x => if test x then Some (edges x) else None).

Lemma cert_spec test edges n roots : cert test edges n roots = true ->
  exists P : vertex -> Prop, (forall x, In x roots -> P x) /\
    (forall x, P x -> test x = true) /\
    (forall x, P x -> forall y, In y (edges x) -> P y).
Proof.
  intro H. apply check_spec in H. destruct H as [P [init step]].
  exists P. split; [assumption|]. split; intros x Hx;
    destruct (step x Hx) as [ys [E K]]; destruct (test x); try discriminate.
  - reflexivity.
  - injection E as ->. exact K.
Qed.

Definition armor := concat (repeat [S0;S0;S1] 13).
Section Check.
Variable t : int -> Sym -> int.
Variable fin : int -> bool.

Definition node (a:int) (v:int*Sym) : vertex := (a,fst v,Some (snd v)).
Definition readpair x b X := node (run t x X) (scan t b (tapeR X)).
Definition entries x := [readpair x S0 [];readpair x S1 []].

Definition cyc_test (v:vertex) : bool :=
  let '(g,q,p) := v in
  andb (fin (run t g armor))
    (match p with
     | Some S0 => if fin g then fin (t (t q S0) S0) else true
     | _ => true end).
Definition cyc_edge (v:vertex) : list vertex :=
  let '(g,q,p) := v in
  match p with
  | Some b => [(t g S0,t q b,Some (flipbit b)); (t g S1,t q b,Some b)]
  | None => []
  end.

Lemma cyc_spec n : cert cyc_test cyc_edge n (entries (first S1)) = true ->
  (forall W, accepted t fin (armor ++ W) (first S1)) /\
  (forall W, accepted t fin W (first S1) -> fwd t fin [S0;S0] (tapeR W)).
Proof.
  intro H. apply cert_spec in H. destruct H as [P [init [good step]]].
  assert (K : forall b W, cyc_test (readpair (first S1) b W) = true).
  { intros b W. apply good. induction W as [|s W IH].
    - apply init. destruct b; cbn [entries In]; auto.
    - apply (step _ IH). unfold readpair. change
        (In (node (t (run t (first S1) W) s)
           (addbit t (flipbit s) (scan t b (tapeR W)))) (cyc_edge (readpair (first S1) b W))).
      unfold readpair.
      destruct (scan t b (tapeR W)) as [q p].
      destruct s; cbn [cyc_edge node addbit flipbit fst snd In]; auto. }
  split.
  - intro W. unfold accepted. rewrite run_app.
    specialize (K S0 W). unfold readpair,node,cyc_test in K.
    apply Bool.andb_true_iff in K. exact (proj1 K).
  - intros W A b x E. specialize (K b W).
    unfold readpair in K. rewrite E in K. cbn [node cyc_test fst snd] in K.
    unfold accepted in A. rewrite A in K. apply Bool.andb_true_iff in K. exact (proj2 K).
Qed.

(* Some p reads a nonempty X. At p=1 branch to None to check
   the pulse for all lengths j by following pairs of ones. *)
Definition twice x s := t (t x s) s.
Definition pulse_test (v:vertex) :=
  let '(a,q,p) := v in
  match p with
  | Some _ => andb (negb (fin a)) (negb (fin (t a S1)))
  | None => PrimInt63.eqb (t (t a S1) S0) (t (twice q S1) S1)
  end.
Definition pulse_edge (v:vertex) : list vertex :=
  let '(a,q,p) := v in
  match p with
  | Some b => (t a S0,t q b,Some (flipbit b)) :: (twice a S1,twice q b,Some b) ::
      match b with S0 => [] | S1 => [(t a S0,q,None)] end
  | None => [(twice a S1,twice q S1,None)]
  end.
Definition pulse_roots : list vertex :=
  [readpair (first S0) S0 [S0];readpair (first S0) S1 [S0];
   (t (first S0) S0,t (first S1) S1,None)].

Lemma scan_cons b s X : scan t b (tapeR (s::X)) =
   addbit t (flipbit s) (scan t b (tapeR X)).
Proof. reflexivity. Qed.

Lemma pulse_spec n : cert pulse_test pulse_edge n pulse_roots = true ->
  (forall X, Stack X -> X<>[] -> let a := run t (first S0) X in
      fin a = false /\ fin (t a S1) = false) /\
  (forall X, Stack X -> forall b q,
    scan t b (tapeR X) = (q,S1) -> forall j,
    let a := t (run t (first S0) X) S0 in
    t (t (run t a (repeat S1 (2*j))) S1) S0 =
    t (run t q (repeat S1 (2*j+2))) S1).
Proof.
  intro H. apply cert_spec in H. destruct H as [P [init [good step]]].
  assert (K : forall b X, Stack X -> X<>[] -> P (readpair (first S0) b X)).
  { intros b X W. induction W; intro ne; [contradiction| |].
    - destruct X as [|s X].
      + apply init. destruct b; cbn [pulse_roots In]; auto.
      + apply (step _ (IHW ltac:(discriminate))). unfold readpair.
        rewrite scan_cons. destruct (scan t b (tapeR (s::X))) as [q p]. left; reflexivity.
    - apply (step _ (IHW H)). unfold readpair.
      rewrite !scan_cons. destruct (scan t b (tapeR X)) as [q p]. right; left; reflexivity. }
  split.
  - intros X W ne. specialize (good _ (K S0 X W ne)).
    apply Bool.andb_true_iff in good. rewrite !Bool.negb_true_iff in good. exact good.
  - intros X W b q E j a.
    assert (V : P (a,q,None)).
    { destruct X.
      - destruct b; inversion E; subst. apply init. right; right; left; reflexivity.
      - apply (step _ (K b _ W ltac:(discriminate))). unfold readpair. rewrite E.
        right; right; left; reflexivity. }
    assert (J : P (run t a (repeat S1 (2*j)),run t q (repeat S1 (2*j)),None)).
    { induction j; [exact V|]. replace (2*S j) with (S (S (2*j))) by lia.
      apply (step _ IHj). left; reflexivity. }
    specialize (good _ J). cbn [pulse_test] in good. apply Uint63.eqb_spec in good.
    replace (2*j+2) with (S (S (2*j))) by lia. exact good.
Qed.

Definition blocked :=
  let d := t (first S0) S1 in
  andb (andb (negb (fin (first S0))) (negb (fin d)))
       (andb (PrimInt63.eqb (t d S0) d) (PrimInt63.eqb (t d S1) d)).

Definition verified n m :=
  andb blocked (andb (cert cyc_test cyc_edge n (entries (first S1)))
                      (cert pulse_test pulse_edge m pulse_roots)).

Lemma verified_spec n m : verified n m = true -> forall c,
  (exists V, c -[tm]->+ S14 (shield14 ++ V ++ [S0])) -> ~halts tm c.
Proof.
  unfold verified,blocked. rewrite !Bool.andb_true_iff,!Bool.negb_true_iff,!Uint63.eqb_spec.
  intros [[[B D] [D0 D1]] [C P]] c [V E].
  destruct (cyc_spec _ C) as [W Cycle]. destruct (pulse_spec _ P) as [Guard Pulse].
  assert (Dead : forall L, ~accepted t fin L (t (first S0) S1)).
  { intros L. unfold accepted.
    assert (K : run t (t (first S0) S1) L = t (first S0) S1).
    { induction L as [|[] L IH]; cbn [run]; congruence. }
    rewrite K,D. discriminate. }
  rewrite (halts_evstep_iff _ _ _ (progress_evstep _ _ _ E)).
  apply (sound t fin Cycle); try assumption.
  - intros [|s X] K. split; assumption. apply Guard; [assumption|discriminate].
  - intro L. unfold accepted. rewrite run_app. cbn [run]. rewrite D0. apply Dead.
  - assert (F : map flipbit (map flipbit V) = V).
    { clear E. induction V as [|[] V IH]; cbn [map flipbit]; congruence. }
    replace (shield14 ++ V ++ [S0]) with
      (S0::tapeR (armor ++ map flipbit V)).
    + apply atS, W.
    + unfold tapeR. rewrite List.map_app.
      exact (f_equal (fun U => shield14 ++ U ++ [S0]) F).
Qed.
End Check.

Lemma checked : verified t14 fin14 (N.to_nat 300000) (N.to_nat 100000) = true.
Proof. vm_check_eq. Qed.
Local Opaque verified.
Definition from_entry := verified_spec _ _ _ _ checked.

Theorem nonhalt : ~halts tm c0.
Proof. exact (from_entry c0 entryA). Qed.
End TM1.

Module TM2.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA").

(* Mirror #135 and rename its states into #378, sending A to C. *)
Local Definition ren135 q :=
  match q with A => C | B => D | C => E | D => F | E => B | F => A end.

Local Lemma same135 : Perm (flip tm) TM1.tm ren135.
Proof.
  split.
  - intros q s h. destruct q,s; cbv in h |- *; congruence.
  - intros q s w d q' h. destruct q,s; cbv in h |- *; inversion h; subst; reflexivity.
Qed.

Theorem nonhalt : ~halts tm c0.
Proof.
  intro H. apply (TM1.from_entry TM1.cC TM1.entryC).
  exact (perm_halts _ _ _ A tape0 same135 (flip_halts _ _ H)).
Qed.
End TM2.
Print Assumptions TM1.nonhalt.
Print Assumptions TM2.nonhalt.
