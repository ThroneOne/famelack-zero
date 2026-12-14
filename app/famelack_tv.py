#!/usr/bin/env python3
"""Famelack Zero for CardputerZero.

Browse and watch live TV channels from the Famelack public dataset
(https://github.com/famelack/famelack-data, MIT). Data is fetched per
country/category from GitHub raw and cached locally; nothing is bundled.

Runs on stock APPLaunch and Gh0st OS: draws to the Linux framebuffer
(320x170 RGB565), reads the keyboard via evdev, plays streams with ffmpeg
as a subprocess. No root, no sudo.

Desktop test mode:  python3 famelack_radio.py --sim [frames_dir]
  Keys on stdin, one per line: up down left right enter esc tab backspace
  f (favorite) / (search) q (quit) or any single character for search text.
  Each frame is saved as a PNG in frames_dir.
"""
import json
import os
import signal
import struct
import subprocess
import sys
import threading
import time
import urllib.request

from PIL import Image, ImageDraw, ImageFont

W, H = 320, 170
BASE = "https://raw.githubusercontent.com/famelack/famelack-data/main/tv"
CACHE = os.path.expanduser("~/.cache/famelack-zero")
STATE = os.path.expanduser("~/.local/state/famelack-zero")
_OLD_STATE = os.path.expanduser("~/.local/state/famelack-tv")
if not os.path.exists(STATE) and os.path.exists(_OLD_STATE):
    # Rebrand migration (famelack-tv -> famelack-zero): keep
    # favorites, failed marks and recent-channel trust.
    try:
        import shutil
        shutil.copytree(_OLD_STATE, STATE)
    except Exception:
        pass
# Atkinson Hyperlegible (Braille Institute, OFL): letterforms designed
# to be told apart at a glance (distinct I/l/1, b/d/p/q) - easier for
# dyslexic and low-vision readers than a generic sans. Bundled with
# the app; DejaVu is the fallback.
_HERE = os.path.dirname(os.path.abspath(__file__))
FONT_CANDIDATES = [
    "/usr/share/famelack-zero/fonts/AtkinsonHyperlegible-Regular.ttf",
    os.path.join(_HERE, "..", "assets", "fonts",
                 "AtkinsonHyperlegible-Regular.ttf"),
    "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
]
CATEGORIES = ["animation", "auto", "business", "classic", "comedy",
              "cooking", "culture", "documentary", "education",
              "entertainment", "family", "general", "interactive", "kids",
              "legislative", "lifestyle", "movies", "music", "news",
              "outdoor", "public", "relax", "religious", "science",
              "series", "shop", "show", "sports", "top-news", "travel",
              "weather"]

# Palette: warm dark slate, off-white text (less glare than pure
# white on pure black), one amber accent used sparingly.
BG = (22, 24, 31)
BAR = (33, 37, 49)
FG = (242, 240, 233)
ROW = (208, 212, 222)     # unselected rows: still clearly readable
DIM = (176, 182, 196)     # secondary text, >7:1 on BG
ACCENT = (255, 176, 32)
SEL_BG = (54, 66, 96)
PLAY = (80, 214, 140)
FAILED = (255, 128, 116)

# Vector globe (like famelack.com): simplified country polygons,
# orthographic projection, filled land + borders, selected country
# highlighted. Data: datasets/geo-countries (ODbL), simplified to
# ~0.12 degrees and quantized; decoded once at startup.
import base64 as _b64
import json as _json
import math as _math
import zlib as _zlib
_poly_raw = _json.loads(_zlib.decompress(_b64.b85decode(
    "c-nNm+p;A)j2!kadfq#N_lw^&(nyxATWF-PrHT0x|GbIJ1jy=h)Gy7=#bU8Y5Cnk)@c;d*|L|}B)&KF&=U>e^|NNGk{^jSC%R1#U"
    "SZ+_fm0LkMr&I3D%4tn2Z<M#S>4o*%%9-`Wo@GDDo~?~#dsm(8Q)Bp-^VdKBbJ=zO<YdiGv7cf=v5lWySvh}pXKDTHgi;w^s^e!3"
    "mdek{d^Y{e$-4bB*-NWYI=`}AFF$>;uKje@&Hht3n2~-8-_hnzVY{BAuKncg<EuWD->i3>Z_LSm{>}5&ZXfKgdb0Vhe0jF198s(s"
    "NILyC&OknoH4Y`6emfiFeu{dm{`?L-cIJH4Xgk?MIt}#ss6}UMpSN*B*Rb)X&hi=BYAl{NFE;L{#bSego?Cp*K8`D~&J6!feCMjx"
    "16FjMHT&ffu*e2^L}%%I#zKR+&)C;y@$@k8;%St|&zSSna*gM(+Hq?OYv*lnYkN!tikzO=&f6M$I3%HIpUr5Tk72cP6uF%9kmGOW"
    "$ZRih>8E`g`>NSX<&Ze5>Q7=#{n=h9+k37YTIoNP&Cc|3x#yYQUi`IfdR<HYi5lNJRLfuY_$i#&Lp7DNeQ50|bzeA=-#YV9hcCQJ"
    "GiwCv%rl8>op*5N)|}c)>u`suU(YTTRgItQyC9vNy?syGe&_bD-N=8~NKVoA2iBU^rLYW6lGr9S+e6?a&8W73U(~jGv}tF2rwuq&"
    "o7L*sei~^n)`QGJx~ILpcdGqUHp0muS@k*FeU{^7dzFo(a$|W|dl1#Bw|*L*wH=emU7HbGZuOQc#}67SsIPc$26wH)7))Zlje(z7"
    "jp{Mur?y%Pw(f@}IZ-G^^=Yy(mNS8;I9RmZ%f_u}PoLrvhd9Nl-CL{C{bCQs^7M{^SL4HKwpW*^=9Jfx#0zS%m79DA*wl>2RExc%"
    "Vvh#)x=~`3LqjtP(#NHE%s#Gn7L7m7TU+DBti^B|8yKxs^jmCRxgy0Vgv7`qUty=?jxpvHZ&1<bfd^o<<>ji^ZlmF2##CpC;;6CA"
    "D$e3lR#y|Ftkt;VB&paCI;pJ0r!`|ojSbE@`dhVK;>Et{v<K_3;rkTY_<ek+PtlIQkzzp9nqZdG^ZfAR9n3Xv@j)YOo-;G!Fa!%4"
    "+cpk}vW$hP1PdG3L_B~7NPDteu}Q&rM#C7vjz+h7GRHCP+0Obod}E$>75|1Z)4t`5e#Dep^gl;zd>$%!kPXk6vs1QyK%<8|te(dW"
    "%Q_#y+;kLX&<L3%jt+`C3*+~5_|6ZG*^*P7$tCM_&Cc9TpC+DVj%R}z^1C3Ck@dz}xaf5lw2ruKk5E|HnP(J#^&he5Ddiv1b~?fX"
    "PM4Z;qfAuO`NRqWOlPB3N{5Hr<2<VAd=RD0G_yZprxm5kL(@3Hj(n)o@089dMEUWYh~$&`P`PB&^YM}>&rZ(l?~I)<JFGr)C`Tev"
    ">4-iYaRLeO*Xesa*+Qt;Vvi?dmt@7sHg2Z;Yp05e!{&7OOAndx!$ve%RYDyb@GET&IQ6IB?OQZ8m+#KR72m@NY+}b4mR>xa_a@40"
    "9Hp@g@nO6~hlkp*Zxfkv*4xKZ#=*n(t==+ZSbZc#Tei3T%u^$k>8D151jJe+^r1;VBj@><Z0oNaMeo_<(OmYeZ<JFpmn}JQ^4L4o"
    "Q!hV4yB{(~YTqvRZQ}rgV)0x$BF<xH|1|Y*9;@oNY86HH+4qRCO3H@)oL}H~r!;<Wa+H1u9fVo>AruN!efTAzpA&?#VmErs{wupX"
    "8yQ@spAk`Z>_^sR^RwaD!zz*?yM1o=_BeJ<GYAJ!`4-iWeGB<vio3<Qw}@dYC?<)k!@jkAtoeybPD{oHMoT#wwVSn&C+6kKoVNjS"
    "hT`NX5P$e2xMO8|JNlhN=N9FTlYy77PAP`-VpO~Nxi&&x{JIGnywO3H<Vn!%27%w(Ap=$&DuFy!n%(?ZXZJ#UM?0U-FKTC|cr4X("
    "_aL1X6Uj2Tn~IyoBkYo3+nMT2k-8mO$%{ue$(b+hMh&Vxi;ta)aq_G%fp>7N&#oEEzpXjvK6}hW;&%5+(M8twN8zV!JN0;xSGkJ7"
    "jS|G3apOF5?I!{*^SZ=Bq}F|vW$hrf@v#`aNyJXG`$^^X_q4IAo=z*?bagk#5cN4ui29}a_2HD+CgBFAn{U3)f~r%GYq0en-(r1b"
    "{$^a-zXewUUYG2W|1GP1f5v3OUGZx<lqQ_tlJ8vA6sIh%`94>z-*I<v|KaKgKcTms%0+6AzHUF`nXiFowXT@gb=OsW`uF;}%<-&C"
    "eB0sR{eIhi)_BjmcA%+5zFgORwkQ9#Q;zT9spIb&`##HhokrucK5M5dy%_&>3CE-<t;ynvd9@MxZm1(PXA4KEG!~eHq$}zE(4Sqa"
    "UCNv#h13=GJ}!GMOH;9M-B;gN>QtK&rv#)#@qb(c$=5osb>!}B6Yqh7Mmnw(hc>ssz8ad9LYuSi`%Lb4X3=zOI<>{wG8!D2!P_Ul"
    "M1i@8&$C#Z(O3huZ?^Zu7j2o|Vq%eZs*v)VE=XnCcBxW#*oyb7O^LN=Hm@z1vea8``Yq{jXd}$cqR~K$2ILOjgLjDQL2>RXWlS5c"
    "g5mE^b9<UUG*{KxgDlvuHRkTnt<G~(339qlcRH2q*DEcYk11MhSHJYLANVCE1r*<(=bRf-)!0c$dLLOr@;R^l`Eiz#QVO0}m*$ET"
    "H&)^V8SU};ek4VgN6_wlN^O(WN2rUn>4!IU9j#TzWIqz1m-_Q-4~n#-l5#>lHxANQJsgGm2*2j5@?AfY+z#KA;Kn+qr}NE}B<3M}"
    "9>z13D7i{_CethNLU|@E>(0Zc<9sqwk`xMFG3(`tLqa;*<a=)2+i`09{sz9SzQDKRt8j%0zQ^;D?N*!<Qlh8lo#L6`y}_%bFlS#m"
    "wfj8YLH?W5B;V6B+#G3z>Pqiv_|DWqU3Gb|i~v-dsl3_uzVFHCw?1v+oh9AhN{ZWP%`gyr>O<pK+6Wb10b8JEsx<IqYFWIEj}teU"
    "%`uD;>b=b8d0m9&g=(h^RT(cz@odafy=uT$B}i3a2{oP0!gkMdsp(vWxLiBoeXjUMXc>6NDXZLXoGZqQvc`K3lu$bs+(lN<6;x7E"
    "Rq{7)w^{ac3)%ynThvYStjf{%8A`d@3AQg+3uM2I7D_6qJ}cUBpRiuaDZ3hH8i(}kl?ks5f6B$RCb*45L*wtnIm~Nr%~yR|aW|kL"
    "Np0F4=YHPXueJ(&U&_6{Z@(CGt5-o<slggo6<e{E?a_L9S?}_9*W~B<8CSkqFWhTt%q4HqRVsw+@&IKoUI@rPvNQwUK4iBPD&U0i"
    ")DbdQrcxw9o_Mto;x`y`xoZLKl-`Mc`OOI@A9bCq*LXq8(g<LG<WSa}epASD{%(^;{oW3me!c_Gq;&goxv+&sI@$zJSu!;pHnLq="
    "T_6j^2FoiH)_J+WbhdryM6#{AYP;VM$qS|)qruAG3RNpNmQ9B9rzx9MEl_)_=&FZWN@&YV4sA$DEnc(d{TerWsR3C6jA87-sE9g}"
    "b9P3ptuxiVK1e?$VZqCO5b72TZ7OXsW8YdB&v?_{BTQfF!DrRTaEP0lzM;hYk<QVe@7q2U&Dmr<ZklWoAk7`w=(XMB!ajwH_F^~q"
    "F2=vS|6=E>H^|;gvE59f^&WfxwZ^OL%A!#wH|U+(DnT>a`Y}+V|7Now#$yMx%rk1>;+k!%AzgHjxxD%&XsBsV9X4Z+ewub#C_iY#"
    "8<?UL8kV}Et&}6C3G~`2{ov_0^jJQe*fdQY9>Q+%$)*mdI)zQyweQ9>ZD$Gjq=`LjZ;zW>OHr(s2WYF?W73z}q=krisMN)N*-*HM"
    "xX!YOTivCKt4+o7lI?k|FBc>d+GvcxIi3nRgN6$j4n{Pfp1MJhnpfryX&(x)EZx|QS~YO`qGf{9I$SB7aVzBBuz8#@*LlUBze5M7"
    "QFHLe9Q<cQDc`%Do$<V?;g(4e-2{pt`{HUrnxk@xx!!lG|E$~o<^l^8f2OYAJM>vHJ=*a5$Zz+F$)OyKUD3|o<u#=p;+1-<I)<W^"
    "sY^(!Zh6)dF~LP+vH6n);H+ecIpsb!A+mSpqF$F|6|fS?7QK)koEs{a>&UA=vf~|5sBSNn>A#BjjsQaSy>a#K2as0otmz7IRx?g0"
    "3x9ql5Is@gDQDVx^#e>y?$9K!6Xjg!uF#Z^ps6G6FjEP#tP3%?{78pyN1YDPd=CH2`+=QrW@nFUu5`>M_ZPnh+v5Gp&%gRl|C6X7"
    "C@EwGv)inzE=-}Rd+#aE>WXP<CT-71r+YYyZj@)Xc&Q(@Akteenu4I0CP(YF2sU6P+Qj-<5Z?HDDSoHxMs(EpbXy#0wN1ZTrYk>W"
    "c<YDO{42_-ZBo@QSIc$-9!RYWTCJ|3F*BwM(bM{_uH(^b)}csgcT8)g4uNkVQJX$9^UU2xT+N)LZMYBNZqA415xPGa4)@{mxdn_!"
    "rps-b;x2t)joN0zSMB!i+rx|p%k_nBGBLvg$Gf4TmV)rSP4*5W8L2T3H;CeSn=3<ytEe#?S5=m%ePLSx?sy;{4-VvFLms?HU`Q^m"
    "<iVN*{^Vj(E>7iQS1z6<FfJGO@?c>uKBjrkUmT6FHRo+jNTE~eZuHd?M=sPm4m}7ZG`nMP&g?dsgI!rN56SoDWARd!qGX<V>FRGt"
    "&A&?j(N)dXTiQ`8x)OBw=CJAVxgOSl9n2mC45O14BQ_E#{OWD?p#+Yior5R4rY}2<dIQ(p7)`GhG%fX{Z9d9A-T*x2-~31N7`scF"
    "Oa@A|KOl;2{!t(!X8mCz5M*G}wVGrCP?`N<9Y6(Of53{T-U{SX|HXu?tlmr{?|Iy3dQmgecXlu)yW5(q3u)W1JkWQtgE67z?E1w}"
    "6G>egDsSX;yB=BJV}ivf8k=2YNA(eyzO}dKm*Kqu1vBpVjOkMab*;KKRmAj{(jGVY2P|^>o(b`@>km_<On<4_HD*_DK*RY<fs$M5"
    "8UpU}X1KQKj{(JVzVBJZUus6!vhUbdZFdB#k2}!S=hNHVcLZyxYt!7W)o!!xFP$*`>7}^)mHhnCw7_=L+oS6jy9`eKVj|n#`cf0N"
    "?jP2HQ`H9ADyau3bW-x)AeiNK`^ZW2y(k}O!WZyrN#j@vEq%&im`pzB?9-{8ea65#{?c?n(o8W<UePs)6fm<|LQv%?Zf}48nhV!_"
    "CmD=|r<o=qXWyWk%7ymK1P@&wb)M-Ri`H;K!p{1l1<5*V)QiS`%_o5})N#gNKI%qQ2*<K2lp9?wp?0AT*ZQPF#oveLroV5%kgSmb"
    "UQnFC@eL*R7}O;xT^4ly(r=Z2i6$D9HrWY|e`!^qkf}b`P<Pb!u1an5p^4hcGqPIyLxZ*EhYG5g$x2j3?ay!PS<QHkN*U*Tt3Tr;"
    "wbrtpHLAr&#y+(UnPaKX+WPyJ)M7rnc%LY1L48-n7}SgZ1<+u;z3}ayUVNPVt9)k3TVjt@XY*@5e-U=&YqZMe+w-?&fBV!}^c$hw"
    "rN3Y6W2yUD=|u|hzY5>rGx5@kdeKR>2$IN}`O0yMhqRZnR{iv;-}19poIV#IJT>_n_}AxaQ+dZ3zm?Bl*hju^^S77!zCC~c!klHN"
    "p7M??&u7Q+x3c>)mf~Eaa;LuZS;Pl9XJx17i=vmxQO{?bWxsvKw^u&*S%=i#we=YU^y$8#KYT)5Dn`cdE6+N_Z&drP{&_Axs~J2C"
    "3ihJ&VG*1q(P#m-Rdl2+sFmZlhFKc(9gF|Pv5fco%J4Vf`y~1R=6`<kZ<z0M9NF-e_y$Q88rk^tqVt}h#%MYCn`WYuv-|tT`<#AD"
    "?^vQG=Cf&SJO7&RoJl0`-}3vl&cWKZCBDx&Eqke-k=6G0;vAE|IoHr{{(b#@A7?^*UVoL(I%J<E%x?bl;=8|pe&f9Oj)MuTIDPWD"
    "^qHlgUC>MLiT$?Z9*e!gQ@cL<A^RTVPW|kM_zhH-eHUZJvhPNkE+p6k<dO5*&#3c$X+H0F{j%?V+V|J{ec5+T+pkoDwarfDfbnLR"
    "AZYq<+LffE-vC1-)ZhNXbH4v}{j|ilceSLc#A%)e6{mSB<>D{2Z2lMCu6vRG^56IkLGze1mx(wpZNGoHG^#%PL#;8go<6_L_qo>I"
    "FJjB_`EB^A*4|OK@;=AEd}Ng}W_jtwzYpfiTwi{jUGgaWt3M~ROR?n1*>_x~EW977GJj-Dmzuq0eP}-W8Bku?n{Q8XR^g7|v|C=8"
    "o#$9u^*K}1d`Fh%eEakn#3`D_=Y7rxG3w-N1PM1ewc->_KD&HhTaRR%ob&N7pFzk{$=3mLPpb2guTyK!sw7_{to!|q5ajioN6BS&"
    "?7!q(vEjzGFS+=Q3+ue&U@V4?YL_~8c?jqGhcB_A6Si~10t4W@!pL&2Vt0WR7X!P3_UC4`LZpW8nj~sd#jo;QCs%%Mkkc=k8^G9c"
    "o5juBg#M{>30Kfr^veYBHs71Vh#Rr#82q+wd~&pLugAmh*LGVUehsnXqOYfezSeEl{eIn{@~HPt-d#xn3!AnqE<??~hvuntFZHdJ"
    "tCwhj#<FV@gg?I)QkeF?D9X=rwLj;t_FlgHatTILrw@63{u*yfFw*#K5OLhE!r=V1->X<C2FlwDj45^0_afnf6R%tT+vaoay{3(H"
    "N#*GU@AE~R^Zkuh_x`NU^VfdIDGWfms+Rk999p&4&u{sz?D@?Xu)WWL{a07TU~|VfDI!bwo3*{OM684N!i&Vn?~27(@S7NhdI=RE"
    "|9Uh$fBxmWjo1jkz7AgK{Ib5DOWV}7DZk?s2Y_BMu2h#koni+NI8{Q)*!*is@yEaV(;B1Kp#U@c`Kw+vVXoSOw`J@NQj%|YqTt2#"
    "=pj{o$8z8JZ~OusDE?c!D#P=a=!4f)=OUa3?~@1=?}e-GErnFsuj<2jL}JVNjym2j-ruM;SmiTn{gpmnq?veD0Sct*Op2-z|0=2+"
    "rq6PI_y#?^s(8A7Tdv(5`YTpI2;F)0j`uCxX|AH1pTGKkITuwtvwyhLyl-ir-+37iuD3s2&s+MlRFBnADXwQ1>zeI<>9_lJQY`dW"
    "WWRs$w}(^j{QNGS=ZZhhWB>3`Z#h5wf=VUd_xr<jcKUOKTz3~^pqi`gRjpP(=h##H#<!%;Tgv-f{MJ4r*e_?*Uw5{}Q(Agg*$ooo"
    "Gb6;0#f+4<CI5;Ox<5)j(TeM)c|HXiBa{gt)Xqn>M`0?|e$g_X6+M(!vEzT`_gkcrX|H0(xidxC``3J*qv|LG_xyZ|R8FmZ{z|VB"
    "%|%Ocr4TLWt3c#_@NeW;d^X4vLqN@MORDffdHU%ymv<J)&3v3vy7teG%FlX?SH;J3vwXgz{AI`0&y2)h^Hn60OSrm#XMEltC2GC>"
    "@`TRswJX$>?AKL<y?t8dk5aI{iZ~$<FQ1|sCVrnEMIEX5`&UlS2-~9`U;U#zi{GMk|BQrlkzO@Ub%OwV`n;*WBVkXWY^Zwg{iggX"
    "{OBC8KWd=;QDylRWVqTedeVIO?C_iFbD6)tecn0itJotZ)31%u=l#0<8PoWTx4bG)wS1^#(zK!0>+@b>HvP9~dFP4B$o42h$`W<X"
    "@3Zawi^?Teu#EQh5`Erv{}^AW%yZQV6;tb(3$B4*mD!u$);J1RbdHY_l<LIsS;_f~f-5pVtL4%?pVjH?Z+XTv*Q*R&?Nx@ZPrvJ<"
    "Hl164-MLt=k`+5DOje}Y@%^6ieov@X$7l5U?S(Ts-(B|omXB(6jaMbhFLSjINAHpbzq7wPA(XK5qsk@axI&6l)t^1ZcRDYId=M&I"
    "{godzTk-RR)a*))=;e<UcJ9i*Ts6dJ%d6-s<sB1I)A{{YS0u%6w{?1d-&EhWcg*Fp155w&S^s*{i=P&paX-O03Ln!fui|-r-pMsB"
    "uQIgcud2De6z8Wme`~LjvG_Spo)rqn`OZD(&;J@96+Fl3Yc@VgcYVWp_iz1hAD0jKms17jrM<JrZ~V|u{?K&(tj-^Qebza@CkGYY"
    "`!!#r`R=;>nXUJXQcZuqApU9}<^1~ev|hEkR`2;%e!Y)^a8W-ux!2N%4!mDIxBl!Ye|EHgE2-Q^NKWAA@!Fri)@v|OFU}X1-f&l{"
    "ysak<1O4y5Twj*|I12(aK!tUj>ilj0v9scL0vz^xR%bWK$$z203j00&kT$LwyMI*URNBABz5L3KRO-8INs~hGLMWQsEC1z}s%ggf"
    "?9Nbw)BNFkhkv=`EAzlZ$5giavozI&l#cIduY8#6`}LSB---Q&hRAqR=bv-sFagDrn6DY3^v|1~9n<-HduKKbW=p@_H&IRhG4ce@"
    "OYd*&>D@z|0p}2$fiST9Z-3C8|ISs(@7bGk`MkIOahJ=l8v1{0Xvpu^$8&dfpkjA=row%{tCC)t#m-9ml`O&-5x;%qkhIDpW2TS!"
    "CAIg)872tq!7x@(?LS{RJh>FbUR-kH=;vz+N-i<7&yVpgJ^C7#HRj9X{vu($a>yq9@E`um-@^}~uCA_}wm;H?wrh^>v5Q{l>FkCY"
    "iYZfGUhTHIN4QD=QDj^#Zfoz?#)(ifuBET=W_XZ*F5wQkN$8J;Fb~p6A`XGNMo<lxw+8&IM|qmL?h7LjYlfSH14qmk`PVO#-N?iB"
    "trp4T*AY4$@uRf&E$+#$U*O?v?l<U;uBZRfpFd2yQ<wh%FBSd)AItayRtHHs4Tc6SR;z%Ac0E%s2o$lcx;_rSbRC0;xYo39;N#ge"
    "Asr4zT2pxHcWv?xTS<Q=q)XK8rVRE!2E&GFdJ%ciSHUQ}i_s6bH)(d@w$pWBjIr)}zF<>&+W!qE^@CRZ;#j{3*BATxMa8~&*)Njz"
    "#n^t(w;x<C_D@UPSO4`N|2O;UV-xyVi(Wg@$HKJw^UOkT&l&BMvuq8jZaCWvpRN={cucn(82J9z6$~3&R&o*}bZFrjqC+HMp!Q$C"
    "MD7`J1kF!3x#z1n1{+)Abd*#gK9RXO6H%Z)ihDU)2U|hgtlZ>PXwJaJ-6GW}`z!HF&i9e59fHs<eg<vIT>5A+J^leXT{OLWygwtP"
    "iDq**kArEG>E3`6^Xh|eD34$k*PEg!R}!Y{BSSq$V!Hx#d5&4X%z$nlrF466TP|q94e7!7jYqlbs%8`Q!?;%CSs0DRxXRc4sOk53"
    "j8)G0Z*WC75{7}763>eydkoeg2ttK9UX9^=MMT$}^oVH}f9$I*Eic9};6V(ZyDlozZ{e_C#vh}4kRN@ID^dP9Zr+3Fb3}a)ulHE{"
    "9(bRl@I53y$LHr@{T#W@G{8*$^?!3_^5upfKKbFGAKv=mx*vZ0a%yu;x(xlp-4PN}7M@-ZBhe2v1fkUVf@oq=)i#8j)Ymkd+@T{9"
    "C(nq}%Ki`)HW>3|F++HhA(CjOt{s|BM06Yy+nTAVhxk-wBwY3eZ^xk(t&DW0U(mINQ-KrEio#)k==f#;O%1dfg$}X6+Ma>3Yv~@V"
    "apa-hgW=5Nf0XN(!1$EOrwZQ4?H=q?OVUhFHTS$zwTe$wzQ~KlAjI{`49lk%zjW`w+_QbIYrd`oh=#eA|6*L&*VH!i)~H)X3}n63"
    "_J|`%_=i{_R(p%y5Cvz8V0%TtRTrWV3r!>jrn6k=0LrCZ31o{7^vk$X*xuvmz{zsFt_X^Xrh83??k~AmhugISZ#vx#B-jnbYt?3h"
    "Eyx`jMp>WV`s3a(cy#%`Bp^vldJszFf6>_?{wmKcVi1DVKO^hDRoTmadkKN-g-Q*Am9*#@=S=S#+;xX7wFILQsO184dTwZgcU0Xf"
    "2Z3l>`@y@sjxc!C=j?K!;DK(BMxXQHQ2|FB(qgFPc!82b(8%^axA*ftKOkt;cHJ2f2(II!6+MoH^twzCedGGSNkFyRR|%o^=jevf"
    "_NSNj;1r6>aD-6L7atO*O=+*I#Ru-J-}cA8pVr^GVGxhuI;M~N#-FYoU$>8sOUTz<gg{r<VV3c_nXsknG}uer;lGY7uanEy0p?HV"
    "n6Kl^*Qw^~aPx7-`8ewQ>BRH->+AgUbqxB$Y3S=v^mR7+IwHMJN?!-2Kb@Oi$EUAT)SnJhUuUYXqt(X;>-En1_-%bWy1u?%uNT<I"
    "KkVZ<_VFqEdYgUx&|VL<kMG*YtL@|O_VI-K_{h=8uKtbt-N!NS>$3Mc^L^a>J`R8%*T9d{;K!Zt<7oJCLHw(8qKlGWhsKYq<KqPR"
    "agPkg$^Q)^P|hLab`x$u;scKU${$xI+U=d|5ozbj5~2QF^FfrF>rUE>9U|T%X5mjP7^99>SrP{^6n>V+Z**{#6TQj!3+&z?tqYGD"
    "9Dx#vF{K5zW5AvTMrmp_5|#l97TBftg0BC=e`eR&f=Djh+_EL0h@$tN&E0!}cCtBkFAz(%__wRF?KzwlrVuwr;#kkQavJ0vJ*3-1"
    "X1~K4G#2*{eLz_R4QGq1I~UuY4M}3o7D0D1Vs<(!JL%bMms!ez=k|QsGL)`eerHqL{4?pLeT0-B3Xmn8y+Dz(SP0|62yhnTXfT9a"
    "IxLWqbUD|zAIhr5qDXtK1zDi~`Jt+x!QmX)`qX9?PXmt3;?)c~?^{%bK}YSgZ=?219}&65Vne8C(O1T}we*Cx;An#`@TcSRK^V>{"
    "`v;xIK3<DBq48R13X0#Sa{3_4A%ek32Nn)zFosvz)_`I6>}{+?aj8LySDfAAFSbE4^khBzOSKk&OM|pHS6YC2gr!O6bIS)X8H2%Y"
    "8Iy4>Ei(ON(7|?IJn0y3@mi)L-<})mR6vkyYs`osHYJQaYC&42;^7|AQ!h4AebUw4BJ%Q1ga(5FcbZMq(%a5gFwjw*%NMIoTcPaZ"
    "9Sj;^vAzb!Yd4~<k3XL|7=iP!m!Hlhw76cp8?x9{EI*xL8*I)x9s6x2z4nlO=lqs)&PTDI&ZaL*=N2hv<8&?7Auhexg2Q!20WD{K"
    "H8LzWgD%)B27^&n3$93)|9bWi@1-OdM&7V!dV?c7lXj+rL~!IEueFb7U{4E2C9(%ida=i27TbhT0**xFQ*FVo-p#-%!46;)X!M}r"
    "<U2?kZyrJRjCX*bDf;-cMf#flV#3!?XQ#nRzMXs~ORNQoO*^alvat3(M!sV&?u_ezSM(lZ@Y+~z8+vDy2gGw>h=^j#t+t2OHHK^}"
    "KeA5=wHL+0*K~#+Imh&QOvUqx63nJ^lbxgIhx+ZqKTZ!RcobE+ho4!I{hrlq44`6Mt}#BQ#cOP9-Ue)&E%e29mf5(P7KgqusA;n3"
    "7Yyc;&K-nGoRVseqNS+WV&>;<No?B!WZ;7=uzuZQ{4;8k#q8(XEGW+i#$Ww7SU<$};k+QokPWzQp9WS;JaNho)wwu)h(uzsPe1j%"
    "cxIj8gly51d1t~2NpJ{Mz(kGU03@6wTe7I46S7&x10JDg<IsAYEsQlISD)hiDLP~GX;3(vvs?Ua7TmS%Tf3sIiirM-)6{?-1h~Tv"
    "MqM2YdR{zKLa7G^QqC`IYIU>Lg48GWU{S=?@7WAod0;BrQ1P^d90PqMsRS@mngxIwZ9M(a7Q2uQmL5CwfD;GS&M2O?dw9P+t6$q>"
    "dTeP!vbGiPfr>hSG`S1epm+bEuCKr*Q*mj(0c*@{3Q#pSFYYm&v}2AI9TyWw*PTRQS5tLnc972bHM!brZ9{^7p?4+Q#{ISr^>DT{"
    "XVPpeonn$n*<@|dkM_;ZZ0MWAu|aNjW*<+P%Pc!1=@naN04^t#zVQ_!@fCC4T4VeidbeU_v54E_E5=}LU6PGh)CcvgLm0O#3Jthg"
    "@_K>$@6>9ZwV)sXzpmN1@@KqLi*;y{cN{=}rYQAH-xQsl`_UAYER#sp;7Gc;L{XdJj7-w2snL1gf>~Tbuf3RhLs%h}Xs4ZG&+(X#"
    "EF@^#Lz1iU3a;j|;QT|odw4Cf&jp+k@{yuIS<WG4ld;@Nij8BcRYhg>w*IJvfL42B14GC8VGcvmMgAdbkZt3-a#+>b>B>id0MWM>"
    "i8jWT86UkOMGHGL7Ova{=%MOH6W5NzC>J*;Zx!j@HP)Xukmp`<s9=$njiIeAhISs?oa;k8JCVPh&ACan7CCD3+F|yiT}V7fg4<#c"
    "({eE+XNh}g4c94Zz55T90I)Psk&5M{(tr&#1_W0UPef3)w7ln>GKt0_XQj+G77HwCcpL5cu}D3mV*zo?#P&PNx<y&Yrn>w-loLf#"
    "JK&_eED3?mD81X2NGcYbsHeRByvxcJVP?Y2h)+1?q@pYd0lKPAZVL*<$m8kkv8+5A38B3x3nyfv(AX^Yo8mcTMqBGHEl7z4fg_8="
    "Gv2i%eOMa_B^KXIISjIeCsU3D#HM3Pw_?Hh1jamNYfn+u<Us)!iv{%)zz<TXAZCzT1t-H*NFL#(VEo)I7ARGI$EVzX1m!A)-#%{}"
    "%ApnG=N-jTt4VEE%*>J%g{v-`Lyn;?Tlc*q-A7WE4(o^N>0;`9`RXEkqkLtNXyugWQ&wO_qX7j4wSZn!mX~RBo<?M&l4=~;4&`5r"
    "go#pUBRE-B+%MC+We;N4lG99Cpa+j=hk0OtH={{K#xsE?D;}81Ir0=|mQKy{MhvpCJ#kL<7<cG%?g&wrm9)pwW@;UGZLxNiOG8TV"
    "Vy1op^$<i(@W4}VG{Zo2EGzeh(JDbQNE<46Dbo80pp2|P0y!fYkYZjSCzRCD$b}+k|0!E&KgDU!$l=mFb<`>MNQPAv1KIX|RXkOT"
    "5J=8?Ze~``%yAaVQLZ0eE*?|Y`>{~F-aqz^#$z`DslTgT8x%j}lx>eJ#TK=1T=ll`K*!}rO7EIECyG*P&nl=U=D9_HO~H2&=~!_v"
    "5H?i%^c)!TDI;oN1QZoaRBe*tkPctdYA2ImnP<kPukVrSvEP%&;}+ocl!Imvk2{{V@zAV}OoiDq(}71Zpsiinwcq)!tSo+@RYk^K"
    "!}mUd&Squ3vY4n@AvRG?t9#t`!xE~;tJU7;JaF$Lx^c8=wtp4CxmDlGXKvdqWA7^*asuCoP@&=p2=RN^fAcu9I#amTNo$9wph}g7"
    "xQ(JQoK1>kdT5@8Ma1ysiC7Oq`q|3Qbq2YovVEmnd(PjfykF;3=0_VU=F?!tW28zuh3L~??f$se@|-ezM{+SALtlRSR@3{*1c|Zf"
    "WX0g3zVutpIF%Li(t3~7U|WF++bvf6fQZJq#Td>;+&yyaY-b&3)Z&O%t3+g0tjeu)IxAv<O-1B8+X}R9p-tQHba>lCxt|x;$m+Hg"
    "O8G2c6ip0b+e2Dg+2Tx|DUqgbi~k(nwZ)bWDQ#uwu@`&MGA1hz-f64Q>y}(Y87M5fMv6piOZ<9g33CV}x@N=_U0VMm&`=x%4_q4A"
    "VdpEeUsH1{fV@e|8iQ#P8Q9&%JGK5MSu0u4A=2q%NYYJL17xulUmV31J(%Kn2jR`xoldBF#>i%myadyafu=hO#xRxT`UqcBNv=^_"
    "<HdbAL3>-vFRgrBz3T3RFP@69Uo96(kC7>~wiOjxyP1}BN3q6U^ae;~U42rcZIMQmuTai_LmE?=8f{8EkDuvTBaPowHbCfETeQ_;"
    "71zEZnZwk&K@mHBN`{s&o8CP+*$?e}Q}Zcpp{e<1EbJJOX^)prP@nYJmWJwWFeB;Ma5<y9x}L>!8)O$ghUY^I9ldFIq~kQeoHUds"
    "BuEL$$5OOatle$O%BO8|8De-;-E)Oj{%-46nZl278MSASo>RQJ($=gfBS)gIq1;}U9Z=cA4^!}3yQO=rHHh3|BS)BE=}wW#d@qmI"
    "J3O6waxJupZ(Td9W~m*D-P$^3t__uI^K{~Ubq{MS?JH}uCnWDP#51Zskj=|$O}p(4Oy^xZv~pLz)Mffx1*yG{nLbpVq1Yl+u-cl="
    "Wvp9dWZ+@y7p1kHQG3X~D~DGbu3<O(o3!zUV)qxDhDSx{a#}PX!5A_iYWt_QD>`xLkfEHSV7j1hR;c3Us%NtcN-s?1l!W<EUQ>J3"
    "JdvyP&1Suq9^1_No${`kx21(Pdv;d}@pD7!ieGHAqh#Zzy;4MEYv9E*QCV#*2~;Fa?@Fw6*me|8tu7fy(CErM+f0wGtm^jS8(>+3"
    "Z1;m~S=7Lkf1dn&#kZ9dUu-m~+G}Pp@Uwq$+CF__#}^Mwl=5FR@4;--nqNcPtFv**$k02YvjKu(zqR_l7|`u)&s^zkQ}Lp~4ZE&^"
    "I|$rjp^H2_Xgzt%b-mc2T_Sr!a&@w{Zj-7sZ8m2La^B+Gy6t(T7^|`J9o7y8X3xW?+93Fv9m}6CqHS|KDK{G#$IxuNO5ioKf3X1>"
    "#Xv0Ol<ZNK>C$UkeQO7=oQ9bkq_YOoRQBX<LwP!lId<i3Th5>@Ri};vv|SoQa#OHnZIgx5d;q3iY{#OKz?lJ)g5hgue9VuJQSvcW"
    "z6Q+ZW=%sqdhyylUu)=NBYiBVk3IFVvYIJP2I6axwY$cYz0VBKoYX^eQEPAGF0^}w`Zcvkn3&tOE4OP`Hfyttamh`quVvbfW|@%e"
    "P?HI1#CYu%s_~jVYPvlt#bY+>v=E)!=PhoZ2TRgIx#V2*iqEelBcYH}ECb0TRVRCeRAompr_@#;`tU@zoWqj`Hl&q4{=^wrai%}v"
    "2@h!Dfik=RhX?j>!4MBb!lYs;-yS%{1G2ETH`616#7jAImQkiRW3i1a!0_2k;o%QWG$rS;;u5bsZ9QG(jv{K8^WZ3&sjxW5_gZ8A"
    "UfXZ&bhDxl(#JfEr;ybjBI^pNui7Vp_>i{cocS&hSy71yOqhGJ&YS~=ONvaQTs#WF%;)6|BK6)O@13H(E{|5b#+CQuVmRU8X4o0U"
    "oi|@S1~rFi0neL{*n%3ye6Lm7L%MF$PA_l(6H>VLETNa>q_IE_T_qYV%r%0y8rEf$PTgXEHkRqX;@tA_(W~a4G-%uE_-ZpiOi0t_"
    ")K5yquaN`FoQz4f_$-{*?{M!cV;Fa6&v4lbhVdW&LBlxv#Am1Il6S6!Qu&+adqIS=yt_1`SiVx4S<I@r8rz+{(z=)U)py=)KH-Ib"
    "Ui^>$-50I=Q0KIe&a!Fw7@omY^bGP~U(ApiHb8>Owk0FM)-)-V!ObjB0RxoTy`Mpf%maqOm^RF(Hd`jB6EJ2MTt1QQz9Q=?^4sI-"
    "Y_@WG(wXMvhoL%5!TUp(3)B5X(K3P3Ok(LLsc|!9(hvPROsDMTV$<PK)nyvfD4KSNrsV`hUG~oCy^`(9Ne?3P+Wa9KgO-M+?5QMd"
    "!-7?tiUfkaT^&Gc8_JZeMW(-tS-to+C|q&EEo2elnk*$>G29w8x#sRl2W)eWp(FZ&y`1EJR+ifbYb?V5CntPpez~AY>9&!21$@Ya"
    "d)1lBsOfF^9JBpmbDL-kk}$L=Ml?-5gPN)II<t947UquMYyu{Mvu2^?WR2Z4oPlpHC?#c%F%Thre@t?ubNDcG3W#NxVFHV8@N!1J"
    "9riZNjlu1SAUJZ;5A~%efpQ0s1n8wq!4^yoW$+J6KE@yk2J@z#cAl+8Xn`4(RXPll&zfzRfNz@%2A)_jCvxhx=+~gd)G^yFh!#V;"
    "*l4#QZxh$<&^8z1uIycHP{8_9#if)>J(r@al*N7iNiMtD(tI+i?7I~V%|qV6BCet48vH{TxnaG37+Bo&;xd6+G#O2w0mY*@-Mni0"
    "^jm9Kk;P*6O==h_ewGC{P?98!j6Qj0Vfqovu*_3p2uNj(VmQ3zL`N?#Qb0+t7`8t*w&{5(e^}~QYN=m-0K)*n%bdCUzyHzqQ5E6d"
    "O?~%y?0n}14}W->hAD*iAA@{G{(O(QJT^6bisqQbuK-MVIy?QviME;CEJrbCabEdSn$Cim6XC8ohlr4=<?Md%$03grL&RhqW^L)r"
    "!)?nDG7<tZ^J*DPfE)yd;QnPVm*r?8nJ?@A@pBQmu0i$4Qq5wAv#Fm|zl{F{e{`al=)uY(Y$N+0&tP~&^ANTf&CX+giN!(>Uc{7V"
    "eTaOg5srY7D*0l{3+4+*d=*EA6OJC3oD+Bff_orD0g+Vjf}s5g9-1{a_b)9`DAM?ZxBz8F10B!srsa!Ebst8q8|MKj<SU1MYvH@t"
    "b4==7l2tIjSb+cjzqA0iUwBavp@l%JG(*9CljjUWJz|iIb=my{P)b;&BI0J63cw)dDbHIt7qA1A(ChI0j_|nz$H%Xo?TYd|qK+II"
    "3F~KkfB%s6L+TIxGxscZ1sspY-7AnRHo~QB3M}ImBMr2vM-@K6l$)Ag!!%f#TQegGHbf!}k*opB#cgWt_dFlA5eKP#!wHqA#vVZt"
    "Ha7C%zibk&=d;TFZz<xT6JKQtx|=x_vly2WMQ`}cfK5dMwZ}Yl&gqQVn~^)1F4TC{Mm(Fy^1BsS(r1tkUzouR=EqloX4HUf88cVs"
    "m^%g-a45T2MLg0g9f!pHNYP7BqkR@i4g?{08yi`i?d?Dt<0p%Y517r+J7~`_`?#0R833u(FidodF$fcJH@jP16=5-QcBW}6WZq3M"
    "q;dSsyRcag76EO>@fRiOVkVm<33B<_{_n!m7r^Tp{;KjLt9IkhDw>H&4U$+iygPo}8?PcEo;+Y-XIGmvZ=2+a(U7#{C(9AXaMB(N"
    "24(po6^J5T<^1D8-~scNM{Mao@{+00wTEwQcOcjZ<2%gr5T6J-z)IUEbj|LM!mDKf5qNT%ctIz;TwtQ7gp%DtZ`mOgCo98duHp(v"
    "4f=J|sT<f)%npV6k<S`X19=JQXhlH_-L?)1BNP0|Jaoh~;<Q9(u*vuP7;%4SAi&{vun8LwcsaV8<1-LCCC3;XP-R7k7%*!SY6`nB"
    "H8}<fA^;{skmpyhcKe($$P55Yf2}o$5o>AG2gxQk%fp}#+Jq?`OHBhl!Bh4G$<^vWO*KaMYcLskoVM<7`~{eYPHZ-2IqMZ<TV!wu"
    "NR*(e3Xm5=Nvxj;{baR8;UXN}z|QFPW-^}_ajTip12<X&fCoFlE{<|gv~MJ|>(|f=JT!lMbCB1seY%`j0qLP18xUA@5C<5DMWiI9"
    "n<qqA2A)7sPKT-fgcBupsob0M`iWp+DbOM29QhMr&RFKo1FdWO=6uU|R^c-8zU|RJXB~TkvyN+ZiShFK^$P?GBPH||ZF`DZ+YqX)"
    "xGHnyQM;o^=d}j;z52o`l8-Hmym*ngkrK6oZi=Isx<A{BgLdo|OPS00P57@F;8T8ZW(A0HHTb>U(2FTWJgyJh$MdF+RM-(SKGf~O"
    "fclRIbnrHR`;56ID8NKFb)}*Ne4nv^>Lw?F1F(#Fu;AoYPAr>LMIa?&9&}zm5PhIW{6^y`Cb%wMkETa6%9#Q!FKgaL+Dl+AyWF~d"
    "lyalk+Hf-$Ze}X*aZL~s*I_sXEI^JQ0O1e}IRfj422C3CTigKx^)YA~vEzBV)a{6-sHI@>9HQlC`5{{4B%19<uCUb<u^y9Q|Hy0J"
    "tQmbot)ferGnHcfG&5FsvHmE2OtVbH9@nD8$=HaviwCp(UhPRw*<xv+-M6{f?5J#cx;=tj-A}zCC)@bziQl(!9#cS&FR<nTv-9u&"
    "r_WBy<^>aD@#5*)1525ci()^V>625f#rg2S9xMMyrf9qUC}^J*yN9zfA41hmA5Qbcw^mzzJd6xd75k<DwADN5KknS!0X0;6J3pFl"
    "(Dmct2T_)5YEKS0w`a$XhZsOV%f~Q&Je!k6H1Uv`?eIAd+SqK8<^F6|wmecykw>v<c9zHu`Lnq1qQAuOA(Bfw4@Et6_D~<!jS3CX"
    "dNofo0=8;FZfvIRK2szlQ!&I@N{*|eFLyPkvqdDE?Z35>XWga`F8W=9=AHLOThkN<7;g#3mx@1TkYzoVP1!z`1HAcTmWF(dfL5-l"
    "Wbq~-X9w^tLXucJJrn#AQu7Ex6sD^QSl-#_4!6pOX1#|1;-A_P#qeGLEO5;fwJMrgL|@TuO4eU$?XHodhouHZ5<k+7FT#N^oE<|a"
    "z#nb5Ls+{mAFOr2>vZ5+HVu{68py5rcy~#+81o=NTn097_;9?3Id0o2cLI*AmgqrXO6#FDpX%M>i+9swr`V^{!|uzmndWa0x!K+G"
    "1jt=l0&DKH1p3kl7Ob}Zs2Lnb@k#Jy$NJTqQ+_)gftCe21=SW$X&(g4w%kPj^=~%O{fy`1Feg3{XFs(W>!MoQWwhTJ%HOA_HitTz"
    "AAmn*I7Dwygr=+}hckN4X<(}Q;qX*~Fspei?hznqjTg0|THF7NZ4LEE>z`ek=;l$gt;^<%2@2(a0n-;*zR=hgGW$YlABgP>z5POR"
    "AE@pN;eDaKFXZ=y0*|;!5GtKSVZ840y{))=fchbjF9YCOo&Risz7Hc|V4+hyb1QDARi_T~U+Z`@$%Ft378xGG7%H8sf8jn%?pzFl"
    "!B94)CMS^Z*PN9VbE=q}!RtI+&%3TSS%41{#spRSrJpq$7=(ypsAgj3<-{P~1PlE(yK3_UZh%s;)=)oP(zRW{*&w-Nohd`*SZDfH"
    ";ZJ@|kWjp<S{+PyM%DyrI3MJQh4aOR2+=%@pGjH7&KQO0u!WrZcvz!3JBQAf0{PV}L-B7hFDMV$QKjxNF+mPdCcwx|3O5yn9<ft_"
    "$GI^J>Ox?_LPO*D(=T)6@@J03b?g>Oos(TGmnJ?7zHrt^DBE8<V^qqrqyO$K^YAaiIN*u370>~{j<~c<iIj#bl~iR7s=j*)>w)4+"
    "ZCkAAAOFw4A;+gJT+K-<CTiUxUBXRME#LWHdg=$Y(XaYUNxQ`%x6_xd9%_4O@S)6yULPucX!}z9vk%_g@$8vrCq4V?*>%re#FPln"
    "@NZn`KfBrN9ehVxX5v%X4CMTf0yA?{bV;))SB0ZA%T`hO+|cQ+{0q-7U7JtY{G1hk((Gf>Kcure6j2@_H*}po|CupR+K99G-oFLl"
    "P&6fYkSUH7oYNJ_w;0=3bX$0;NBid9&sNT|o?Cef1n>(lGoJ@LmXwR)^kelRKr?MlAKQ{4^Ufir_CNmzpIUaQp&6n;N*0qPYEhSC"
    "$=TA%`$q|7iXGOse4bUH&?EZ()cC}6%a|Hww(GZsHqC2W<u#&>Ew2(Ro$~3w_E-wVIK`Al+1eDZKkv<2-fdSJUoJC`&bwUO+fRAW"
    "`}Cy0Oq-qEF+b&<erxXmasEB0(@=ugq!#KB6m1s*Tx}Z@!$6r~hNS{!Mpx|4hU|<u&^E&6S!pe|6;|dUz|qZ=7`I4I1_p4;w@B}w"
    "9&HiNM=1B?kyFd=9yiq-eE42F5@?qx7>h7X8ed@+M`D|0>omsjlq3pSSX|0oO*W!hhhm#n1hB-w5O@(KL@(usWtmwk!W(sO$HF<<"
    "^%HUbN7|&1LD@8h9$Mw3n->*59L|QtL2AKTAX->~3u7J;sKI3k+Rh_ZVWoQa<t)Ti*t#wucmB=4{mY^^>C_vHsVKp(%zm{1(OiHI"
    "j~{zMH^nbFYG1B{A5er560vl#G!!n4v%@qbIBEdEU>*G1)(5<C0UZy>;{rb}7{p8+TQ<E-;6&r4-VhX<2E8f_i6K-SUec-HFEnWw"
    "@EIS1sH-$nntc>=jS#C?2ZTo*)qkDi4`bwOqFipudd-<;9wdka(fF7XT17OlI9gOFBIGNL2Z*Od1tM#~TiKQf8feToHx-d$a}=RQ"
    "K-e)_x{*+l;W+rQmEQ<^GGCEB*6cv6U;=B*$VuZMqP!AxGGGSWM9MS|){Iz<WbTMxPD|s!cqef)$!*Uarbx_WhozCl4g+Ntx&6`&"
    ")O49LA|nDURmFy+{-ss~4XF9<$PcEX)q?RgFeUKqw&JmdknIqv8p0c5=nYZKcpF0KMBOp6TX-u%ppi-BFif%mFSjM)I={T^;cyS%"
    "d${4tBQNKC_-QcN%XlAVd>Qm*+QG-6Yfz+pVfQ{b<()6QIXQG2A&Lk?X2_}lJ<Gr64R7@Xy|S=bit_^?bNUnX{6L`}fHa1qqyB&B"
    "_G2*(<ymXNBb9^9oG}!B(jo=O{THwhCgw8C+9?)UujOmI;1;{Guo_B=wcv0}%nFJ!-X?cL-Z1#lD4o0O^x<2rT9_GdfLNdfc`|P}"
    "KG*G78ae7_1QRG>sCMfge3WU|F!QwBbm6H@Js|rN*a%ulT8aUD!G&PMB1h0*Uv5F%unQ5q08RBI6m+`_IJ~my8BSOqCxE{A#ixZ_"
    "4Uraz^;$3+b_c4;j<w*D4++vdcw~cIa3m(sf_7Wt*|J+E4Fh<JXp7(pgX<iA>S_!Ah4TW-NT+$wrMcpGgLR9rq)xtK++vRgw2n3b"
    "KYWl4U%?{Gb!4XzhQMNJ%M*Vh=mOcPDTrz1oA_c#`8vzMrVC~=MUe*+OnWTCJDO)ri(n3u>(-*U2q4^U8lEs2;z%4cl@XIz+y#5&"
    "@a*rfnqePx5)5j4b(d}x8+fzPDkTA&`Vhc6UCQy8S(IrX8{8&%%$9|6=>WAuROujV483EJJT*Ydpi~MGn;=Sij3<oQq`9pJ;!p5Y"
    "hcS_`QAiw%$Low*NFR&Hq85)q{#ZGR6dFvKR1+yGlgkLST_PgI%6CI>8Fl0P2N^Q>Q8<~q_hR#gSOu8Ey*zwCHxgwyOgkWzeblmp"
    "D9tk_pkjAfWMid79pHAfBpTroK?Zy)^8_2@G&7hK2%!>BYq1arU9<4;nN~tXt6*CbsFYFJAW=y4tG&Tjn9G5}aGEru7@HH{rhR0c"
    "5ng4I9TU1*z*yxbB`0s>20)gAUBHY&0G`oL4S-lC%*_(pD#EB`>(0D2v6xo$o9Z9S_$)4Hm`nZ;!b2Vp(LAJd3G5-emlz)sy@VS?"
    "z#FTMF%#E+Cq)7VW5<DR_%FKr)QRZtEs8XoASOH&p(Z8Kn-M}qmwFL57kZ1@)kUtdmN}(Pzcw}cA0x2{uNoF{wNY!|k<Dd5NI>9!"
    "2or{jYgjC^I4ifvFtLOE4xmS?W2M!0;1z0XuK?4tDLI!aYzCku!T)+`o?3*V{L!}E;QwZM`=tw5vr8L&#LO1<OTRA!qNf*ivninl"
    "3t{6aQkXGQQ{7Bbn^}h0|D|QYE9lzWnOg%(2yq`5gwC+L6ep)4V^Ksveilb05$FiHU-_B0XhIuZYzBI0LmT~<F}{XH-RBq(V4N`)"
    "2Z(?oxP5WI0zaJ!?JQC<g~^NyTO0D1nz6-i%TeT|#_({|fgvvQ5ZD}pT-x)$bkt@sHu^6GImC7*(IQkdi+sf-Fcq_tC8ufKfccz)"
    "yW3{qhBShq@)e)CNKtlwUag7YMbT<WTm|U_aAuV3X$HEX7g>uN0gW@=z=;ePhUKP3t=Sca%GhQ!NuwQzi&3MIM1qg0SahX6#d?cq"
    "fP@ATv@vv0AEHiUo0{X}`ONM`rc!7I#-^59{NYcceMtEs@Q3W5&2YEKvvGpJ?J&b-j}Ib{GWikmyt8LSf~HF!B1F@V&km2@sk^5&"
    "ATHNf2xBJzj5}-Gim8r|w+X4qBzGW-%~W%cXMm@Ta#kB!K>nQr1iInGWpuXlw0Zsk)Yqr1NB`;ny^pRxntM0vHvcdGNuCT18e+g!"
    ">}JK_sYvv}J)Rrls1n^~p%e(swfh*u4ImH5hy?0<lmfn4<rO2)JY_o(ZgAWkg6s`>A|qP`_c;I$^xj4qj!%(8GQVfK1ehx=9S)Jd"
    "L(w6d#erlLJR3fl@;TSXDH5%7I9DSG$JAL~w5XGGXfQ>ZIy1})1Dzfr!5!sKXGuQ(EKZ?-%+a{{+x+9rK9B+$q)>>4DjE(L+A(Lz"
    "jY8QRf=6T+%*`UQX3dbfy7N=b;hB&`Z@}xM@aUP5xD<U67!|gLP?Ho}(!?o6goDVhXmSvpQb`_O^3)SaStFheqOsczkNC*$W=uqd"
    "jIx<f6-|=W?9w2=BnlHa7;^{7D)tg;w8>J4;OdO!lg*)MD=wtj4@sw%b7C_<sd?6K;W$lQM&y>c({CbI2TaBI#BML<D>`O@L+gy{"
    "gYLS?l8F$}4x=hVfp)~pBkHvw#u-V2ZM1t<c5o*0>L>*WGQugo9sw>%8xO``y7U3C;{5=y*|n{j$7mz)g~s3904}XTQKwv^Ohq!%"
    "(kOWYGUh23TV^~s&3euOM;(BUaf3k=XB@zDZ>?@D&VvBdnD1M*IVoCS=u%@TgW3Rc6@|ed&MiLqEzM(w`ut4JXY=@=GJ@v`BQ>$c"
    "q-;7nPXJ~G<X!!i5%Z4ofP1vYwrEU$%0;1EcZ?HvbdSRb!#&3g9Zky5vvj_)L=mw=W@mgxZED;n6zkE(>bt}cB3^9I(`rrZgtmBL"
    ";4}u(`vfw41024A4?h7B-$02^0L3@3;uCQ34aE2f(D(*!d;>bZfgW!F$ZufC8!+-4Nb(b4@(Dco2}n77Q+WW(aCrBPv@vb+wa4aB"
    "5MhAmS-(I`OEHP#UC0G@`XPbt;izg6qN3?yW7B_yEVh@w5b;agFVR1n;oT&k&GT-mceA~l@ZFs6rhPW^yUE|p|1yP_S$vqtdYB85"
    "C_Man;Lvj=%0!s=%P1>02Ir&#>ps+`#T-_mT<ODzdEh+L(SZz_f$paKC+h{(1KZ8xsDLJ^Gen>}s--O<&yRB3TKXUR#u9x}iw!?Z"
    "_XVi+(rTr?i{m6zo#Th9MBh@ORhuqHWI_`;4_T5#3P8JQVy(<^wg_5jX_8zmn1SZa^7ceO?7#56oChE`xz-uur&B4tC>Ucq6WT5("
    "?&-k`>BUM7Scdb1!imFaLean(tdWOJzCkO!EJxGiieXdHMtdNPnZw9H>+vjr#qv4_8mVZl;X9%^xk~J8Dsw3&OvmPG4s%&?)r2WF"
    "ZkrX_3sZ?(nG%=r7PSZMc|8={Y)?op$HTJL7aG7J7Z+gKRX<#p4)M_2+x<p<Haw)gjG&e5zqQ*>gKmZ24rD8x7m0W+5*pwLK%NF6"
    "L;V0ztNHAlPYE%_^+15V`}g*=-Bxg(wSKmQ8_ew$4ybR+rU=Nwshbib6L4_&NpVdTp!5nd3Ml_6^H~@|RfZ!}(|D3A$B@|2Jf<jw"
    "CD)&2vy(|rm^;*bs)rIzVjue99$}gDPsQRG9>Ltic$Q85Hs@0xG1aB{^Rh%{r~#J;8ILwl4~qZ8Z+y%UI5Zv{-BHGv<#N<qT}VMe"
    "_0afNMf!%uQ1vkWv<O@8a|IiN<^)2Cw}-~lBb>L}2J52W^%WlO5r*2=1tz7cAmz||^2US!(uy?!^NHTIq06N}wmD{=vnD_*@;41V"
    "G@vB}#9h@h>BuB?%GgKE!|2@dbT75TTFNaiw5PmrmG6g}4R>2B2IBM}yKusyJqq!G<d{~->zbkoh5gE9ss%YM)9f#?8Ri_$BGmr5"
    "J@w>>Y)`47&!?UiBvEk<C$x_6%@K>n-0H&Vtibn)JFdWPLM~nGG>`hu6OF#e|JUE${R|tS*!_?vBy>Wa&{YnyPKt>8-n`a(WwS7;"
    "dw4Y?rmF9V_0N#1NPp|K7JF2}mEGRx;AZyCy&{2v*CIaa_%mwy6H6Tt*2`bwu79Jk*BgS}sl58F&^CqF8vIw}4!=`=+YTpFd<AFR"
    "Olt%XL;TzFCA3RwAHLx=vI!^t9YtL=06|VMeY%X;^|;o!+cJ8>K)lxHLOcJs@qX^XaXWtQ%<oP5-mjlq_vbSHmpgj->y`ew>c1+0"
    "k80pi82}ZWAJv0q_f<W-DhbGyNg9m*D69Qz;CakGk1^;m5xs_^$DDMHOeH((vN$K=q%>Y(WjhQp(ym%(RH=gVgTuf;$OEL?95B}~"
    "j>|^#mz|0&CpQq%!3>tkma_t<WF{gu4X?~p5b|rpxZ;^eSci$6%win1G{c3r6@VSn6Xw1tZvRMr`=-VHB+UJ!()}daWiDPdYoXi!"
    "GnuaeSv<jBMY?(i5Hkz5562*Ao(&jj<UL1jPB)7(pdIl`e}8E(1+|-)w?EEazuldNEX|>(kvEy^w|Qb-q<(idD`b0D{yr$R!%Z-?"
    "_m3yrJ1iu1`Y-eO!*trUxhoV>zq_L%{@6ErZk1OO(mi`V!H$R=N<0WeQO)J%kM$Iz1Hmm;dH#^2+CXA$&zPDcwt>>1dLsF6{_Rg@"
    "?l))mC!6;-&-W(-_$N2`Cu{g8pZF)!_$LSXCp-B!Z~2qa{FCean+5%oA05eAwQ~4u&+HAwd%Y>xTcoYbJ#vhD+DC%|kH~oW6g_+A"
    "A&@BcAJ4RV#@JdU-SyPprh50HMFUc?{CK)vyR~|bU&BpnX{QgzvK|*t`Iy{G&`ge=Zt@%kT6be%?gVJ??i>v~{iKEePLW&L=W0;*"
    "6|MJ-?%c=LF!?Hu>+Xm<fqM@EFVz0(G5C5Cemo5Cv#&?u$5Aod7wt*+%6q&XAGgTIS@LnAd>kvUyXEU(`gJ>X&w<B9^>JK%!b3bU"
    "77Wbq@fdpaV15W&5gVY{Wf=#vic3M7eyJ0n%LBqcDHCxqCn$cY-FUS%${};nlsSCJ;n4&~(UjGS((KaQ^a|VT8jztIHO{;g3x**o"
    "eyfM2=tB7ZLd)_i|H;A#DjE}P<hPBc*KX~<Vut27^!p6_SMy%L&HXE^AN6TlRa?rm0>9c*sFzo3fjM1m%D8=+rBAG><b21U5aUSo"
    "<&Uzr8Nn_J(z&|l3-GKe8^Te({zxP&-+hF8QN3B3y*(nlc>I8J%Xa=M<VOZKo42faHf?T<0hn6#Kc4<kuRaaX;C&)w4(B8TW~%;s"
    "zy0?a-<yFn9k(nx%4WOtX92JEm<Kgzz_iG};zSuNS7QJ&SMy_*Qh(OUT2qU_>T8joH8lr}UmZ(^=>L`2kpcTupM+{CzCyo!+M4!s"
    "+lwFO?8tU+qxQ)$^4_N3@*MYFI=(EJ!|(KGr||Gr28iMIIlbJ4#z&fKlc87!Y~m?v45<&raQa2i#9w!70vfwNW%Zdn=F=}CCDA=-"
    "*W`%p--RGdT<V1c@baFr=uPsMSzr!ogP2U*It$d_R1a}O{#Fs6>AZ1;uwgMRg>OFf+ac1wn{erI+ju>&)9op%pLW|LIv5Wei$4F$"
    "w1ek!AxyE&fW*XpC|9wKeIw&9{BB^nxkW74uELD{T71o4>ZyJ$Lhi2|V-S>y$gN*X$@t4Fh5F<Hv>~<)m5pjCRU=*&p-6mJ<9s3*"
    "6Vn_1B1Tiw@rGD*UB__(P3pwpA37%!Krz}f2~Z-@I%4{D9X<(ivr~(Wy^Ca%4Y-Ssn#0s@SG0`;IE^=h=ZJ(`3r7=wnAgtjdZX)d"
    "DZTraflNPr&lqTD`X)1Q*D9A|bj^Xe(Ej#4F7N3I$^vHPSB#7kWjjmT_m_e_=!^`T&5yzKBn}6AAN4sKh8URs$oF&@aa8QL*}m5w"
    "{?fczd;jQ;m->Z9{CD_4h^}2cK(m$a5$5+abUk$sFg1GI?et5%N9pvBGb;D=?S^FkT^=k7*cMGM5Onc}MKhVY<e2#JJLkNo{nX0o"
    "4-Ln5ocmnzrQJ_|YbI6;QNXXK7Q*uWvVaImS2&rH!%XVAy`kCkX3gO_6s7J!jZt|DdjJ9DElNRV?iRte&V=N@nVk#-lY}2*Kg)x7"
    "nV-w@n=k$-F8SFX9>>c(O_t<2cu&Q9IKBGA_Rn-l76a8M=#O--!L$1<HaisQx$rAC3t1MW9<io!Sy{d923Ti(SftqEV7-UTDL5m1"
    "DON}uknnQ9?GO{N-&HE(kuJ3?3=0@C?&o<UG?z``<#y?>-B!7TY=zBHTn4lgMKl7r!1vjeL0GR*A<B-o*;jsq%%VPR*|pH6K3`!="
    "8xr>;d$vc;?T;*s*q3^?&qo$+w~QsIx9s1AV43Rwk>l8=-|gmeGOqlHJ*g={bj|yP<MI%nOCzJpjq*zXEq*%1bY=bg@PXSL8jcXy"
    "%N5;y#_DH5&y8%x6pMdATM+jJpT+X?yv5va)Z*O2;v@4dj;FDyv-Ly1ZO+B=Y194UZMyYxZ&CSagp4Ke250P+52HLJYRAs%&k3-f"
    "ONjk)n*u`XOx#Wz$$k387pL+Ue=Y-v8ds9}9CQ9lG_}*M>uj;06Te-oCw?JJ?0^2P3h~QpK3wR-pI*-O;b~uP_u+#d4*BJs;HvZQ"
    "`0dMy(c5z`KQe5)x=zI#z?D9JF$?VP(wRe;sw8%309W&<OZ)P5QyQE<JYZ0F5UUiDezG)Td*@Xy248PD9B-5%F>C{RDv#|aKjfP?"
    "@{>>U%`*uYgZzJ=T$FE)%1`dfH>V}cXDYurFyGvmZ_dm&m*$&e^Ub~a<m7yFb$)VqKDj;LoS)xZpihp_H+SfpQ}oF-`sN`0<R*P{"
    "mOi;m-yEl(+^0`Y)Hhe^n?v=RTlLAg`sQMNa<sm=TfaG7pIon>9I#Jr*f(eFn@je|F^jm~o_qGmN&C%J+agR~fti&sEd**|u)cx-"
    "E>spHnX>}+6+m1FbttCR&z|KO=27M}0UnXpKqR>l6hvjsXX|02wap~>0TT1bf29C7Nk~S4;e^+~0^e)Bx335*Sm<&^pAUIk7tfWX"
    "+@S?w@HNhXxl%qQ1}P_v8Ep{aQYM3wa!=(uSL^vMhTU$W`8y9g3+{q#{onqFBl6x9!g$otdBZ&+Wo?#4`n5v8*6G)3{aUjhEB9;t"
    "{#eCdYx!$Mf354U)%~@`zgGHdy??FxUu*vd1@NE)9@M~#CitKXUi86>N_f!<9~8rbZg^1-A2h^^l6cV*<?qoJ4+`T&XM9i_FPh^;"
    "dA#V47ZviNMP3w%q4OMF@}f>&G|FF5D(z2H%NOl($Md3NKB$=wn&v^-yy%+`D(6M(JSd(Q-SeV;K4_o^CG<fLJ*c7=ZS+AQJ?Nwt"
    "we&$VJt(Ia{q&%sUbNH)MfIYqUewi##(Gg&FM8`ib-ie>4+`vq4tr5!FPiK@nZ4+<7nSy))m{|a2i^9f-d;4^2POBQ=U!CZi?(}F"
    "crQBdMeV(4z6a$;UPsz9UANL#J3^58C*VrUz5hiQ4(F49pb;OG;)`B<QH>AU@kK#?(2*}{k|NBEEE(C+h}J)89^WoJPbSVs-vXQu"
    "gEiZ_3k$?Cs2**+zC|c$#BdYx)M6+)QZ-Y==+RFim<Gpq+B4?U14;uet2uli>qwz3lrHAh+ZbOJDj6xgg^UK`TL@eWY~-lh3~`C`"
    "hI}53Ijf8xQvua?pmB+|X2g8}g&Cb60k@gYr-yt8F_a?U2FRRA1b~@kx`7-MwrNc);iq32-#@!>xdE?bI01xxW&=o>jkVhaElZmm"
    "#q8_M00GRkG+H!3XG|M~TE+^1M20Eaj5f|p2i@Vjru`LyenaY2ZHn4{+upR`Z@dBs-HeP6Pk$1%LLSU-B!o|Vgov8p!4%4ku`vD!"
    "y`Yc`b^j5x;R)sN1bBGDKHOjsPl$*&aKsZ%;t4YGgr0Z<Qrs{VPw<K-q{S2H;)cI?U7jCD=+`~^ahmS#O1)@wp4aVqD!q`Lu^$)h"
    "*KzxC=YE{LAJ^~KA^f_Dzs}>=rTlR;f85U>r*vDQ#%}{&h|Zz51DQ|7g40CNU`9&zWNj-0AXqeB`qLZ3Xr1APtafZAV>;}hxRW;%"
    "_rVRJ?WPbrnOOkgsL(iG+jEWn^a!w<_(2GU%*0fuGy3OQFr8Cu?o!VDtQN(`4rm{w8cgJ*iY26l07yjY`r*Jn<kpTN#$X$G@NI^J"
    "qzf^kRSbnC8dh8$If*)a)>gK)$67?7kT0+aCF71^XoXG#28+R0FiR&sQ~ten9x{0~qBzY`6ksVc$RH+)sr2wR`k8_>RBQWwwjkQc"
    ";ViUG9yw&T*a3|7XsNLDm^mS5ruJUO$|v(@m2!L7{$j|-jD(1tMO%So1U^OV3w#hG6WDcD4NTmdAUXKO%*e%)>4%F<T6zp`D@w66"
    "d@9Z9%ECgE3mKDP7(pa-%0ua!?5pU03hq0UZ^vpGeT7-ehElb7(O5Zy^I!(#hHan1V1@=E()+N*hmr!_9?*bEf$X#Ow$h>q3S)Q{"
    "5D<AG+a{$I%GBqvU%I1%!un8Jz&x5~4HDfUaLnL3q8Mof4b+9&?exqfWu-?C%Cxk78z6X%imYu)ppps1!%4_sk(NOx(+d@c;^4u8"
    ">Em&2r}0px!q{FLlZrLRX-u=4B_!2w*ctP+F!fhbQXn4=7C^~ca`kF2Z$AKOVpCBGzpOuAFjJ4EF*T7dh^dc!!Y!eNlMw8aS>DV!"
    "VfratU5d-d+Q4W|Fx)#;LMS3{$O+@&WsUtv5Jf){*etUH<4Qr(ny0cPf<q*=w_Q#6H7@c~>CLe5l@7r8*ObsW&`%9va!6>b7=r{k"
    "8>g~~U>PXP!v&Cm8(=ckR-wy|*W0dT)GHG`tWTx0GlI~?!8pCXOZ77@9kfTDL)lnVma7x^Bwe6vKBHW3d(O!U7b|aLCy@7Jf;z(l"
    "@IvHeQ$&#eWQ!h{r(D)BZv;>yQa>5A9rw?(7!N(V$>s0G&Bp`QOsF&5-Ml^cG^rMW=DpmTp8(mSie#p5&d`TxJkWb-obU_wGV9r9"
    "jr;5zF%Qk;5RCyaIgPXJJGTv|#p9-<J}n-EK^u8l?zfD!a9>~?I!fDf>kW4*=1#1jxclI-q5L;9<{1*ql;3NLW7DQS#tf9D=4w9U"
    "1dLp3%5$~^&fUi_-?7a&Gc(}eJo136%u_Cs*i*gUagsl<e#pIYK4t4uZj|VUmwo6Lm7{rp9$aZ-^S|%6EO`ys-dy??V}LXyod2@5"
    "p)$&j>BYUj*pC!YHii{G37MvMK1<_5hMtl}^bC2H#u|IQiwRVSO)1uLi@C*lrZwX6pXB4bf~PI+_Z$i|20fwDEXr}5QfVeW2?1uz"
    "`|U$+Sm0f9SimXg^(*)i=1{yB^uU8TBQ%)8P^@(MJmyU?DLBrdvE6q;={Mv?VtixFr!23O@qD|LwfAv#(Y{;b?#<18bQPXnPo5y<"
    "=MLTun~eAjuDv=J&|Z8M_geAx4UvLg8U{OxG9bZJ@@xocN}mP(qj$A_$AGmia@E2<%AruzUdBAkdflBVMP>?i{h0^(-#`ppq92=+"
    "^*qbFE5wn-u`L__l8^krUf{DvCrdu{ru0x=bJ(~T7(64%ukR7?Oezdv6PrtA+owGHHu%`ooZC2Oq)qpIZBQ)J)UqCXN?F!h?D5_2"
    "zQbi%-@C!nv=$J)eeJN9*#>9ORzEf#o|WixY2EFjq4@!Ac)4R9A}zeiC1EXSA4{Bv8t(Xv@J@Gp@}**_@$`));oIeYXHuYNpf`b<"
    "7GLDEk9zPoclTfSS@2uh-{9`=&!P<t6Bf}sGl~wvJezA6$J~8x)qbiC=8Aoq%*J`+_!<7)%aewQ<#fXE0OYZB{a*?*V7!jO=2c&7"
    "7&Vr{6&P<^GOU=8%;bj!nc<c)A%SjXl(9XvXisCCqWT&At1Ls$zWr|`uwnf|S^d~Jm1=1{Ws^@Blc_){O2f6r)1Q85kA-~5q>LIH"
    "*U`dzXXaZ$*ze5zFM99jVR&M?4jQUxG1vG>15ku6g@wQvXg7x3$Uy%EuIkLeQXqFRXFx&jLuO&2U6Hw0iUncIOpjB{!zeQmOF`Bp"
    "l`S4ov<FXMKNf~4GoQ{W+nm!*3+24GndqNoqeHz5@)c7Xl*T?=*daCM#xWH3V`;HzlebvCr;PW)II>BHFo-a<i|WDO3S=r~iYeU;"
    "Mq74i;~|^$M#m2(?1KLVT@A~y^KO%#Vf10Xm;(I{9R!O7PxG-sF%;!(W!l?K=F!-o4P%y@f~zpIWYXrjlkA_ETiWnV-q<(?3*-mQ"
    "A?~<ZBV3-nJ?4RPjx!?KV~yCRJ!NaN7<d;L0VeJ#2#4xzNI!a4dfH!l<FiZO1==RQ0R58}&GwdU4CGyi6S=f5&z^;R%QO{djdJiA"
    "^W@R_b?V2hxASq)<`3hY_>cJ?nN^cz8z<e1p@|YdfktS_F5RB8ou}dz(0wt|8}Sk1QHUZdz5$~oGkBD_F3*9CB>o1qhIkrfQTDmW"
    "13CX?#n`xZ<ZmqVd)bCq1H{ImOk1Ge<yo)#lJ8pUS(G_H3*S}S^Dgys`7_RFFGH>%j|HA3$|?Fpd|<w-S|$mNp(d=6>M@6mHw{BM"
    "`FTy4L&mGenZ+}uLbu>$w5k2J!CY0G%SxhzvyAIlVW8*SR!e1&ml77`<ZFQ(LRzDmFP$LGkmlsn?|83ap`#7IeR@i#Xfxs*^m6y~"
    "Q~qp8&$Ae(ClY$gXkQ|c5a}F=obvK)XV?qM-xP9PE%=tq(Ba^*S?#mScojI8mBy`SQmz7eP}%s*Qi3F`1%rvBp0W_%#Y8a`c$wun"
    "*Y<6LJJincF3NIDU^JDK2r{#Bu-*G$rLJRgP9S$F&DGks%^uNDg`P)!;+_s3RV(zji<uvw_h4$WiaWx7>pQa~>=-97IF$D)jLY69"
    "?!W4D-*0TVCo(r0@HmvaDiYvPHm;4|&i0TA8K4#M$Mi0?XAUbE+4ZirLoTh<KXCjF_iKI^T>qGQs6vmSwQg6=ukdju->6Iw=wabO"
    "4@xA_V%>r5Qa{jFEJc)`C@&_J*e*}jL3x|c_8oLJaCWF4%nx&V@Li;zQPb@Qs&#%Z&IPRzFh_dtWS@*|%QhI><odErxzED>Ky13#"
    "7xuGnnfHjq`Wf>-A%}B)`7Y9%>e)YJY_2In4pX+Th=C@0rhb4)%z!Ht{qGezhXxHjW%~*nBlRk$9P+>Fo7yzLOSVKk(q_524ywT#"
    "Kt0c?58FzEp;;k6*`~5gW5Z-3faUt1mO+zEi9&L`E7RJ7_L<fcv?(cUGp9WLUfckLU^vf4K9Jew-u+v_ov|>B!o)Zk#uR%K=TrlN"
    "*vsR2?<jt!ZrtNIe;dL_(WZ0Cp~GniLq!8mYc%#SOHFFG4Zmx$zTPtKYnAOs=<6DQH=1*l8G5-P4A@}I)<zow>!EvRB-RE!v)U)v"
    "BpCS>dK;CYw<$_Ek=<s{Dr^Gk6FMBOZ_7{rDXanwARJl+n&o=QjP2VDiz}0$%BmmTt%l8Dy_rD=nuW-e<%8eFRBR2pSq3F-7E$w-"
    "QQx2TDdw{?2?g#KeQ}&70}yN7px32iRBN<t=35?|pNTRPR~SEJpo0c|a%Wgxd~avqUd$(BjW){;mg#H7wV)SQGr)FcRMl272GN-D"
    "w9ZUAhP*yy)+1>vBVU6KI|E`Pgd3BRHR#)!>bN0qJ<}mK=;u3W0J{B7S~7>5Xk$FTYu$|oy7r6RRXf)Ui3K|o@gQtlW2z6F<BW9L"
    "Agic-rs0|O#t+p#!vO&2NCQZ+C-MaJ!*$Qsl--bc(c8cru0B(~ePaB4)>2U!vW(@Y-gtf^&A@g;3wtx~I#cko-mK}9{A!}SZktKo"
    "Xtdf$8|Jf@8NIhbS3|S@X=7s}e}LYGu7s!F`f1M?$PbgzXXD;yIjfEJ!@UL>m2pTK^hizLHJV2)QN4IF#+lW|<}Ha2XODey*b)GZ"
    "e3z{e!I0$J1S=kvuy2_lOooZy-2sOch$6x@RA1L^UsOLFd{{SPwG@@nX0SZ|sL!fzjv}c9!%$Ws9-p!t5{49=gTM<b^H&0(k!4^>"
    "RAxATp0j|aP&R{Ayy?A0pA0_F{<&TidR?w>h0c~yn=4R4T;B@)q1R&_$wLr6)9J8bPjOA#a&$(6E>3&UQndM=1<iNS3EI@V7dmMS"
    "c1-ao*hBkJfcfGuj)wb-*SCDjfQ67p;jSbemB<5g(4qQC<cA~nSJz&!`&t+M8=Z@%K_}To8xv!`w5st#PuNBCDNra4*eGTdICBUd"
    "HG<x{WRJ_!D9`jNS;)pIc?LXCYXm+o8fKYmYI=h%xya-_Zv%h~?{~nGli!kNx@c)HAAg1MpYfh6un`2}oHFW3Z}@gEqYY?yk$<YZ"
    "oo2kA?ZH=}&*!@u<xFJ3X;beq+M}F_`+H+zUjVbo_bT)@Ow&-Ie^49bxoFHoZ87-84=Z#&dKU3=o03ET#3Z?Q>=+wDm^GJy@3%n4"
    "ZZ1pXyVz$<w>|cq$|c}X6~JsC17T8<?RV6V=e^MRcpH>CKZA3kJIJ`twjJ#O()KdWKDLL>urbGS$G&FTE!dQa0jr1|-IQ$)YsWiL"
    "1wf5+TLEli@{ER<SIkw64EF@X^KQtzkhKx`%{B;YMLuJ(`JF%Go=A{+Ws>!-d*XBex%ZQ9o2vU}b1;8}oJq%l3i-|3jQo`MZ8IW#"
    "S8Y2$_!YKnofn;s1I#msF_e3kq>pQ5xGv5iV`^nR3q&DvgIvdlN>KW!x1M*Lo&zy?%FQvAyyq5wZ@Oh*FnP~y2sgX6cG=TOo%I^-"
    "OLW$8IT)CC|1_i%Kv?2R9YTc2t&qVOy0|KIF54pxIlsj+NJbf9W=I>j*QkH^BoP?wNuR0T==*82Vhjw&OB!YvU8TE6U_;JxK?*AB"
    "+@KpFShq4nZn@t`AE}DF4^h0eA{`WyaMuf*trZaCt#bIco$_+LY^?y7GLI(SMgO^4k)%qxpxJI2K>c*}JX$ZvtAyC94P^=Vjd~f*"
    "0#!P$;SM`Uge|9@$`HBCaVcOtb$ak^8aonvOWuHuMsx_94#Rz^&60i(DVI{{_o|ZFn+#b!Z+-CuOw=Vx7E*b7f^**^u*X&DFi}tW"
    "igFkGfgV8p!yd<w8!StXBGy<wh)BORsJ{hPSbl^zoN$4h#x%SIPDb*<dVQ^4AFPjW*5kAF`f|NKUa#-h$0zLd6?=WiUf;6E=j`=G"
    "`}n9mzH6^fTVsNz`WGL#k8j-LGxz$^!6~E37M5e2m2@@#^vV19>b*XEk8j`W^Y`%u<h$szh&h+7bIU<PQ3=VGnYRe;M_DP1<e`K!"
    "OGWxQd5+4cwZj4o1Wr6^(6ghc-}s7e)J4T&RFX2JsOx{G-$NEWLREM8T>`2>S5!#r^gacEfD8zr^<0wUJL$3jX@<eWVX$Bx)>ZFg"
    "h+0peCIZ`IMPg*~#C|m_zpv`$x52hJmGv7*APDyQr8a^{u3xEc=;+@-Lkj2EsFY=xkVY+TQg2Y>`ZLfcCH2<Y`$u;4&u_D^ky-H|"
    "rQ2cr#0Enw!9domIvVAdDk*PPi5*mLt31z4;D4unX%1DiU&i~#e40T6wbb<lq-f|DV0)H+3E<|hG)zO!jDUAqj<4hxUjL(Opg`IT"
    "4V17X4TqQ`?;ty<$+`xHS-(I%rhNA}Yhs`#aKs<PI_sr?{mlG6qhAO<)hCpGJ1D!}5forK88v{)NrmX7)>0v6sCrZ+8vlc|W7(rK"
    "Q*)g^=KBklr0U}U^lh3q0IbxEe^h-O)Or34$ffGz>`;h5sP&uAgoylW37z3Dl~6;}TY)mm{)=^x%QHLiM*x|BsofgMR{<Ub^I4Lt"
    ";Q)%B`};?F*3^5$^yc@EqL;4ze1e(wM(NKkDZWecohoWdHHmPej$g(zi4cZ~6E{u~XlC&PCN%SBhW?nzLDIj}GR7}!I70oGI?8B9"
    "(6smtP<%~)U<WfIR>PTQD@V2_M#ePUEKBD}n?ea4>68xh;wM|%vRQms<kSXudbZbw+2fZw-RYdC4mVoaP@AK;G*s)2-B<d(^7^1-"
    "gknEDcX);2Nh6US5r8QsA#<qIM15sXcF8srZ)%6nwd$`g<arCkNSUZi%%CVm5rU>zge54tw#@JouQ&uVud$3DzH(d}>5NttV_fCr"
    "o@o_{HkoCjBCs*THgKFu=&WaJ%nAJ^D^eiQ@2x_lQCjHUp7yx5@H*e&X(zKFM0A<_8l2QvMsih(_jr~f3a`CI*ItMv`d&Qi<?LxD"
    "S@yMn&v?-okUCR+j<`a0UMD%vV?OoeUK`=E)$Tm#3QWIgURPDWW6VKIg=HsWaw_Lx*z?XBa`-*`Qmt+d6P^O7*9Yc0{g}#dxpG)6"
    "PM@KO*=p~x;sJjoToQi2g4feD6%l<JVgSfgC9|8<V=GKvsRR`Cv}xC5$M&)P;f@i%p<Tc2X!eRWG0yHLPX<F>>ADAa8IXviEGorK"
    "zswpVNNByL;*2Zt60HA14b&%L)?n;QiPlQMP`tk1KFbQ10Kz5+{U^L5!%U_6miuiFcpM|dBZP?exdWbvba}Vj0|Hyu3<xZ;?Fc>&"
    "fr+MWwefOuGjk>+j?nE&Na*q$bPhSCIdCc4NOs6VCM-bZ8jw(qQ&4!o>{L&;2W9F3U8x=}6P_&v^;(PNtY0n`%7)XP_BG7Rh#u~6"
    "+e*$}uB(Q8<3U?X*>-Zkj@5n#&Cu*kUwXnI<Z9v>VJ>7jXp%Hq@&m;ptVR${&_VOPR3P0lK|ra52r_9rV17B$d%;|{loe<LI;l*G"
    ")1j6K$}Sisvj63^BHQArpOM;atsXH8)>51Tqmwnm1!XD6BH#{+p^%otB^e)qusnn=7mUxe;J2L1ZJ(cK%YNDyhX!Wc=m`5`j0x2P"
    "azRL9MlgOQRIv1~f+uEVY~FJ7z<cE~QAV_x9KZ5vY=;9fHpKFH5GCe>@Dake3F{=(yK~Oj277Scc~~QIQ^p!$y|{L52V|D6I7@p6"
    "FgvC3WBmyCo@l=v!iz9cQ4eUEQeFbib<<zw)vsGol&iz_m=17xYC!Z;VlR8SEr$t;W|}e+HHQWw=$Gi-tb(@;7?$(Bb@|~AXrPzt"
    "pL`N~+3PR7FV_oG%TVVL)+V0T)PDM&%aFmBGKkH9HX`kS&qD<quxlS-4mF<XP-#T*j`D>~lc)K*kOoTdPhZC@IH~XZzJ5w_*s|>h"
    "g@`)iE=<e^nG>!<Nsu9AhohQN^)uQHWWLJ*Me=75XMytNK<Y<_F;$NxK^T)gtG?imOnpR!%Qzz|5JHuy&V;&)aTqF~tWwj$L7X8K"
    "DpX~Rv`_($RlWKj@je7Fph|NxiUOa3281fmX}sCXRFbd_vb06`$_i*QLnKtVKS>^iDM)f{wDD)Cf~AQGK@4Of^Ln*Y`~sS&_Vl<("
    "G-*ktuQE+tkjZI+**Esl?Z^9NESM4|VZDPYOFaV<!t^MC4dJ?ImO0yMxVh%mt8c`dse<Z3#me_Yy|=r1GnrCUrnz0_oOz!|?4Gf&"
    "naAs4u1;Z=uzoaVxSYz2pIfNx2*+SDmeXdijnl@sro9Ohq#$Qr?|tWWVGxX0K(i~NAMi>Ev$V=^(-pKr&pHh)UcZOy_NZon9?)ua"
    "Aj5A(LUkHfsE&F+xapr6xr^QZko7g)L`^H&5l@<T_{%cKG{O$Mzhi+9YgIs<aL8xc!rN~Ho>urS_A4w|DHq#zLjnlH)`ejk#DHmx"
    "oqm8fPwf<wr~jl5ofJNV)Jy7c8G-qeKdREtvCkk9=>8oi2w`gq>#->OX)F@lQlv?o5`xkr+!3?dL#Vg*PVg=KzN+PZ4ty%`g^qJo"
    "8@&_w4*8ZL5RC+A`E0H571QN`ep)#;W1-I`@yWQL<aTk+UOy<j`!nzXcrnmL80G4I1$w3gEp6gq<*(M`Vu19ex@<%nJ+sEWxGZAY"
    "NBA)6QUbq4_qpqVb<c~q_h2T#G_Wtn&=c3r%gc&!(vM1k-`XwXd+y!<zEpz4y!|0zmaz1^@OpiJ+PA>EBfFRj4wD%B8*GiZbR_J;"
    "voXdU0?CF@&3(2h%)~lDS+b;nS>eM$MT_wM6#k@0$T1dSmfKZqtacSM!q-RtPQRE-DibL9@GznP(u2++R8z2_9oqX&A^7S2-RZO-"
    "c%FR4U=yPtSmp|0r~v;f|1elMOz82;59Z%}$Fd7V1@^=hhm-q&$$tz&b-9-$rQw5sH|tX$m#l>Swd8}C!k;Wrpl{)iDE}U|S@H|i"
    "MaT~t;KPZ#KpI|-g?JAN^%R<TsjBdqT2xrUXM73!k>ec|QEisvs2BT>^-Dgkij=r|zV7fntH9>kJN$bgbZ+@yu3H8z@92BfxWLr`"
    "I$h&p(P{sMB5_IihRf=d;;zP6pfKbm>Ck0d1W%jc7s}ePABp|uvr-sh-_05dJ+5;_4s>3a&VI;I56vqtNfqbGlF(7YH}I58j16kr"
    "<ve@eGA=G$7hp~_eqLPm^DGsNIE(0aR&f^5r%(G+idpufa=CL-x?h5+ROAJ>cKWsTP{3+EhmTF`2@H+<7N+6PFn+B2F|K;s<j%65"
    "pY+e`;hQDp0YX&ChY$YuJIfy~vwgh(Q9i&|k$tItMY}qqZ_KZrQT@FA*;whj20kQTL(sJR7pd?l<Gv^OJZ;Lm%D&vfZxL}q)Gw@3"
    "JNRH3@X3^I9!eAXZdsnfZ#(<DKmLv?V{DiA;gZBukp*!oHtqPJPv&7PxU6sb%25$Q90IU9d&qxtKV_>YZ$se9O&?g&4EY~vY0g`("
    "__cPq+Dm?;)+c>$p^)F?cSz06tc_))+h)Mml4BSc4|!^Qqn~khVN?cAoN-FF8TEc?#kkxb*S>@Pl)wsY`jkT{y|>~Q8x7F^63S&g"
    "Yq*}0(v1<k_oLixei>%4buS;DP?S<M+Bn^Tb~&fO(ChoL&-Kkzu5o_t@_oK5KjnG-hj~8GulQ5X3p$ien|;DhRqdhpQk#J`H}3J4"
    "-|~^G^bN%nCWR?5i<#eD835dy<`u?wJ!@DuZ$p~nyuw#%yYF!cS|MMfFKf)t|IgODE!(am*Ma}i&zlj%mBgb<l4aSdvRf+IVMX-+"
    "|3-6MGJ&<vd0JSQAPC}`$Q(H`?;17wpRD<A2LlaMM|sUMA#X4AzvNor0IS1pLK(??m%}*@r+D!Pp$;jW!6j53+7lc@Q5UdH^>%>T"
    "!n%@hGu{DW&FYZ%xT{1NTozep+)vnk$+|EW#XGR(zVsdUu4o_nE8dMWis`tw@%ehkz3of4xa;ivqPAoo_52O<C({Vk=jWm9Vt$MT"
    "+u-k1zuvnq?hMl&V^r22yTZEex%<N5>hG3m;Ki~|=9e18qA@n`-Hfrp9V7Y&`|)nu*khx9R+(q+@f&NGe;=h|kKz0Yjs^BXa%e<9"
    "Ev^sMg^))skL7@L?pK}PTCMP$Sq^@NJD+2=73i(yJE0usZ&pfv={J<8InHgWe2gvEpA9k`_d0`^H=pO2nTx3(^GEaV2|lRvTj0kP"
    "ZK?Wx^I=uJBhJQ`-=p)eXPYZ<k@enZDC8WE(>Hu?ytldyE%rsv5AHXfL)_=;ZGL+8k@hF-b5UOJQ@WL0SKk@%#N4X5cgMSclW;#&"
    "`1?fLTFt(yS~oiPfoD6{ROj=dKwdk|`KY@XbPf>u_qe5Uk%okNn|zvc&;hq2Ki50jZ^d>$(gSU?ZsQ$0%{iEcoJMB8Dq}G3%r?@$"
    "3I#6T$S4!<)R}e%=T@xiu62E<(*HOg8`px)LBK((Lnn8xVRLzLPRrm48Thw!4Pz1OiF&o)jL@OP-qW;K-@%oZ`6}P{IK8`FwdX$L"
    "J+g+8Biq>4&-ZKGYbftyzi(Uzkw3L(#n|3^y$_zJPP6^>m;)=<{$$@s&oJA5e%8IOk0;lS=gDy{a39h0T5HzragA)91$?KYT;pEY"
    "(rEIfZ7g70#vU`L*%z&b(c!FDa)9f4j%VH@e-5QXS1G^9@dx5WXS<lF%z_eahP$itdp2Rtr1&XQlt897D`~5BnXQ-KcD`l`ke2Qp"
    "Yfq!brR*ujrROOb`B9Et8WelaF2^N$=dq*h);90Ck3!gieoUp3TM+Gak;avf>AZrs_{K{2r^m4nL<zUA<0z9`@}_m+RW;I)A6q;{"
    ">bUZ3$`|sbFRIP{zhD2)Km4acL(q~{?Etd^1Kh->Y!|&SC3IO5<iMEz2fZdWGjG<SW)^$BoTvzz;XR427J~ayt1FZ=EsR3s=rQ|d"
    "qB(Mhsy$Kf&vt4c{=HZyl?509!|3-rf`SlduNM>aXG|2oZR`SebV+=26DG*ECv_CN?;rok-ACMXu>m8(<q!hkmXX6+jua*1=E&W^"
    "v=4++J!1X{2Y^aqcJXKt1EnhgdBQ^)&s=hq>z;rwb_gEjS}Pi5Neb`SJ#r7x`g@c1o*&;F(INZ=sERXpJ_}d_pV2*v*tNZfWb6cm"
    "0FY_@3G!^}>zd?E#<0-3VgX5yM8Xvl>H#Qaj<|5CQ4KQVz8RH6MysCRCae`L5zVlP9?k@n2ypSd$Zbbgt2>i@W?2HqjZrV*ibPuf"
    "HXPk1B3zJ<ME*dk*CBOAc$n6b)-MiW^W8q}aC)&cope$<lI9CC^qgvkYz`T|rO2h<rwobw%xSlfgc>S3iU~zBmv%Wl);AQ9Nu$u7"
    "^v@EO&F)I+#YC%{rae*f@^@h)Z&Osn)M!semT2-bv2R<%#W<JVu^^9SdMw^!NgoUST>g7gh!q=}?Xexu=Kj>O-M#wuKI`dx7LSFl"
    "yW~hI<VuM}+)|;<`@aT`xG#@Dt9yu6I?1&+W=xZfR4Pp-t*tyA5Xg_y%#}8ChTUl@%>vxM{>j_dq?@Cd+G)yU9}ZeLc?!{9(E0K~"
    "()Ov`nMsnt%awu#Q#noWF{-So{gO8%6-IJaWGHzPyx-{xd62;$6!9l<{6QywlFYy1tUT$@$y0?`1}D+S@?xiAtEZuG$ZwhMA9Q=<"
    "DyEjYb5c<0+&Si>v%r%D)I;>BbPae7hn|2<`Op&!ivsaR{=y3B%+BE?fVZchqkq+v^vrYzJJ*Her<wjLF2pz6U!{emTCaLaIJ9_3"
    "<t17*DgO0;dr};Ic<}q5tp6DcKqGc*K(GsPaT8*qzycHVv{Pauhnf8QNn0Z~QF=3}2K65|4eB@L!>=UYMz6}w!+-P)H=r->>LJun"
    "HC>tHiwnsI^tL_W*&Iy@jraU*)+nNZ1*X6KPxa0q11_a~5f(d1-jzGNkL2qz2wxNv#7bgn^Dz@-Kw1{j8IU2<EFyGvSt7{@PSsAA"
    "ge6>T3x@1Yw+A~s&j9NZqbXmLCh~egbnuvri#=ueHqwWok;z=*H4dj~!m8vkA*HtHN5ro2){t97GQyo$oFSs?P#gGIH{(?}_>1Sm"
    "Hr*K%0By%`5V6N?hrI9=uiP0VC2@?UMdfxNW$a2{?@D}!Vu*3tuNKFqE2ICklf-iHh?NI=%K}!Mzp*HJNNc@8^J!=a9oV$qDt8>m"
    "uj7K0dLy?`iW*vlltsGvgV8c!$)2&3%xxj5X_KNGrsgk0w>kNg*raGDmG5?G`C_uR=_^EFV$@-a4<dFZ3Y6$cl8JVcPuJ)Y6_D7c"
    "?ps;!>*!zM^G>-?n>$(IdcZ`pY~Pj1P2E`EI0%ZI=HL9FWsu%}+Z*gDs!U1p>KG{6c9P5~Pkgba9A#cjxign+3DRbw>BEYM9^5PZ"
    "is8E>Ba@hsJ!@#m15*^bL}SsiUXoOllJ#0IUV|QjjQYcx;2DH849GXiijEqF^*q5O;p7vNyA~NI%rN9(KSuHjm0dNsCFmYJT8-&B"
    "944;@VUG%!hdn7NI8$9<mLRPV2ab}W_Nn>tlIN8>vQu>xVV@bFNwx}UqDK%2secVFePXlW5*hu;8v2uE$L<|1r^cj4Gl@R*HV3a;"
    "nM)=Ut=Pfj%DLlZN{XaA`$4cy_OI3^c{3vLUnY-S5)GL|y=M|D%axI>$mpjhHeHR-G}m^}o6z%HtS5|2Hs)@F@Mdg7(40pE91<`N"
    "3za?iq8RIIn2s5f;4xcokW29r8jn4h<crPDi{$Gll5vWttju5>*!PJo(*;`cU@?T~&|VDzLkwEHP`L(dAj2_RTjp{sbY8p}iG=pW"
    "VSd*qPCW|m(~Pk^7F!$=@fhmW(Q(wET%8wnHxeJDdpWltS=zW&M6gjL-~0+C=~`oE;Wr4xD&0lh98!tdG#j3TmEm2SJ9lo<sp*4C"
    "*`FzpRS7{r{UFu*IvyM0cxc}ubGSw>Pu?@P=FQV$2OrbDv8KPKd`yMPWv=w!41wb7+Y|9><fYkX)~ibzgZuc(`(%=lmP{5>!X;Hg"
    "j;SPe0fx^xbNAbPIm;+7O;LA7T+Zf9O^-qdG(`$9`{m9}e5X8qb<b_-U@KA00GB5`dgXX*`WC!GNFW6`FsLh{8MRH#PfPVQTh7cR"
    "$Jjhj@6LVlG0ungO(D{itq8+HB#B(C?O<K=73P&J;b|>DYoTTM6>H?%EXdXfJ;2<@EI~B_(lm+9(ms~RCE`Psbp@}vckUBXag@z^"
    "<$WZQFvbqK&CQgOIbF~0L+~~+V)(d|TE<C5g=wLle1ecLJmvd_--_u}$(F%M#Ahm9r*cPL33!^)YbHn%Gb|RhrKX3ZdR%N-B3G<="
    "zmU`1v;E@elPV@XdQ7PXI%g@V8u$thfONCZCXReJr==(!$F70Nm1T7`(qr^*;(0v863I&&M~LUK?oNH*omvg%1~q+%K=aAmp3Dud"
    "OaaDt5hFP*TSg}wVUT&VbQ_4q)ng<vRRNCBQFe$C;tu37NqGc3rXE0?nbZR~m&j{t2cE1!@dw5(z*n%VRl~Etf`$O@XT0=_!jvdb"
    "nFOf2P{0Gl#Noc<T<LJ$aCw`Y)!bobNhdlbc^=P}W)=edoZH`Uj#Ee-Zg^8Jd3-T}&AK&<i<pniv|-Q<#BHFHwUaHsLLnSjgCaOc"
    "aZ@v?0&gfC+(<=f;M?9LK6U{{Q!D!`R<g$`K+jPbUqK(P$W0Wvb6Y5-^qHjRQkRfD-Su*RQ1r!-uXyzFBSQDNGIrGL5x-Hh<l#d1"
    "D@IHhdZlPSh@Y3U`XNgO55PxktTjS8MzY6pVu*S_#^$KN5!>&G_;<tsWU?vFVh_EB_<!4-&EYCk#H3zBPZ#r{MI%LZtO7k5bwySz"
    "%?NS-yv<NQCZ-XFf!0PkdWQMaLgyZ(q%<z&JzanmT+3ujZyp~?&Ny<BOyqwMv+-)s9b@bbbpWqkC=eFYB(c+t)P;^KpbI1dEpLRp"
    "xfz4g^OhF{(lrym*t;^Xm=t+!cWikTjI!~ny012*9CWN?<))Q8ZzL2(?cBGNn=p0A=+Z=x*j0DIqGaH$Db|+IFFQ%X!nbbcf#9Rn"
    "J;WhlTFCV-&^9n7_-=K5ki1@w+|)c}+0eb$VCN83NU;5%R%uG;mP{$1C=7sdQ$c@cyiW3?%Vme=lqnd#3Z(6zlr6%RpM^|??*dW2"
    "r)YX7X@&~f2su<B=Jc~=yhAj+Q#2focokkAGexMHDnyCYrlEHMm*=*Ar^PaoJ!LXQjJm^2@g&fKW>`r|Z7VJn`A)jKD3G32sR^ab"
    "XBq1LK?$HBo_ES;5~-9MHum1`Ej1kilsT~DbuAw+x#>ulEL+-?((}zQdvsx!Oy~ALVGNJ5_pYqOw$&6QPo$ao;<iKQsjOJ%wDI*2"
    ";h*3E-DS5*m}hu3d9VruHvbMWQ||Bb?BNkv$8NLk4=x)RiZ?1%CzwFAZBFwV0;u|<_GDS9DOmRXsH9YlTG{O5Yv<OTTnDvz%8fnc"
    "I|;&)1&760zkGX#*#U0tLQ<=zoGI@yiKjD9A`w@Kzc?y$-DIQ}^Evy_kEW!U1#Ee#DIG|Tb#g>JzbxSLk|uh}$O2BVcf~EsnVIl$"
    "8g4?YTp>7Rt_w+=k(9Y*PYF*FB2#LUXeo14Jf>PEN81Lzl#l3+VUdy7u5>vji;3SlGM<)X+nKgAS2%a>%(z`N9?CUO!mkVbY!;;v"
    "o<vi;3|kIWZa)fST(x{Gd}80+zt{u5X*ySh6sEvpR*Tz3=Ee*eIYZv<3K_XB^roX?-x7Z2nwN!IH8uCDVj3dfQkDDRz4Oz}&@THe"
    "u4Zzol7qj<?-XXM#sq$MN48`)py)0ij?8r-BL8)NdP_J@a7cb6#fJyzkqvJxlLTO?0AcPjp7M?RBD6*thnH_ZfX$CPjC3pI6*)NQ"
    ";#780t`vC_lvf3r6qe>ZV^(QS%5@?Qi_6pV$r{wU1ee{}LP9K-Z20^}S#O^06Tn`QGU#r4EM`*;XAC-|N7A{mAMoEdzewg<)|Af3"
    "bgfhSc?n;8(A7$EIjSF>n|q(UO1gr1B?fDmQ@@4l3_Y8iY>5=>0*#qxKiqWWO{AmmWiYTB=h8A9tAu+End<yvIwVO(;>^)jOm~e4"
    "eW7tTl581^u_7iJwQb9^!1--*xG)P6=Z75MN4U|*!zdWNGfDpnb*kK2@~Bn;F{Vhj$9ZZ;{TzA<1}?xao=<4zmh^xe0L_j0#>8wf"
    "*{tr=9HpXAkIDN*(edb%Ggsz5sfCt%4nZ#KNfW5%k7lBD-sCZHvZaR)XRTE5^eu7hGP;)RX)WzG1G0(bfj(GL^KnkD#L+B!7(U@_"
    "LSc4AY@l#)v4_hO$Qn76P^Mk>!^`GShEyBm<h4@WDPJ48fhlZ(JeFFBSZl?=+Q)?wi(1y@g_P<zHK%VMDZ9yNk);O@gLtUDT7~RM"
    "YJ)T^qvbNq6>A0n;iP%62xr<H;GVf5QzaN${vnD#LAY}kLL@%JPq9rJeVVy0^sIno%Y%($L&9%;6))xT&r<F?<9uK59Rh|rnZB8t"
    "Ktr9ew_o+vN@pf*v`TVQUNtvb>1dyHMj~m9{I|N?w;cK;x(9)p{1ttrZ<8VJ%j!h;Y8QxI$v3*C%Vk9B#Pre`H9_v9r%#OF-gm%%"
    "jFulW9T>*QP91Wc3fzoeG4`O1Cw*SVc8f6z{LWmL&96`awqX*9ehcYTPRFSsUx?{G&g441riL6T;^d8F<Pyg6@Bj2i7|Te)HuBHu"
    "hD7{~Zjd~%rC1-^lrR*2UNYq!7gah0%d(*wctTHwxsT5^kt8RX%sM2*ld*@0D<{b+DgmSSe2fK@%aA;6gu+OsB`SVr>mFd=<0(<-"
    "-mhE@Pff@R#R%E<IJ>2Tpt$EqJT#*!5D(4Y+CpflRk$5S=Mf#qNK6d1^fH1H<THe;rV>X5MuKJ>bEn4E<j@mTGYK|LjgW#(P!FOD"
    "kMurwT$i0BdO(*tno%7`rv+p{k$fBhsRk6GQz@jlOAHGmlM0b1tMA+%mp@@Pc>fYCgo1~Y3>4sCM2T19w?*!qxeS&N0a`K!P3;+4"
    "gg`DO2`hB4kA%n2wOQ~O<w~wl-~yF>11qM=T;R<}H3Z}Iv>f%eYiKo-zN!<@mM6VnZWMF6-MIn9G+pG1Ks3URI%Xa@sYTyWGMAuS"
    "9k_+DY~Il02q;H5tAKJef_4+0<He2@St6_pC5SF4^vchqh#|zA@Kk~p6G$l$cqNvR@dVZDv;cQgH_Tn21RAnFNuW~+pOdTXfynwD"
    "r)Bikf$7>&K{o#DM1`GLv5g=*aAgPD?8KlQ$g~5mwoz<lBi;`1+X0C?fN}?X?f}&tP`d+ww_$k)SWg_*+CUDB-+}x)@PHd7C`|%S"
    "h(CY}4LMA8&>!K6DRfZH-CC{!ouQm-igOhO;{G{vsc?2{eGp#SvW1#@TKl5!B%aesqJ(R9g@}4%>+E^w)7;SX<LojQzjJwh{nvld"
    "`E}YTN@@hj2`206Q!;wrBNK31Wn{7@r=JY(qA=|(Q~&}XJUtb;456sQMY&WGlUYnkWz|qtXbwc&Od2vphI6t+8wC4!6q1cK5ICaK"
    "a<wo3P?FPLOkXJ30_IEr7|m@$lTF1}s-Xu_C^L$BS~)5pur9ZIJx0yC5V}<2OYq?U`1oJ33@HmLY}p{{OJ%v}Db!JYpx9(At9q&D"
    "(c6Xqb|a2|wTwcvK9h&HKxjPOBe?<=HVDa*HJAW9-ZL5WTJSAZW_`gMRu3g5nCR%`!XRi)(l3Wa;ypX{O<_Zl0HqNf|3jhr-asD<"
    "@H2KWKS@NlB=#0Gyfm~*1epp-C`;_z$vY;O$~KvGpO}+#gJNjxmGm_4Eiy^yN=@Iix%iOEQdT=9xI?Zxq`gB1JS4+IUOc48!(exq"
    "@ebqOHu+8JeoOz&Jg8WjcL1_&KRm38+t&EQ7+Fq3AgQx8$u%?<>31$cf%ity=Te~-b6CQ!%5@>mIo*r|J-fpisl!8aF3n$5wTb*q"
    "!(<%#&Q;t>Z)*ShZ`#x<JQ><_B#`+_?0F;?5y>56f;S<?P(TRz3QEQ9VC&!RDqwv@&vl1s{~GNh{+nIDj5{9RQQKYbcRC7?TQOJU"
    "nNiVTAJ8EEQCE^1WcU?d0qsMqVK}(_*IwshYZwkc|Mk0|p%uzN9ni{^9D@Bol5NGHXxUa=#)h4wzFVNcj}^O*7IOtaLgzZ!Od|I?"
    "5`}|Q%S>7F4Mrp@a#sXbk*%^~w;YC!qh&5TTfBI(krH)oe31I=lZ(b?k5QmBl@&(~E0YU7E0ehrTe>D?#pPUEXa(`6QRMTRhCUGC"
    "7Tbe(=F3(0eImv$iL(_BF_IK3yfWly;bg{vmxx-QZ{0STSaFcH*TLc2FMGc|-*(y}O#Jgp^z#+;na!5gZvi&><Ad8u-g?Rv@DOz2"
    "&A>xA-y0~2+`Gjqszg2<#SYGc0BDX|1L#K8SfH!xbXR|sN!A2>Bx2$)sRE!sa4s(A&V@6xhY<Jl@kFOagq=@<mxrUuItCB40#WvB"
    "q-H9P*BZm}y{+59;CSpy%DWKe3kLwg(yLxA@Y60MR+gwjD=7MF_4NE&<}t=&ePsc^xZrI)h<hB*h>v;NL(yb5A9$Oa%m>cqF}cuD"
    "E1RwXz}D+vLF^sx1aNv5`jmT=!KL3>(qaXCbH~$@n^+2USbi~J7)BEwL5*|d&XVOnx#7q7sV&ase)&KC+n?>1y8&mjc4LoEI6mz7"
    "+_MvouGt-SbmP&vn7p23P|bMT0+B^*vpFW%t7`03s7#1pkaB1%f_GTt!XN$dCixY3XKbC-&cG;Oq%nGD{h`2j7I?8iH1TT0hT60h"
    ";lQ(xE6z%L$wCciZ&ozjzKoc9k^FWg`@>?}Y97XKUu$N(Vh!)l$p8<t|IoP64Wk+<UnA(#>3ZCcWQ*uh`4}tvFV<v{ELqYK?!>=l"
    "(Aw8uGsuNj<ibEOYf@JzCJR|FW?*~1J$tPnUY3|n{(Ga}0pc(`9$I!khCA|foP+gd4c{7__6q4wzT%sG)7%8#?lCv5fDqSYl+NV*"
    "HN(B5{hDTsz_-~G;kyOSO{##4scx(AWX;#~wR0<ziGpfbsNrieM8Pb{mOpQg-(SLQGy}ttCxF{EgN%ttl_bL^x1X78j2c(A-}nkB"
    "lU7<$xUliNkNF;cKGs&?qQn@$NXqt7C;fofw@HpHf^LOu!{CugS>U@jUQ4%rAp!kW{M3Jr*~Q53w}4Z3V{}3>^g^Uow86s2t+#xi"
    "R9+py2(Y(4loY~>a!BT?FD>?|o>2}9{a|i+o6v>imPZSHm2UaG(C@>v5?nlH9wA=MtTyZuvxeM|?9D91$ji5S@P^>+@;7clX2D^^"
    "WV6%cx3f$B`aeQ-%o0yX!1u^|+dWeCe;c#FmbZWas3CM$72^q2u_9F&j3-$W{CgV*?6+yr|LY&yfcw>Lcp$#js&OQBX@&jD>ilni"
    "kWB)%8XJ2UHc}zIUzS|9L%1rceZ}WQW$<mN@|{W6Fj8@R&zaw#o7m59F!e^E|56NPd-m|1!+H+4rh$miaG_BL6w)ks$mo}40v86$"
    "^E9Ys4=Y_3O=_lKnkM$*lrwQ#&#owRya{r*Z<x*T2ggQP#+<87@tYE|Qi5FKmn=)5^!OzME2*eu6D4DqtZ0an`AfEP@{2{ipU5hE"
    "6C(Nik_`!ge}0Jvk*mb7fKOW_zmJl|N@cY&;hAR|z|wO{6rMFff2N*M595ky`ku09X`#=U>9x42nYxF2-MuM)aau(yzkS0W_kEJ*"
    "9Ul<oo(jBvRnG>0=j;lX{lEWPY)I#VUYw;`&@V@_Dj%~z?uLb-S?}`u+rJ4BZ^x=|cVR@_;TVzW4ZZvl)S_TFU7mIrNS)l@==@sl"
    "20T_>!`FUIMZ~FJ-jKdcXvx<Pk=^~+w|ra{p~M9_0P*$Wx?AWUPFRpSFJ34S0)6pwK>#i8)%9IXBh`M1gB9VbU*4=<G=e7_IPqQI"
    "UHp#sJIjP`KnTa>_=~8IwV>zNi7&c{<sO!!I^tW6dN1(XA|-mT5TpiVDs&ZMM}>OQ&!PpY4-;Ps61L@uU+Zmjy099!0;!8(C0tS$"
    "E%a)r4As9(_1i#uAusqu&u0a_K|k|Ygbb%;3Tau;251yC_)tE?uU}gP?0+85@;PHWfcU2=3`tS*8WOb@-{d(Ug(MVEGKf;QbLL8O"
    "%aFlRX|5F;5;eDxe4_wy`hKkT*x;Vd0z%I7)X|8H*kKvgO2-GuytT4lo*A6nFVyolJBqPAZ^ib6>RQL$%Pp5>8K1$)a!0)+|GqgS"
    "Yvft7&UH)yLX?3&4&%8G^;<9hd8iw7L|H^m1NV%l)i?SweeVde3@1mAoni85(MV8ek;<9pba_J0EP_PF7FWGgMC;3xD-w>~H+0pI"
    "6qAh<1IfQ@JG&@`aPzqsSVST8C};^6$Ae3vT7-RumfyjqdkAC_%_s%jA$=&YG#71)@X-ty&9j=LEzg@4XXc(4<&DWwvlG}9#b<nd"
    "3SQki`?rMH$P3$&0%6uzYS&lUig1=*oEH{^f;e*jb+X;wG%lVA9GnYo_S%LnocmE0TPEks#bZ#B-ar7Ljo<=?Uz_d)4`3nnF1Y;)"
    "h;+fTSPS}sZ?a%S7kr3?;ke+1oXHwTCbP@!22rNGvue++OTvm@IeQ2$7hTWQ?H7H5HD|swCruX=vW9TuH1CQRscmj|ZcXvZ`T7t#"
    "7vGAkO8)^(nTtNflC%Bn<MMCJuZye=cfc_-TKPpfsZ75i>tFPezt`A(qF}MSsod_jl2OSoE(T4TXV(}jAma9YJ649h{qAj!S^G^F"
    "c~Uwz^w$@#Y4UctaCvpWTV8Zk3oz;OWOUghS@NyldE{SU_ZCw20u(S}_<my*@qk@68t}D8+Wrf7PR9ub2GFs9VIq}V!Uc=C1N_2|"
    ";VC=n<|p?&H3EnJdK^a;g(4RPvcaIM5|Ug=%{pAOWeUs!5fQ}G8$zqLj^cyMKSd;GUl87DNeKs>bo^KrJUv2={Pq$TmMj%SiO8my"
    "F;dEeRJ6SJ{p)|R`s#<8dn>;WmH2Op@=%{|rTSL29}4&%YWc0KKUDaKV*gP0ZzI5I8rTMd(~NK!7Y>udVTd@*6WeHUm@*Cn2a=)Z"
    "E2%m<6iNdH>hBt-Z%vr}3@25nq@a$r%C@~(?>EXV)OdKY)mPtRVe44g^zVG>*50Cb)Et-`jCTNfOVljXv59($G1t5GX6Q3%Ac2hT"
    "Ey>)w)t{dT6P11Pg;`}_#O&7H6^w;m42_fY_JgCT7vE_+0GwFX)rz~WusszwVDWlXT#;>)fZLoc6==?I%f1(j!J`6bmC2EF^6N=q"
    "kt&R?!=!Yczf#KnvuE|q-BKNKYgZQ+^GGoWaNRs;8TZC~$4i$LQx)>W5e0@WH#(Sktm~5YN>~w(hE6E)S?E${-oU(Ey*Qk8y?O5$"
    "*F^+0aPG5u+&v%e0HVa0d7nh^m&k1`uEG#41wLhNEc&O#PQYZ`$Or&1)95o>HdJ-L8B50B&R8|Re!o01{q2-6i$7t7Xo3(xyH6<H"
    ")_XteSUXHNvkN^(x~7Kcc}EJU5BuEdnG!P`J&;yADNeRG<KpNvFLXWCsqH!+x93SM7~|Mm%f|5bcX%OEvu5&{lFu%l^14zp9#P~|"
    "FcvGylEzJriu_(+{eK}6(6eWUd%8zjuvvcakt_<P2kp&Y|5ST(>H!Y@z^OMl^$Dk*;nY8zdWl0_aVRlP)y7tMoNAD*b~rQ;hgRXx"
    "H5{seQ)Tc|m2j#U_LU_+Uwo+64W9ItO1|M78cF7^B*=6eof_!4Dn7V7Sv)tfX_I|a1xj$rblEZp;Vb!K;h03YRX6umF%vnGEor#4"
    "HIko7=33UEvy}KKzk+YmzBaR7LJno%6FuDu5|?hf;0(wim2EyXkGGMvs*WsBk}}3$!2-%99icvxOkX7_ZfyG{4VTGb2<>{}vF1<@"
    "PbLRDwFMQ8lcd3v9gLKq?-Sf+wiCA*f&G-LW0mBXCIIpz2v`?6M&E#SDGs1{GFQ0mwkL6kk^B+Ek2JWRS&A&!g7s#<ij<#@IY_cs"
    "xl3>!i9hsy&tQV;fu|=Mt0R776hjx-Zp8Z+g>JVXl8-(=%F{X1aTA{>x{AcbZIinwXd%5f+q1tn3z103Nz#5=Mnm~PXXHvE2kYAG"
    "uy1nPg~7i>$V7cYioOJmMmO!jTuDkwR}%Nu%CDiXiCecuF7CHR1V<6pt~(~G1upi7lPD_zktDxPzPaQ{>!>|pvB1g~+gqh)Wh)=k"
    "2N_lRCZv{ojreI)VC4tNVVV%&4Lem0nnZ8nQk$s{@AzW(+55A1vQxv)y##t#+llw4mitW<&`sh0dRzVa!ja&<gI=-o;HT{<e%}H0"
    "mT;3%1VWI@IOgHEy5t)QlZE|3zdrD<U&lPFJMT3R{;OGN(r+c`9k_ESwjj*Tic$!P_%*fXcbSxS?-Mv4F@Jtv^1S)0sYt#%*%*;0"
    "tk;*)wFJWUPU$8B)2!fkfK3~}`)x~x?f~T@DVYY?$K;LX0QfEicJ%+2u`s&z>oqysW1kbB6Lzur#u+djDd+3SJD8v!@9$r)4add#"
    "Wt#S{RVHu$PTMDp^zH++>NU^S*MC92{`bHAKCDN<{qRvC2DAKp@h3vac^HK6idPTa#H$klgJ~weZ;(vn_YIs>_utm~>fU)HHGM|E"
    "W_9@TbU;9zUgD%(K3zlAgf5aU3ul!X=f{(&mZ@b`ccsSajy#=cP%+iV`-D{c*v}le>_J<!vwl5fCeQK9VFABkRZv1~hHnqb&m*Nv"
    "7;4dB{Ou$P(a8GT_Zo%R;=kIvp;2GTVZeUW{+Lef4U^u#1vxBsvSPp_+1_h_Hj9@>4T^VaU#q73VA&CrIQ8zK$}Lk?fEsa&NpqtR"
    "$h>MOGO~ghbA~@S$`wbMYTr_lvZZi~dDsRgQJG-N45uue`SDm;nX9Cr({1OXk#`dC+}um30WR7a6fU}if0-gj4;85PwsO5R5vyJT"
    "HWe9q>>$&GSr(z&A)6H0kl8XJg83Ca$#;vKk8ukso4L6NxvRnQn*4A7@y8)N%GMbHrRla`<aRsrZS=J%auDZWJ?Sh`B35uP`qQyQ"
    "_4ZBJ-xU*}g<np+lO(Lj*JeJMWbgzPSWJc!oXP#!4~jrAb}#}uQB`AInJf5q(HF}>EUf&5L(~MrDuw}#?Fw>myzOkm(Xykxy=M}i"
    "=>o)Sl=NkCum=dJileP?5%R#{a+0$Fgve?me9v4Z<@it{oWZ#BF(M7Bec1hN{Nn#*Ou>(c6gy7E5xwGwX>mllIO1O%Q8A8K89Rc;"
    "5m)1kwsFSbU>t?t$?{JM{exJ4)9s%m{0BAvLD)}j`_0nd=gDGkhbyVgx`GCzub5+PQ`}TUWeT}+&YE|~_Vko(GyP|q0U$j{?+Gjy"
    "M2}eTR+9-zcr>z}wL7^e^u=^Ps4F~P-BG~zI#R$?AoLz?gn|fhR@eIb$RG1z&yr*AoHOc}XB;f$GFm~fg8z$QLYLxDYy*mW?IO>S"
    "*!!<S`FV~seMqHwkw8}+b1C-4l$nJiHEaTE5s}~`JW9iMF)~N9nT5kC>k|2%)Wa9?B+VuoJ}X5(sa^#T^n35;NGqR0_HEM#dTiO`"
    "f<9d`tuWfWj1wfY)@WS}6fX4F#apE?j2ADE!e3szc*e6l5&djG>L(mbb`1t5Z@0_z{1#n-oaU`mwg+A7ip!T+Fkd@YOgov3T9FB;"
    "zq<^tzh#?-T3u;A(h^gfg_OQ@S!{0e$Z^r7t>3%;-t*g=&0PIV=dx74d2ZB^fjuHUv(JUtyma>-Hm|i<r<Y=s*c5i>QogL3899!+"
    "%zWcM;=b>B>$$!1`beXqZ#*)E>2CPtr-Hy`qWt-6Izf6K`dzV(Z02#ltUdNlN50T{fBCaz$RHm691elVRmk4#Wk|N}Se|X}CCT_3"
    "vNRHcs2i}$kE4Ds&vU7sOZZsYUh@9T`r|XXZ)xVgZ$#3$7T1X$;2N{pk>O5kUcC3(AiJDvA-!CbAw<$;C|X4Ro9mhMa$av#3pQEl"
    "c>C9KAf~d(1jr^d8=tw9Y<=c8%H~W3hIS)r0JIo*c4*#myVrE)tdeo|O=Zm`y-*L+si$e-o!i^16h3XIJ(e|f8BS{%kn1n<OWx=&"
    "A~JQ+zX&6h20_-_Nb_oL3pl-tZ2@O=A9o!cCtZeH#?ifz&)fdJ=UlgypNDM>(;JS#7y0_6Bk~+|ot)Ea&*P|v^L4Ew-|bHgsNY-a"
    "Zd-ZsTY6v-%1-mUJjM*^;b-apUFLq5>tP50Kim6n&&oinfB=!6p##;oM_SLiuTs+*^{o9Zt>w3O!ylACvk$wEM!w5OCg0^W%NV7="
    "`g=R_=k7zNTl%QFuSVbP9D82LgGX~uZqn{&??EM9tqBW|+dJ1xl)l-Tm9t;IxSH{DrM(!l#|=~VeH8azF~gyqtIXfW?l3x~X932&"
    "FxG|hRjW7Swp>y)tFoSxkKWr77kENx>G0sy#?<b;7`F&ibC(<$ZE4FjZ^ZSwo=9bUuNB8K<sF$U;?(8~#I={(6=eqDdhZZ1xhcqF"
    "zs8P8`Nje7V?$;vx5rSVYRpLD$1j4?wHI+W)o}xPT<#z2J(qo11A9-XboGdC4P~c&1QAC+jvd^SK{t}JcX_>tBP}#OH&G{bqo{ed"
    "KD+5Hu=iJcGdBtZa~U`Nc5Jp@jAhF}IwaC_TnnbX-cb79aJ4zM++5nb-!sboZELx;sYp3&nbzkRuRPuqk6D-XM7><dmTM_Lc=H^`"
    "CQp)z<Xwr)&NBG3H*Q8gF;YwRnVvFuY>4q})J2{I_uqSLZ1lBu|3#U2hTDKQrMK<PiZNlD+RUg}XMW%B<TCZf$A~fB5E(Ki(t8Kc"
    "x3p)cy$RC8KQ`I2H(4G4bsih*QBU3QFSH@QsfR@@zHbI}Ew(e|`@Tc-RtQ&bkbMYp6`QN#-WUz{2BU@BJ@>sS$}`_9YKPB>G8?KE"
    "?ICMH<Ue~0=8o9&+c<n$_zH(6nZ~&x?IlUZ#o%Br)FXP(MSF)N*Xi(I$C?!a<Pt&gjHJLImmK?_oon<~Py<||f6-$-E2}0NmN;#!"
    "ImvMpNqY)cx`Kt#_)j4xdtya}F&^}i=)n;#(5kVb<2MB9i7TxE)txm#s$<)q$AJ+h_CeMP!6SlvXsslfG+EQzchPQu#dv#`tYLnq"
    ">d#b7Pr83FUfNx1CdF=m3gkr(1-1zMfEjp#s#Ay(s3A<LMWl47pG+S1w!l#XD?hpkxmGXMe5@pl7wUcx$Qgm*f}JtIoos=4jS|BS"
    "{pzygem8=A0M~Ba$YVu3a6Ntk$OAd*5Uv_b3T{CIel%SE&Ep7&jrBd>6FsOP{425K#dHfMUj%q2c^ZSq@%vRI1@I?$g5_Tr29{GW"
    "I{<5+{X{o0iiyYWz^tC$K8Fj?b_^nfL7Gv`^gHQC-(T+=TKe}1i`6R{(yv~bB0#1fqY0+gtG9kP=l2a-hS!R#`sF=l>wjex`y>&+"
    "qoZb#=ReGID`3}CO|ZVb!+3kw`Sq{NG*K=H5W>rWGt&edEmQh6faBBi1r`ROjp0ZBiaTyqKNaPoUDd#2_*%<PA@ZXC?kE8xQCa46"
    "I7(n9$o|LK)=haKQ&9XGwXN`8KphIsH(uri_uaHB3cV0i)_K7v`t^XqLewY$CAn7`U0J4yOi?Zv)i7VH8FYe<G-obmX_EZX!$A=l"
    "VER&!N~|uW&~n8;z*?DszsD2tuHk$Tk$Hb$UeW;KzY#GXM1INLLh99(DeMd;*e$u!RPR1eqOOb);no%HK7J4S@X7W+K`vwOjzl0u"
    "xlL+n&P23C%6>X+4b%1sPaEZ89?bMXXo0<*^o*KLdEsVBKiJc4PrsB5H;H8MaNK#Ml-$vsYu(X*8qoEAGvtzv_x)OO$=4s=AD2}6"
    "?^pLFJ@flr_b&Nqzu%?c(xpJT?}((-rhv9x(!Rdm*Id$|yx%Omq$qj6;l89ERPK<+!j0tZI1iVU9|-Pn3A_MKqDZ3Yy79w|cXfNr"
    "e2+N-=C>9uT_7=#S07=Gza;D7;J74C;*_{_^Me8G5@iHVj8C8#K4qQ6iF`@*gNb-GQwOf-9Zb|Oson62-T`63RUHTx{rd(x&Lwph"
    "R?DTp(Qp^Kr0~T)cS#3^SRR+u)$pYHUfgWBymS$P74&LmZ0bnLOo{^9(i)mBpDiY}4RVC!TEwQmuL-0sS#V(FymS*&u0m?CY^%1e"
    "UezX5CgmW80%C%~Scv=Kd3z?;_n9)c<wTS{&ekbvKULX9z>#(4WTV!d6EobNG-M)`lnCvD^oAm575cxBp;uBOsa2IMI|;5z3zuM-"
    ")MH@sD1HpIlB%~N_sOzn(zoIAOU6CSn@oaEK{p3*uZb^%Us0_G2dSs70N)HT2gU_pRMkZUc6s#~_5Xe`Z1nYhLStNWH~85XJv$2>"
    "5V?*0CMnn`jUNrgN9l$GCwUDyT@7S)y1-T}8{&n?UYZ`t)rAKR`2G@jOZZbki|czl{33kS2l-s&f_+4~61Y=nbzMM`X<lA1B8Kt-"
    "xzd3nwzh(3U+oD_i>r}Z!u5Wg^*-51&xtQ-BMZDcY*#_kZ6acU80W|IFPsz2w~QN)NsI74=AO8~2`EL&1^k3{%p9<l0~Wb`mjyA6"
    "NA&A;zoL?NriOJRj6z^Qk<J|O6_FFrEF!)RT0h(+FnEN<WCgPd_4IW+D0wsy_OSYnj(O>8?kDzn2C@cgIaiIf0WeMV$K!2UQY`EC"
    ";$o%QN863fVpxf9O$ViS8`LyuX`Ax5;TpHnVihk2Z;9<#$AUPQ$+39$lEOk8xpTzyJk}?+fFQ2=*ME!6iS+vI_swaNg*NPD-VM%{"
    "9qr{;ls|mi{^Fw_j@~)?4BMMDO|)d$s3p>^w8dI4OH#qLwJ$Rbw{8w?BXe)D20H)4f88(<EjQA;<lRh6K9Ky?%_3=jEp-^<L)Pyn"
    "Qg4RMl2pd1FG+nSw45TSMi?yn?~+BscY-2Wn!tt(ilB>m%e+G4cU+%!!-JMWhds5EC3w&TBSGhtjN&F%$9MQyq9n{$J%0(V$IGVa"
    "E6r~C$#P<v{K~wBMvRE)C-QDyjU#^HojmMDJOC6lgKD!SHlk;A6X}aZz8f(N#TAZesbGc}do_r>?->NpjNrxVvFDTp;zVNzI72lr"
    "MKPHZZp)$)VQL0usXE-cHe;RO|M-U~Lyn#Z#;)B84@)$J+l^!@5NSx?I!L)Q{DeUiW7)fjL_Z3-fn7DpyoIQT;z8O}NNzi2sO5%V"
    "A|-+I>%d4&`~4_&TQZH*vU}P);Il^2_-m<tg<sE+;zetLYORWk<+VTCcjb$`Z?1?6_`3+%!wMt-5=_^(El2~ozC)n9mi|jxRHnGe"
    "eHT^xcYz{6##+z;v?3CK>f`Dqe-ef92MkU872_ef9-_mHFA{p>?bs*9d-Ixo3m!Ip7Uz-30`BVL2!1&_Q(sIS9?I}OkuU(MP~1n)"
    "2u?Ck1ZXdY^Se@Tj<2aiQwwm76uyXDRC3=3^L?$x#AxyYb)!w`*r+%Y!*%1oC$U7aC{S(|=)ni0NlnTaeGJ@ceo5x0U%Djb@3Ggt"
    "4Bu8C&R?>-H{gG3aw@;gFq(f#a*Lyeqh8E(S5}LsKb%$U6u7?4LWcGAd~1h`aiN9mpY@HJOunlvKfJzE%unn&vggg7OM8CpIk)HG"
    "o|}8VuCG3h^ZG_jmJj;(H+Lf57s=&i3*RBP8#>fqEtrcQ^K+>S1mlf93UAYbMa@rH@Uv7$-*9YH)sVzicrX3kST{li#PLnLk>j7P"
    "fTW&iL?Rc3Q9O~02cB`G9AR!OLWwb{=omPlbh;70R)%o)y8x_4k{@_=DRL)(Eu+ZafT&D)TXeo+hSy4Qgk>TOg)K(X9u90|2ER~y"
    "$^WcxV^|KI3r$~Kf>*ja8rq27X&Xq%m?RQs7zac5J^FRH0C9W@=vrCU64Sr@zu`W1P^Lf^YNszK9+%v^0B&A(<my%sk}m3fOkC59"
    "gQh>(E9xv*;a@Ef7^2_4vW8$00yJEYeMh+*2gnul_{9s(0V4={&ZHdc;JNUanF{U$e%rSQ72cFSXpcSMzOH;s{4!9l<|I7G<suCj"
    "_ANdP_#beA0j@2c767l!6$ACF7=-R`qjewLaOd_u1Q5DBAaD3<`ms$sbI{S8BsCrfjgFTGElWk8xH4HaVKdxe85yix0wh6V#lEpM"
    "3&1i`Ov?CMQvOVsES}tZ${!2iTpq`w!6Z~=jM*pAmek~u8XF<f3NlC-anFF$rH_abC~1=3D*}-75-fZ;L%&EUB)fbO{XD%I&1Fx%"
    "s|2au2EX=T{h-_>2T{ffFr}8fUYo<NSVbu3M+uEdM?x&L>AC1yE5>s&sFer?ZEa%>%_JU@1``nhWK)3L7x93?MuDg?;=n;HYsUqG"
    "R#aeII-Ks1)KXJ6nugR7^c{7)!#lh?n<%veyG@f;8_7Pyfx8_AeMXY5Z}$jK2z$eFLfrOYCp$%ts8pg#(L|Fwq!9Wg94hZ+-{~N!"
    "Ab79X*R{uR(sU|(J)vtFZyG;Kc>jjW0nN*$$#prw?|Q7iM~FdLbkx6b1g!Qr-l8K$!QrDsK!cSbGo`0*)V&YKIB?Xb7MgWzyAJ>K"
    "%BE!Zjh;3goDPn5RD+rbzA`c*fiq-1>Cqz35^`eA$g{g?`ofB?#15b%%$7u7%1FxFs$7DJ`IH4ybZa#{jiPKc^l)#yO)h!|sSQz{"
    "x19`KK-bV@K;65@v9}yM4xJ~)@4M5nXB|7)-rtU0uki4e-w@}73iK7;6@*-rX?J!Ur<zK5+q>u5n?AHYrnl>Zb4U1I7I{5!`+A;p"
    "v(zsAZ|Q=)>C6s_wZrWh1Y=Ha{<wox?g!W0!9cfp=?=EKgTs#2P$fxRrpI7gD@g+C!>G~jW%AA2o>0ye^CwIzI<27PlXaJrqnhA_"
    "``Qoz5o{#R#X6F=J$MU!$k7feUIm)0M43R_sgn(+ND*#+5|7VOn4A<~u)qTL%3B{K6qY4m^^!AGfhp~6E&v}yzoPi~X7bTR0tRF`"
    "0U|7M$Pz3dF2X^s7ZvypkjFKA$*Ez1iF``-fn94(7r4J<)+@q$guMxhRCo$ax9nT#Q?d`*tAM@yHs``aQbB}(aQP)7eIOR&#fXk7"
    "%6xINs-qBsZi);PJ9;F+`Km9*UMBh;;K#nCXcHe$+Grv^kdwr>IN@cuGTF?|SnV%a<nQO%_dVu0*>3v-Dml%;ICiq-V+EDnzYB9)"
    "#5)APQye^m#6xsE1j<9qJcZ9Kk{*KUA-*0$?J4SR0r(J$!LQ*q)F8zBK|pxY5*}oQo5JuQHazGKPZGqJuz?Ks{SBD<g7m?<ra=tw"
    "v?G16z61nI^D*mi=VRQb{$|q+BxCyvaD$ZkfhZzDtCg#}E^|#yL8!JDdmy+8FcUD57^dLSrFzcGFJOqGQ5M4n-I$)=>30uO-h--_"
    "nDSRth=Dpc0A2EVHin)Dx32;LwiM=1Nx4Lf5Hn<k%MMA-CBM$N#h-k_`uRY_eM4jK4g_=$BLSjQ{FXoW9XUYnt3@g^rO9?&86MWY"
    "JnEwP<VExO{ZwLENf^pqnft~;{V$;*C-->|pNP6?*CH26LF0X)k3W)z%R;?qH-s^*bW$=fZD~0I@kqP^^zjD6!3xsTZ$K&~Acy7Z"
    "cG1Z88l`Vz#|)L%MSH<CHdvbMOOgEovL*m2QF$$X)jKA=6av=lRA{IPFgBEw*nT02L)m-L6{W`q6oU{6yj{ONBns$v!|6++tphkd"
    "L$7~m`%fFdVHw!=g2RgN!?uw2#KVm9!?=?spTiJzn1_BCjSf@NVPHzL(_xH?$t34vQz`y%c-?NWhjZ-VGJ81E9`3b=)9vJ4V*Ku)"
    "`^2q*F>-XR5XrNEZ!<Z1lpFyg3o2v^!y`lbiJfn>Bza`hb+uvCD#^rRTUNk0-iV~i*VU#(l;v_KGjmBDekmq&hK#A8wYufBEFjN6"
    "T0)ehz}osQ@P=!vF3yJ!FoS-U7>mD#wH`NT`>24(#4aab&}g18AjY@73#xj#QNdK#wwGKcyJ^al3<&kRll@nCdGw%QBYt(-kD?YQ"
    "LHZ>&15k;{!}XWq-@IUgqn;bwV*)7r>TDQtth9uRK6upyfX0_7hFvqcTY<*aIA?1^uW?&jdx5J>+Z2Kh*cYh&vUej=!aKi6RpV!y"
    "_5v`)?Nx7QJ8WiwMZd#%LcfZ(88&T=hP0ACPq)J=urF;g2NQP~g^vyO+-CRYdu++)M!mQ1V^cr2`h5T#$HHNaK5f*e<$Bw*4=eX+"
    "`(E2Pe%Q&k_584@AC~sR{(e~H4_iH>XgC-BD@!n}9NOqXgVKg`=P$AL!1VREKQ4zKWwQp=yI*05^F|Sz*n$Ib0L{N~2sG@7EEBU%"
    "k3ov}V^9FaV=K%T<iTtPq%c<;n9!eV?jZ1W<d&RV2rrqrZ_G((kuo`KySpGY+C2idI(ve))aVlkVoy23Ees`Lff;~}W+=&<HSmKX"
    "nd^tm={+0SSANCV?HzR&FmAltUIH9g3>N&{?U{)%8{SyZvK|m}&^)$4!SuihmDt?CxYQm)YW`-9Kt%SHIJV75)#DEjl9r(z^d;Qt"
    "90TO_rU0)1Ke3|wuvnTkEqBBx8qNI-n1jjz+R*Cbu$y`tF6WwzP-^<uF>Hfsv_^$1y+q=crZJcXw2BFJvaaejD5%k-*BxWhwgQR+"
    "_l~I@{7Mo%8R_hah?~;cFmP@OzO0B&^UDG#4r#Mvb;~E>5|WNOge7XLM7$#ZBBrR}5y##yYXX@Pmtu`PYJye>@XmwKQMQ&RQohZ+"
    "#uSJ?IP-Q&N)plt@>$x4TBL4Y{Bih4j1U<DsTq4R7Kk+|78Hvd&U9h_Wql<*&tA_a$)$2@)U)uWc;h0}O<?~^rYc6qqjhgu%0<%!"
    "=MAYC)?`@<r(^uU@+vgw`jr=rzx?;#mOz%u=dz}(JKsh>4n^FwXo_#K>CJ^(AkdJ|eSbx)r3j;i`KoAtx8DwPw|JZ476m3&&QLZr"
    "qVAaK27B;jSOx%?lBr=jxJnN@-W9e5<kpC{nn@JUV)z<(700ukNG1ULgpwWr(*t(8!KfRedIDDuIO_{QtN`DH$&MhaxJ2QKV8xdl"
    "u^MY=3N5<=M+?;8)vc~Sl7!z*n^7+FfuS$7f5RqYtSR<O17cx&G~}}pM6A9b3ighD;|i-Nx|^Fe_LWP^x~sb%M@hZ}k3vM{OUy%^"
    "08>fD-??#VrU2FBdIxI|y)m${k<7=~sk*nYfVndU(5jN+2R_JP764b};<DyWdI&|cW8E!DMx>$^#f?~WU|T8u&7>m6o-+8B%qg$e"
    "^_vv`B+n69NG$Pd-&pxJA(=>Hq^Qm}9~-s=xiTnrOpnC)*fPG*@@@0iN=9!b#V|)B3FRf6)<ydi?M7l%YP?BQnT6i?An1YpwniO7"
    "OKXyoRKNEc=BASN6th4P_~hlcYH0Xr#`3N~Oa08azPzH%9$~{psM=|ncrtqToh}OG!qGKNwm2Eql>45+g`=l-rIG7GG@871cjpK|"
    "*8TQCY26u6vvDkCQ`1dP96HW*p}Bi_JaNTS2i6q;G8BmNIakP<qgf$@LQ6;)3P_l>Dn}MpFKnKi<#%K2VS+sjv)f#IfFL$B;s8vX"
    "6jGd-x&-evbByUZ(#QB8v*MU5#|%2=ReTUX^ZzwFITh88JqE1kv`qG`Ku24Hy<=LT{JmMUdJ2UmS&aeGtltJTeQ^zl%;vZK`=7lH"
    "uPCnUF_|A&ks>~s$o_s0$A-JWuo51DK)WM_1?xF<sd0;~<lnXl=({_s>9B5g>$fKuydCi8%XJKn^&0wv8Efnh^b(niWO*XaO*ejN"
    "c9W$O$I}B3v5Y8!nj~KVDO%<X;Db7~(`$7zd;>3``}_L#6T|C}XYu6wZt7$JrBgt<RhL;1SA!CO@(i#Vie@vrx%uC(qaFn*0Xrny"
    "xPad10eX52$P3#6z)`aEY!nCKMuK*nfDb6{3<H6#O>F%#I7rxo8Pawj*x3}i0E}Q?(w2@d`P$L}zQ!4bxJZK8@o@o|kMtPgCP;Zt"
    "5=hMt813eGGuM-tQ*Z;T1{56rl5YTwE$JA`x^s8=Z~qp}1!7m^fIC;h-~WjKdL?9zN%=$=VEDHv&^FxZF30j-Otwtc$I(<SvA5G_"
    "WylYO$x$33`BD^YL=L({or%~wmjW3BNqmhrLcUyL&qUmxYnE{Sy0j$WVRb1$I-Q25eC6P?GVQ900`f+Eb`rij>Rg0;yQbXR;72v("
    ")5*%594Juj-}yb(?5%le=YeI@&4F9l<zU|sqO{cE!+FW=8{Teqa)OKI)rF^q#A(+j2vNP;Q1hREGAxIi)Zsj}U8)X8tJD1o;+-&f"
    "r>oYaI2zE}OI#Ur`4P3i%cd83|Db>(QeiaZyRW3~BJ|pNdX`lnMu^a&OjX&HUS<l%{uWN7VJPaQAOH{N8TXEJ!W`4+m|T0x9TV}K"
    "p2ws;rt&et)$75#XQsij?(kYJ2-YPx)GxP(C2+yaEHKNW7p^$$;c_c0C&0R|ndISCYa)5lgR1N|oUhEFEZbK^2@tO*iRMKXs>fuC"
    "eFtb+mHe)#BHmR}w@?HPdmW+xJE_|H0{`~-u^D?H;t<$Yix=Cj3tvNn>EQTfb1-njk6sLVe#KxXlm1)=>MRFoVQ2vxs+rUl_i*EL"
    "*&18i19IH%i#w9iq&!c=`vfG}M=L@T%(&WT08!9@`WSvnMml{Ejl!V|m{h$$nMdv&!BppWrVouKf>AjtDngz`5_W#;1t3?b9{_!x"
    "h9-UcitYUHo3J<n{s0Rp@D85MkJT{lBgBVTfWPGQQCI+#4om>#3Mmla%Mnll)=(05AYdczl~LfEa#F4r+>tVOgAoph!U0@3;0y=I"
    ";eb9IfQSPoaeyZ#4r+bdy_29MRsr<Rqq)x9Q8HID6JobKIw>c)qm}#h!{f*nU++AQY=JXeLx|1qi6|H~&U-|`@VbCYrGX(2)|-0$"
    "`M%=yM1&vva0CXdO;7M#($6Y(vM&#ai?y<Vo%jCmti5Z%jPJEM5+0y1elwP-{L#N%W0A>N=dtyX4qnzak3}-{D*D<aHc?=FfxJrk"
    "6t|Ux5%SeIVxH1SrXz`vy;*)Uk|_?<odu+nA+N0N--pHR;LMdaZT{rfJy>@SE?y-mBVjOo)tba*%I}u68VZ5C!)Hv=YUpIx;pL8a"
    "ZfBIY=svMq2R03T;(*!=FYRbGOe!~R5S7j>j$s4!s}Ovc>kciCgWf^C!RFAKP~U*OJDd&l#tx_e?Y-)Swa~gRm<X#BHt=Su#_7QV"
    "Yr1e+YcuAKv?<Ir#+=FJvLkbWrMK!8IDx0cR|Ni7<YQT&zY!y-IJ!<H8I6)pJ_hw|Ac)`40<#SU2Vyv<KPc6|G=ILL<%Z4E#O5>H"
    "bt^9Q^5?C6gnhcgVas9YJHxJv`y4(a2Ij#AQD-K*$<cd+V?u~B^WQVqZNS~<Hh1}LTS0|(N5;bnn&2Kx>&>!t1!J&i%PRB>j===@"
    "o33ptFh>?pI0$HW96_mn3%R@L@Y4{|5K1B4srVJc%|WPdcM1HQ+_IIivwlQd+A)}ZMrLxoXXvIQpwkiN=?MOGhJ<Q6P}B||bp(|<"
    "LQUcF>0s<TLY3lH&EKP09Wk!X$X7=^tQ{o_MmD|ei1!XEbI0U5!^EG#<9A5;Gtm4FKhK>YgCLMKc)c+L%Q_~b2FwMdA}~P%-PeU_"
    "CJO#mkOw7K#AVR7$t223>G=1c2St3RZe}r@FeX`|kYz?D##`#9mqf7Fpy^}2fi$egY*6s_3RbC?b2ZY>E;EtuI&tr}r5GY#4@yu>"
    "AsdqsZng)5>UZvTo2kJz(O0m6P21~H2GcLTW$+u5b?n<mB#K{*4K++diFc2K=?t6|-PD+Re^8hr-*~2f{GWf`l~`3K#Cq_0cT-<p"
    "cu04Llmltjmv2T(@K|({zcOtzJfzDUlKb7mQ0A{7?t0jLCJDpRpAojQ?=sNj1lsC(_7GwXne>e9@BI(M{D<M6e>PptY1H|>ItT6d"
    "d6*Noi4iMt7VF`}X$NOj?S9ZZs|%r37C3|2Evf6E(MoSC1;^L{Gq#WC_WL}2LDN5U`-~obq}#VN{Y|$I>h??BzN*`Qb^Ek#KiBOL"
    "yPagW<7_(90)T60DZ1MJ=6<_fa<`lAcHK>P-tFRhxcx$25r;a!Z4^#nVz1KK;>?p10U%jY-r~K|u|B{MRy!HDpo{+>|0mGrYi&F&"
    "bZ3IVBHCt4aCs!Rdh1YnovN_IW$MX#Sy?g+!4K^d=Z#^9knfk{LNKx&(Ik`&)%E`l6k;74azTtpL`{W7yc=->=z{5|(So3~1}tq;"
    "VBdjWsFlGNJ?sDZ@A;~hh=NLUe57&Sm}=oia{xFo?}AVyrT_pm;4%9H;61^MfK_rkjr}##w`B{|2@g#-6C2Z+cHmi{W-{HvZxUTH"
    "ynZ6>Pe<D#ABdah+36Yebat&af`82e47@ioEfvz?G@oY7mxVFPL_{mH!PxpJGojKCZFD*UUz906_>Ov^R*Lt*ifL=3>$LXkFBy$S"
    "EcXhD62|xX(n6s?DK6k+{FRfV;(7&KpfV(*%aig?NygF`O1_zV0*&d)e1-VyKLm1m#x;h7nfJ1?X6L$q4yXT&!ztlz#81u572)W#"
    "ptXNm(hWc6_`sSG0_)q<A2YS$vfRyWE3FQH)hYZGD}8`ldmZHV&J=ti%v$5CF+y8Qr39)*MdrDvvtr%=k-`&s=2oxPeqGh~;D}1!"
    "B4qsx-^V9N{MHjU-nyMmT6lplUi4$EhJR%&c`4a45KoB^(+U98ehUhefr5Sp50X+NgAAR4hawo!4p4LiE!u&Mc5tI3=2FICI$|?L"
    "tYpP-vWRcB$`R{n$A3CvLS>w&9Xl%HNukY(o(k4jiC+i+%bD;47Ab^BKqnJSnefU4T;{CQ6!%<x0gjlwGeVHGy8Mx9T~$->U4Ck7"
    "4;}8Q**)~VhZgwM4IdigLyx?*%csuy&_t(x`p{aRy6i*4z1hkR4zrgK2*F|oa2ooG3An^7z6EN|*)qZ~I3O>K6rJORedrSX_e=G@"
    "k}SaKgFVZjkC%FS^#j@~_$_PDX`>gb``8@uHp~$OV=v$m;?jSKWe`LM76efstU9ACY-5oNvw`BbtXbnRI{jawZ-NIb(&?KIpk?Np"
    "w;DeEmpv$M7)CM;OT*}49lXR`;Af{DrSIrovL##!&*Envr_mGg`%wKd<Eh(dUBpLgn3p=9-#^gtG7Z)=rYugB9()PL)hv92?hxxn"
    "Wm7~PoOLz&)f14TD4q<$aXb%DnZ^M8X`aoW;QCGXd`vN~aeQ23&koUzyf_%WU|!mcG&^9Ncyi82TdlGy2VZv7_l1Q@M1FYN^g6>z"
    "Z7Wuv7VRs$)e{S5iZ+mCy}-MY63V;-Jg{a>3O?El1Oj6&rv{Xsm+YC(gUx^g>ZFWHcubTcfJUJ?I@%3cz<ubNX_a~u*Zga(wlmc9"
    "iYgCqAQ`n9;aO<|68jx~=a4>~)<f3VShsu;EF6=GPt9bf+zvr@$-dOM?30j>A4&8UcbGxI5Ua-86(o)Zr(n{Xzcpbu%T3i5``7U4"
    "fu5$zIp>@CngtcSZ!#iQK)gnrH(vpPE17GjpN2b^Jbk_cd^kKR4ADNY5DHr-5nv@kJyd!NHaP)9+dmvt6;>K4I^Zw%I_T(Y$H5A)"
    "%#3)S)fVtd-$Vx|Y|D3u+7TsiYxAbrFkoh|#%n%V!wieVmwa~|L>!YX%k~-CyxAS+ui5HBt(%WepoC?bQ31E1g-wX6w#Y?v`^YU3"
    "ypdWr>+Rkay$+47M~DhIYsWwu)n=$jhvVsDgsek70-K-V&UX-W)L<nQ1E#;J?z`9TO29)kcqj}HHR7RMJhhKoJ$Y&>xBl|bY96}I"
    "Lj!u~MGtN1p+h}1tH0@6t%W^wvxmm^(BmH3UEJQsol4>P#?+|(AbJLr=!Y6Js@q?H1>}6-<cx32<QsZ@Hc}B6p==feU0-2kK8Sie"
    "J#nRU5^4vlw!dkwTb_Ed?5-{@@C}w_#BbqP848@ALoI{ACLSv#9|Hu)QyH2j4FI(;`U*M;I8ZXc{F)Dl<|cWg(hp&cSly8e4MOCW"
    "og7&&dS~TU;b^ywBd;3JXU>Hl%R#Hh^lg-n38z#+HX#=K3gXB<9h3UmNh$J}49T?ub{M(99=#5eI<1wffWl_k5sLx3tnMzsSh$g3"
    "_41C0Yqh@^JFTX&3OIMfdgG>R(gtvaMcHqw&<KGb!iyKY5LU%Q_iG^=z}w+|xL<3^^q6x$F=r%2g_O-<9e50e&fL^fx4mlGuj;*Z"
    "tRJ~&`D(pbMYz1?Ee6T*#42kEZmx|B-@||JnJ}3fmG(Qggodf5`l0;w>}7$Hm0~m=&0y?2TIw8Ht)eK9<<}nGP|;R!ecE!N0zOm!"
    "@{fOZrp`a>``<=H>x(xmElY4D3|SZuINIkg5Pv=tY6AM4RDfitKXrP-Q-0{21l8owDF;`GOnzncZMg19SE{m_+XyY^bBDQR$G~I5"
    "uK?Ly-ATP|;0QAN51@umzCtG#E~b_(aQBRQ`^d`rlaKYnnaSjBLOtc`)WB^xDnsaFw*g6+gK*LHSbzn<CnCUeLv%5Sa5rSmgc2k^"
    "zTmd2$}pPCxo_Ntp;;6btm1|*G(!cufbd-vxA++zCVAP0E^+EK!sUMY<I5ew2X!+33RLEihp03CikV4BJ@N6tdaUT3cnsi*$jz2v"
    "%2{TCEofHf&Yi5ryi|DGSWu~nLaFe#i7tV3VkVgvb4LZfYee)f=C3CrX0`XlduFmo){H3NlyTJN2Xmt38^_v(_QZkE<j%!3l}yBG"
    "8j~0EID9m`MoBg!Rrbgf>4d1M@UMF0zox>iCurh;Qh;8;zCBPA-G6{+9Keke&apur2lV3rgd8xD6FjmZB?r*tfS+to$^lh50W1fs"
    "<p8_<27x(%F^0=*5X}Lt0U=7Vm23`^gW2TZJ2_ZTPHvQgF=g|p9PBD5=gPsvviVuS+M<4dZ_8``2lS+HW-#YS16LTJ-32ff?kEHb"
    "5MYdK{{pSe5}`hdVlJq67}?vs^8{%c`qu?OO=;~SNX}P`W{b+679mLpL_3o`kv@u|P{4vNQYTF=vkn2?Bc&mzM?+f)LMh>^Vakk|"
    "+N#N=2>&yK&WnI1Z9{=Hn$R!!E8dY5d_e52U^V`$gSvJSZYhSZAUhd**-i=%-PT$-rpPITF=pjI!5FjlYbS_iX1HXLrgid)$v1-v"
    "Zu#}l_02DS0+A!qw76;i#lU%aU&vK}fqCQ^Pp<*_0No{mY9IbAa8C`FneF>>dc>Um@^no3-M9WNVR#4skUySoJMxJ6(L1}()RV(x"
    "!Qp-)_Zsg;|MAbEwy2>A=x=BTh_G!*@t<V>HM9sdRHY-7C)QKozRDbIanzMy;#n{AzSf^g_4I8_+-rc;lq=86$!qnbG)5DP-8w6K"
    "{6SaD1l*2U2F6fx$2K#^URALi^mXD1`HzfX3LCX;=`Zi05o~qa*rA6EGydu=VE`o64Q2^Q0wp*tss-gQ4e`hf7~ofwv;cRnkUbFS"
    "w^{&-w97zFcL3VEg*X&x=l8jv9o?P@$S*$5kcN`Q&+_Optp!fkcoqk#J>y{@8)1<IY#}U__mgdd;VhnI`KWUY%RXr5YmE-RWgYp|"
    "2fXv63@#0i2|h}QQ()~tevpdiH-7#3?lkm7Jp$;iXurnDBrJ=9Ta+&rol)l5`M3~8(74som;i<5FuMbw(4*EPza05xKU*T;9IO+5"
    "7GvZ{rZM*-*ccpFa(=+yq`6<-`^bl!?>>Ss6V&<WiymXFdID;)DBPBuzu7k_Hb<EaPoZy15V_CC*8!v@CJE{Dw?DN$pO)FfVp~X<"
    "8w4+b!+?eL^{pHEw{<Uwv;6Gx6}R}?Q}5Z&0-U&F3Ilf$Q*tEr2d1{Y>MLn1-so1eZT;a{GX4hT3=H*i<Wg`@<BCYBX}~ALM%mxx"
    "c++K`={GnvDxA1Y>QG@z4k8BdRAd>bKuknKfWVpd(mX)~(f=`(Kt|%&iM7zP#_e;yc%c6wcEJUGNo-zlXwJD(V@W}#bx7)Oc6ncf"
    "zj<z#SFD<nN#vFw;ee$*(!(c+7SI(zA7GMmRKX?B7dPZfI~?(XgTotP1-@q;)f$uZDt;M_D5XaH2s%W^UQ$BQj!hVDyzVCKyvHx_"
    "k-o?AOK=R~nTW)WQg2j@w7Uo{$_6qm`T#|Ke$)4CJ<_*z>qt-Q^07I#oiEoLr|+FEFy<WPYkW?RKIUe66@LtUo6k><?<&7)wk$}J"
    "z@icXIXFdfuL6i-MktPVHyJjS*w68*ryQTV_c~lOuM7xZvZ;}u<zU}*BnzkyE(eGQC#$DcmdR&c8dD5g`QGc-Abagnu+sP!nq+p;"
    ")v7?2$1f#HwV2EVy<9bdX23S-ZIE+t>@v}y``4X?4=j!!D*k*(DgX1&*5?CNR1QhdXc2<9PsNeB#^PbA%)P>6XNMDqb75;3x$a}N"
    "HQc3qGJZFJHxJK{fm%e4&>39rl103-ym_phAF@#!W{c37UD~eRoMr{q-V&b!_ugYmC~wK8JG_$WdE@L~5nzdJt0AA2BcB{0arS4Z"
    "6z**`wkv?v+sxf9(;yZK_~`=BZf|=v;G76{U|<P@9Jpg){H_82oOi?uqI_W1AzrkqF`O^Z@*$_*ZBy^zaJzfrD$TxAAdxrsIdlXq"
    "V5nd~3P@|oz(fVIxWgwA_F7H*#Qe5lsx{;x^pAu4z9eRQvVQZmeSf~&N#HhH#8kPyb8$L$2!hAX9AD;J_M)3a5NqKYYTBo7rM$be"
    "I~fHc`N>Ka2`9O&oJ8+A3AA^<J7U<v)i}_vkoKMIQI>euowP&`-AN?jVBjR2TA~Z8w-cgmy^|H1d)u9;-K)fKg6hFbi}u*HyYli%"
    "eX#ii+!h<l*l^f5J!Sje$m1(e&%lU`vC}!^M1CZy`ZARtrfi<t^WLX9_NiDM<5&G%9yo-ALvlFei9^bOm^8NFNpiYpFXsDL{2{sg"
    "um2l6<Ct`wG*#G0u);+@u`AHqou~@0rA{A7_c9D#Mm69Uc8`m}mhL+jf=};X8qV?f1>W!1m_ckd1J-bnU)aC~5TW5*_wEQ&#5bJ&"
    "he!vn6Hr)OGq}+JotWMYI?)R8324rApzcm@UvGxM?;6Q~fACVnrTN)2g2D5jps&P@embNzY<<`C<m^wn0fV27-~vZ?raTfMy<-$K"
    "I@<x@HM27#aIe6HcT<g%nr%hc`C;`CNg-F9sKaU}$iC*Eg~VWW*0mX<RbXZytH@>Y*^jNP*AcWB{We5|ufQ8ov6h8>L_G*1xGy)t"
    "hxLe*%qq;a4-p#&;>yTbiqfpmS$DL*?ljBCji2cd@=#`n%)a{$?|oYW06Xp7lKajS=n6f4$L>#5=*aNdw+HZvz`dmAj3h|4!zDm*"
    "QN1vM0e>a1btsRukRvxjZMRS(UQ}@E6B&b5A}YdTt)AtfTK23!U`Y?z1C6N$^0_tAQ9l~3!JL>c8Y|`6f90=M$1@hTysakGXpRg?"
    "@nb3U&kFAIN0CihCI!?XLrmgt%mwm@e_cqO{xc~sAt^vPSPxxf1ic~0NWUH4Hy#u7NCXXa6qL!xCb8H3-ME?`TIqvf{NNqmY~%+="
    "`N>><@R?(zhG~|k!|oQ?%~$^eIr>4F&TzUdIn~Vt0`7maaMzzn6CZQkh!+gn<7I#>sG*b6JCay#;_+s^%QdtJ2~l9mHjgx8$3!;M"
    "GHR%}wAhThp_N)lzH%F%+cQROVPG=_l;BRCWr(RZ-x))0sDBlSLrQQm3El2Maj*8>2J@nDhv-M!B3*Z#^tf{GQ>-4Qv~S_oS`-eW"
    "n^*0L_y^xvHNs7n1ojRSUl@7l?q;(e**5Yrxqd|ok##^yVzb{X9D?Q(cc8};ssyQQk;>im(8;wsf5z_RGTj8#HNw)<%li9v`(c;Z"
    "nF>P8FPoD<;V)wa9MTm$q#*8|=i_NRIV>s!VZXmyU$#x=u+*IPo5QMe*m@2N5LaMqiKW$uMb9~=qs6&C3je#WZ~#GS_gvU9e+##B"
    "gy1>C@__5${z?3@$zV1?%qERtfWP|(xy%cn7lEf&?9^a}{9ncuz-h)PH>l^P&91O6+thjAVO@r<Dw5#vpAPKthVdB8fsqR{u@D3x"
    "#}**7g7!~v%344P@EFYw4*#Yg6)iAzHwcK7d(%l@=yk&D93Er_8XZdHN3bX8B_2WMZu{i0Krs7Ld9I$T2xs(|sgKnECTi@qTUPK3"
    "Ju>g#Z$wtAg?3BFC4!@oJ_v0P8U;=vkI*P!;EyCw@$PE8LMCu<+A35*1uf$vEDoHK{B1P)him1({`&#=R9J%tWHB0SoM@NWEx^ux"
    "J)`@KxgG_(1pZc^If3AP6uKSv23H1TvplCrvx1(KDk8w0u+19}_iKbxfI%$lS77uafq)?qF3c#SE+s;(nN^D;PEr(dZ@#|$i9xgd"
    "WYyeEo11-eGjeX0PHa?yyljTgWc}Pspa(lBZ@BkQ7SYWtda#Wq1L<ZZ#f@HWaGSk!Gn#I<M7y{BaCzHqaN9L*yUT4Cx+k<4hpXL="
    "#Cb&L+z~r>6wi$8xubpV2%r%Z6l7>mgq7;SpQg0~o-cJQXMsG>Y#GJ5t{x#RGCu$?NylXpIUEd8LCYAwT#hzM{JMMUnl*|!)eT5)"
    "<VI33r|zq7BRS9;<d~|39viRyO;irV%9rK{m9@<?<I;u#-JSLxT*&M&-Q0r83wUtdy1rKZHq8BNgfETSQb}(VG0SwJ))TQ>E&+b="
    "MFw#}iLRRAJrE(3oGPJDtfI1va&N3FM@Fa-@5l}~hC%)^GVPa<e_%3=xC;@0K?JpLi$vFWb8I8b#y|bWsG7v3<dl$mtW{MojNBrs"
    "x10Kiz@Uf?X{w3jkqElr>IA$1*;(D*i8Gw&0mc16fu5x3ASZUfi6BfrNYvB0XgeHjCnSLOWPZfb6X<Pw{~jK}+e>(R4sUPb?P0vV"
    "j<+ZBCO}S7<V}=(kSA|K<s@0&#LEX6^CoECq|KYid6PRQ;d6386QgVhz+VhV+9MZS?MYn=-KcaFz$^PI8ZpqH@H}SN3aNB=c#9qK"
    ";)sI*M>z*+SImrL*^fvXCrSK49lr_X51RRdeEy)MKZ)v-zJ7DsA3XQTeZTqeH%I>F&EH)5n_s_#g>#sNzx$V*zB!?Disz)yWsnPF"
    "FO^(8K!uy){qM$VT-{pb+9F=;a)8?8Ax>uE%~hQ2#mQ%k6GL}6Q>h@R?Jew%!<Yw&c4;2kX$^RZD7sg*yZId>rsnB@_;0^8ISa*8"
    "Sx;6RZ^~CkTXyTBz4-;n>Jo&~7i0Ck83yI~85#x0q13}WgbD-(DSdXRl^uTN2+5LRT0pfSEyP{}dtGR$s2l!Ikn<xdfJyWbeD;2l"
    "iQaVX3>$DqQm$_BEAvVuKfPbjXrNQsHyc3jd+7s#n)h<WJ>TX8!0NrApm4Oofw|_9N4;y;yZWxdm91<UmFvnS^GM${n4Eu?UHNU$"
    "XWF7cx_lXt`ki(QxD2>Ujt~P!;DIw7!4M~k08Rg%aS%A%Rwa@s_~$>(+Cl)P6#V%j#=le>`XG2X^z21oy~Fsz&wGV_Nlx>QTMH#3"
    "e+k$3x{FmdCmiQVR-0b#{3S3q$wvzWLXS9t7w<>bLjkkEuqZa#zDbCSUrKO13k~8}qk;$-JBD9cAme~~ctXo?@#1qRC7;w{(jsg{"
    "0RCx#y~95lDMm{DZ~G0qS_#rD8wpAxU|N9Tpe%mRe-ax9O=Jy{;ERA(vsU9DviQE+##G*!WF@7%VaRzRJR)p88R|9uISfKp(p@CZ"
    "%NEQhX^rvE3?^e4oXmZUUwQ=ku{o=RA&8njpH>f}*n};pWWXQ%lYv6<3FUZ(L550L(~^b<|MWl~;-3{<WfyUwB`mTJ<H&|Ri6q4N"
    "OVXG5pZ&`Wnr-*>9lSG)60pi1pWBN5hpM8qRn44LWIJ?Vq9_)IHbyCke>Oc_ytIcEEJ@I0T8lYasGyBG`cP@t-lOWU?eXT*o-~W@"
    "stFCXTKysALH_cDI!(4T6VHiq$U$bWBIsiNl0isiL$h8oij}agMKE2Y+t$s))V9J340B0@_W|L6g)h)UEYI(k8vL+0&!eIhF+24`"
    "m|)1u7pB~G7-48?jr4P*ai?$l*-X#S+85}bmPZ$>e1&|(xPWs%8!!WCt^-1HM-)-#ht&x6$2O9Y1d%TJ@e9!8fC7{VMJyZSPT#wo"
    "<=O9LdYdm-z~rFBi~Ma&B2+Nj$^4l(iDf&io{c_9(}(I0=tgNf4c+1ByL><*(B?pWl)zD={B4E4`!=j*B|@JH#<*HQB93$kyMWtJ"
    "<J)gT%mr(B*VyA#j(HOHU5s^UX#idU0fFnnz0q9D&;+*s-mtMOk1+~pEn-5(vjuHf`(5{*WAEB?Bgz1N@di8B*Pb_m!x3w|+wkW6"
    "sk_WKf8KzMl(EayGauz^LPp-e$JEdh3qJA&WEGAFaWI0e<9Tv!zcGLC-nn6_<|Gm3CSWe$FUkDy`hY1NT)OX02Sf(S>b}q5*Bjrr"
    "R(`!P?$9x}Kg<8VJuq|MxW8emUr$*6>P`9(iyZKsC>vq+29m4<OD~L=<tX!&4@e!IPAs5&-}}6gevUMJJ}iTL{qP*H;wNBbC=;;P"
    "ug{-sTd}fLu;M4sZ*U&TZz+x`D%jc#fvE(QtRUF4Zm9AMIjT1MKA{cWZdrg@qn<aR*)!sfkqtfI*uz?I<QMY>BY!yvD)OHr-FG`d"
    "wHx0K&HL+m=z%^`UVH8+GtFTPp{`h|to-Z;hR6*_@wA#-ux^pT0E-LWWDB9a9{J(qgZySCJMx$H=@)GQPXu-ZnM^!8Bd{*4_|2+#"
    ";Z@BGR1x|p^FJx$aep#DaJg^W?}C~>-UZu72+m+2ay}WnMqmp1&wP&y$;4cz0sxm})_O+34rjI>(8R~0cxC^%48Q%}`JSr~{-fWR"
    "4n{20pM+tLtq;iWJB@h50Wd)SCv>vz{BMputsUtnp^{Gv2n1M}>i!lZN5Ss(w4T?O$MYY0!7Ts0JN*`uqv`HrdZ&s=j8C7*B=+=R"
    "7%TZLa2$;CP_$<m^qc#k9eoH5a?C?0zN4Lu4rJ@dcb)UizJ;<o>woq);wl((o@wJv5R^Ff6L9}M26%KDeU{VJOmj$28-tKW`LgqU"
    "wF6!v>x5D2_OrBLo$1@@X`2wD3EsJWNe8ha%3!fg4C%0?U1E=TpCcV*=8;~xpO6Q`?gahV(>e(>Tm}(B4DSVlgCR)d$$h-%!>2Ch"
    "3?iRKpM%0Q=08lWF}^UyKE9TNYBl;Fe9tjYCfA_jC(b+14&0=Er2Xxn#f&ttYH<dA=k1qP+j!<We<6Oh*9)*|J~u1e9d^3ezw%4d"
    "?b7AHIWOw1tKB@)`%Vk`+2Dd>*{0zv5PcZ(hsnQ?|AtK7?irvBqyegNc{tHIq9M)>`QbT#IKR!E#<LkJvh8}FqYN-V+7BDf2w_1G"
    "4YI|><4Z#hR~ZJZzOA-m)VAA!3Jb0K{v1Y^HbBb1_=Bj@@O9C@tf*k*ee-+g6XA0%lJ=Dnt>m5CpT!CsIN1M87n6cy9slGnJ%az>"
    "nU?C7@0SsX9Q=Y}?gE4?FEt}&QeWearF!v>o~6Pky8kSOYpJkDD27jnFC~fJiXm93tMD)H-0vyx$k8lDF@OKyvsb)_fdk7??2TeQ"
    "!fi)$vbGfwwWDqE3keBh8q<dOJUL%?LrJ2(VwR57fT=l-#r*wKQiT@Uxd<o)CEfsFxLBhHCAHTK{W<M7)#&PI$Gg^F{-SRJIYTkM"
    "ZR>!JcaI*4OHCZxI;LiKr$G5wx^<n5>0}Pw2IEgLXtV*ARLp+c8Y^h=4=T{%*>JcO(VyTSSlhfFa2%HIPX`lcF@<KM726(7tuluD"
    "8@~V*?@xf!0T5dL2hVsUX#8%ki_LZX!dUlD#B?1;)zA41tM=$s#*4S=77p_zLXN`QzBJEMgyhR-8iRtn-(XS$kk!AiSaj91zm#2-"
    "FU2zv&lINEBB~C*H2#6SP$C#=<Cw-j8U??ntlja%TZvH(|J=u5ksm&Wk&!4J7gnR4|DZYEyc#X2-hv4y>yF9`SlUqxRd@eG^7%gh"
    "<QL$@Oo!SS-%O!z@|W`;Z+I%^%^NH;rF+K)ByZ1ADDwJr+Xk&8eh+3y7ULxMtfE#t|9Lt6-BmBC^j#a2vu2KtU!nrG&0or4oNgP3"
    "F<#2GFuk0yXPf@|`=uX?mW#<dGw=w-EZq&VSusC!V>G>J4xOsA0(QK=2l0gWKb$T;0T}9SH|IHiVcTXsei`ri%vsxr+KxWxLSpzC"
    "?0((mn$A9WV;93SJ_YHqZs%kDGQu46*7F(s<JHLUi`|Qfk=lp%UpmM~)dMa%QT1RHRxfl0g&$sk3?ZMtJltVzg~HAkRZs28@z2;>"
    "^sIev-U$Cv>=4~1UK*P>;y#t(vjNok#Xhr*7}#OyVKTadm-A$J*6QX!w`w2V26$7kV{T*Yj4Y;qTpQrPSq$fWR1KnqVqbv9kQ}1a"
    "$zL2EnvrU~hXA2`{KK~0E_VKd84}+EtaGuqcq1G*e_<!aFXh?2Lj!`nh#TXH3^UxSId`-Gt-j}ePYfd+RAR6m4ZWXfV-GMb12L;;"
    "K!~{m-oITNH=!uTt;V}Qy<cJ`QhndUrZ|ro|LAaa@9@}t!<_gYzpUfjrgKpo$lzWq{f$81SY~g8@5Vo2hU72nKAy>6&{gH$#bS;="
    "1X9IlV|U3JqL~=RPW<8xpI<s!d?_YHi}!HyxuHMi8>g6G`rgO%f6Lgz_%ce#9l!J~@4SWM;|kibZM-~;JPQ8BMpJD8{$)Hz_i|Er"
    "gQPtocE0yKSU}{Fo1Kc~Kd5>*3_H#0!?p3m=(Zwb0mh;Ca)2F!eepzh9Cum@yB8por72gbn0s{TME5T+jCC(2x*l~e^hMFoeNC^z"
    "kQ^3wWiPYEIqJS%{J1-cp#tx3dd9o5pNU_dEj{6CSnR{z;Cfu_l-|}l#3KFTAzAc-)5_}b&@G~i#XlpT>Ck)@VV>~Ma}=vv{OY%2"
    "bNiXW7C68>1x>>>D3`a#FU9v*H0-=H2yF$j+B?O`eoMBDUs%lVdD~HJo(=6IJ46lbi3aG|Zyk8u{Y#zaGZZx4w(=bR=oc5eX9}AA"
    "=5&eLC^>l5FP@q)L%40!b4+6*VN7$1jrW+N{hYlL8a>+FEq#~K<nzK<6iO`2(Z$WNO4=fZWd_dS*&>c6`Lm8+EEcUXw(J6j-xQ@l"
    "JyN<6A&V>6Vv&ojvsg^>_o(`z_~nK^?Pv~*&9m5yseHaiGM~qkGE&Sp38x+(3a4}K3EN{L^_gw^X2?oWs^2_+qBb5muK^_N_?Z4<"
    "<e{hccvJ1Xz53A8^!E;{s=X__g7}A`$Niko4FA(oO8bPtJ9pSl?Sc<V{S(Cs#UjZ_z3_A{{)JcHV(1G`nfRw3%>f}rh&UZg7$I%+"
    "A_2qCP)aiiJ~bZ}Bl@jFFMfIRWa_uhEcYmnsXC6@{EJ#0EhsBxv0f-nwrCF8*8NX=Q()?a0$_91z2|w_>D!jiaO8SBigmXDTeJyk"
    "I$RBkSx`F65k*{Y(a;$UMb#4Bdr{mkcU55+F~g6r=Iq$niOCsHIlkwKF-6tSII8v>rJ`)acFRtD@1uKTDpMqI1yr|0)taO4+S_3M"
    "!@iC~0^7!nd5!L!<=%VZjM<9{W<56I8KVsee;Rc~{gZeIJws+p7i{>mw6j>u__~V~zNeHujQPu~yE%x8P-aXdNP`LyiD!V@Z{c8w"
    "uxmNm__)#cM9P1#XvI<J8KQ{8UKnyqK|@h>>^qq8`xiXp83J`@5oaPQz$c8e*r<DZ5?x|+{D@<U&54s~?6&dTmKzN!IG^DsL<_K?"
    "%-A|{7%6bC&(j&lZs+%uEgxjnY<1Lz*{i_J78ddswqU-;C&Wy|{+9nh=CdR5_sckb!MvV1<Iy{oHp)XZ<=P|n#Qp|3@yXo<QT*!I"
    "v&x2<4#jk_^`OH#T5OWj9{)tYk!Ha2fNR0Ow8g4pfYBjOoLLxp|I=aojjAP>*^DV!ET6%B`-y(zGgc=r#siFFm!A+vC=g}&3*n_R"
    "<b&rZhJEMpT?QD0Vk3A1cmUueOVO;_XE49VC+({*wH*IEyO{s6us!*VuN7GJ(E^I@Spl}RCoTen+Pc*Unt^y<{$=iecv0K`usLzp"
    "e6ru97<jDK8tf2@MXCG^Z7|(;Quzrr$o{8D@{FQ%{cJO|Z7b!{Mn}pP+9}G5^F3a{T0;d{j(?y+NnNRg+xKkA*p)1*RnJP|ISTn6"
    "2<m^^J9neop>(B&FEyj_OTOYcZVR9@EzS4iN>SV2C(UiNgzd~PsCxPSoK?;W=K0Lo<!^lTI=^e?b;CWiLPOk+e^@~(c<Z4%<^ZOO"
    "*&ml3LuvUAy?fn?VgC~fPQL3@r0)27Ru12xgsxkQO|5)B$9v^n4u$gl97DUd%3aFqm}KS73sY;nn8l3al`Vgn$MkE5Y9F2;aV?U9"
    "I69R2>KLBZj<HfPUnkv5YtQ-oTHX)xo7(PoDdXck<$Mp9#ygKMjem3n9cKl7TR~zX$^sA{$6ua9wI3alJ-Wx~xQ|IYAG&_3b?<YW"
    "$}vf(3(D~==lK3G7@%WHJ&Pp=RC{@Gu=SE~PSMrlm#TlFs4iXBzbzU8N;|G&Wv|v(3WeBm*Z#hjcdfH%yhiVQkJkL&0HV*gfurqL"
    "$iPwB`Oi95({uDdU&qqo*GCuf9vSOQijVuS9b~cR{HGjMtMySqJxnuH7+JGLC&e_)@K#z+>qR`%+rEG2C+u%}4=WB;T{S+xA05;B"
    "X$CrHLO)y1y(5Z6)j32mABBqSuq8=fX7f=N%Qo^B=;vhc2piODzyD&rp?<M$K^3%P%AYz3{S)IwJw}WQ6>l*ecsY;0r)D)ehw6@~"
    "?LB*nR-mw9u6kI)s7$rGLlv}fH0PLhFU>VQ95rZY3w37ScCweok``VmYro6ILTR~<L7?)$?ei}l5zd-g57lH@=P&QEwyftTB0GQK"
    "0?lGSo_Ti<QFO{y&$c^7n$mviP~#U)xp+pVzHrgGw@H!E@l=k=2x!@h%J_IjX2^D^bo)FyF@GuB*!b477$@(D$$Ov0>QO<d$1nF`"
    "$D|@Ui*bMt;SB(&G+%bwA^e;y@uQxGvpvUO>d;2ahxgDYbAd&Jxw6M`jA$9z{-u|Psqo#;$)cDox&P3TumQHMyY@fxuy%$ab&XxD"
    "(P|e4+xO6fYuSa3mU^@(rhlU9`}}1bhT(NueBYzrT|w*u_trnEZSf0RoxixNvhT(TV4%S=b}A|gV~I=gd9L>`gU>^wDT8ttdZ{^$"
    "Uu1+1EA}`l7-tXhh>1?21~6LAbsH9TE}?c-oeizWmKq-yU(35mSaCJ+b5fPvK2NuPPQ<XltUVvJSi&+wAth`knq9GS+EI*Kqbtbf"
    "<O)zF=enBntUie@b=mE4dFM_Viqm@PSL?QQ?`N_<Xuu4+Ahn41Y4o&R!-mCu27^d1ty1%8hrL(EZ2z(jLm@q<P%JBvdiAztcW$HC"
    "oTr^wir4sOY~$yoX7G>;=jum|H1&pknZMkp1vTEa#&4BS#b{AvQVZwvbkcQpOK{SRj4-gwQ(;FdV$#JJSRP<(P^=`^weq8!0H*f_"
    "j2bi_`MbU+!KXJtrZa)|&z2k+;b?<h-vs&w2sRl`*9Hm;q-#*`dN=skW%3y^s{}B)B-oSby+4cGB*5Np-GFTXbPwWUf-KE@4NJ>w"
    "ka6V42m!orFlK`;#!e3nhMzZpjV_aQ!?7g*oC|5!?feYQjtHtjjfUTXgA-0B>2Y=BvwZsz+CAvt3gweK*uUeKDEg2yshT^J9(qX>"
    "Ue4#}Y1WepG#KU>mmxjPT-#ASD`_K%Ce0BQ{(G%$!peKk1j0$fH#I<v#vsZ&_TJ#a>MekCKZ}he6lB)OO3IUn(~Sb8^KHpJp@WgJ"
    "RGUva#36ek_fA})O?;iMxm!un3HGVF*LRX&+3C15-hn-v<Co)okWTV_^zn`N;S9)Mi2uxgSjqA~xD?x}1GINBL&2^(-lZG7txmjZ"
    "G#jV#mn=#RgEgkoFj&P;qOi6%g3fzb{)%lUYkiNV@sw@0Sdrz-&gb7Vtl;%8<9KmYoiu<15t;}Pbj9C4I%X=(#+wYV7xB63eU;xA"
    "tbtUEXlZx)KJS0{i`B{0tmQwhEvv^AZebLnddW5e7mZ)qZbgyTzki`3Eo?`$W_N3=`6*WHlYKFZ5s^6#J+|rCJBb;y>f!ffV`-sJ"
    "V+9%;#tQwi#WCupTj<)QNvT_f9ePN(Wu?L;pGhg=iHKs64!A}A)l+GVC}mb*-}P4jec)IZI3JWr=*hEo{(~rV_n{ss5fg!C>_D}^"
    "i7rrBjIEFX&GF9rSKy--gUgM?dIb6g4u2?<&mf9c4SPH4vpSve9BgfOnS2H@4=gA$Hb-De5LYa0_kBe?jx3+ggYGEo_29(mZ`!(T"
    "ZET=?-({56^WP4JU5owS8DK^`QD@8-<VU$RVo&*gTd~u9`Ca)@j*t%SA)SC{?Rgy$OTF_bfA1!p(zbYCI)S0$Sm?yLYOOoJ>}RNY"
    "<cjSC)QVQ6OCeZQ7eN<_W}~|5W(+OZOIuiAarCuOw;3D1q!h(97IrM|Dq)<7U$W>!HSDvkw=GS%c;5_5Y(Ex`mPgn$&wrw}tX}HQ"
    "!+x4T7WTnwYZ8^G@7{xHd-m#()zdh$UPy86ZC94;Fpl=R@dSm6j2vbJe%>(mPGzWt-cB7~81b8sg}WtWqaFW0TW_{=!LBohy^F8+"
    "2ehV^lsgA793U|e2S|_se*f1<vx-G>o%7!<Ee)-aqBs=Y8lvM9t}O()W>~&2L51`z3BTN64K6OWgZsVS8qD9^&IllF_MPB10Bq{M"
    "?J#%@Bm>|tG=a(eXN3*<7Zi@f=b+m`ChSi2Q~w-*brjDD$73G`87LSJx>0mL(O7cFC8Cc=cR31nhT{;?Eu_os26fcHZ!zmmxS!Yw"
    "bb$a=`3?iGoToM*51O5=VGDO>Wno#MI`la47bJ`cx<3mIVK8$5j3+M@FhQ<)!<Op)9)%r=W7P~8M?^8ZNV`8WJ;z;R#wkr3-Ek~?"
    "CA_2H%T#C89J>^|Tz%Fot$}xRqwNN==&DFu%TWwVuLiI_u1{<5x^Z0<bCftiWUc8HjNrgg>~5&qK!5$23NAsAIPLCI46E(xBC-tr"
    "&PA_<)YITX5ji(lsP8*qlDs=Rh^jUH1P{iKI(Oy?e{*)IR{ZtrIj&l1rGXBA3cqVRctp9LkYc;K4J6ag4`3LF-+?UV7bWa2#wZiw"
    "+?8_tqpcJJMB{Lo4#?1$t2FJ~A5hq1ssUUD-ZWHSelR*N2^E96<B<2v2wrXUd4sbWeg5Pea#n0$2hZgVs1CR|m(9?X#_jPs*kV5z"
    "{+(02bo?~3H9t&r+3~YraYwTOxcSI`XI5qND$2xOY&m^A($3DeXn}E~pILgK)@D`J{x}*{7o;EOq<?W+`f+Hgu1-HrP(SWbyV!Qq"
    "@k7oCXyCU0zzyriLF>nL>&L09x_kXNg8jOPRp+ruJCc(=7<&}u#uok-qE&PWNzLjZ)E>9gF%E9`B0k;H(ExVTw?7k-%o;bfr7AHB"
    "yQT5zZ>iH!r>9a`Lx3`ROMnY=lPP8XN*fC3{I^b)>49WWf$i^3=>vR#>|)Goyc9#kjwf~T(QC|(#H}z<(GXgl9SkA-t4^6JSbkJD"
    "EKNK%Qsl7dq5{qwG%)ISv@KV52i(gRae!&hC<YCgIJt5#LD1khqoRr2JF65EN!zF7An}_s>Li|Yt#fy15{FnuOo*1T-?EG}lJR0N"
    "#!)dO#9&}NB54oomTuk{ZurEDQpIR`B}d#*wla7MO%<;9NMKEeSc1|w@Gjc%hVI<l*?z#dRlCaY8#94TF764&MQY$_rD+&G`DOHQ"
    "eZ&pUoGO_9%EKQ4f84ID(<I7+F~OI>4|+e?A?|U0U}UB`Gp*D*Byf_c9zp}EjumqkeHdlE9={Gb0^)$Ti9GW+TVox#(nu7%VJjF3"
    "v$}Hx6oX^7;5MG<CC3(6PW%wD%PXICT(bNE0on00Amw(G!v4Y#(s3B!9wiun7bc&4F?0)@^RGGXoo{r<?fyD^rCyJp2cf%wN!U>z"
    "96x$*_If)Q-uq&9W=(i8nEE-C0$jv|!|(#=*&X;<Cla>#S}(;Mn*f+>(X@3`AB7i{pcXvgLjXnc2Jn)J9?*`_dktde*a8;kB6~1y"
    "?y475Og#YQbF7wyP43-UXXbWUFrxL1v>LXUuo*_?Oc-hU=9}-yx#kV%a}AMd0!BQ!#b)0%r{%te1XUfK##2NO-jm~jOg0l3c7kKH"
    "RAiLtg(y`c9o!T<064O5&n<o9Sx~W`gl+$$IwKQ<+tRT>ZaF1T*1nD|1m9Lc??8U59nU(i8falr>pk#rGJ^+Wmew3^5!M|#3*eEo"
    "B+%SydLehw79$%W%t>sd-U1e-g(_$Df6M75rwJP6t%;Sp7sfY2kAa{#6FV-6uLpU#>N~geT2FcK6iV=x*`;YUfbIy+1-y$eTyC2F"
    "cDULKH3%G}Ac3&jTQPr7#}iQW?^rD4oZMAzx!d6r?Do0bV%upVzq3!xxurV-Pyu76U4;wTb0B)(P6pxqyd5ls6YuCPKpfcj28>NR"
    "It!Q`Kh98NN5Vw>+s^_lrG$aPCGjHz!ziI?!QN1?S!6-C@Ow^JJQLPb=t$5y1gsJ6)1?MRSvk}ZY7ypIa6@3Fq&hswllNZtL4Ruk"
    "XJNDmoERGk&oS-m&fWXeoK|ua{}H=a_^YtFZh~n#!H@RNTjmY0r8pQsOpoqhSM?`iu?7|Ety~hFw8~+tY#->V2Fs>flTHtcOpBZL"
    "%z(!Fm&EN6EH@|x<cGR)AO_0B%^{G<QWPy*QwlT7L#v!*^8oA>r;#}dWs3=!iSs31tUtI86{z^V*#H!UY8qlX?E|<&h>AU=VhO8O"
    "5<S=FAr)(Zlok^YhZ$X=aB$R>11AC9W)H5mvja{p2tFKh#4tgC=K<3?T|yK^8=fOV=%s^+Pkc+?hz^;Zt^#;#=`LyH(lm)rX^jmy"
    "{8_s-XCyBML184|b`gE+;jZF!q<6PH`YOmb=0H$sbP4escmoN54X!5z$t@cIHz<rT+<+r>|LxVO$43Lk%!<v#AIk(>b`;In?#9fq"
    "IS@V?e2e^}5V^fVJi}e@OHa|Xu$3`V<v@<E9I)X+YKBLYC<V65lK^U2$M%~C!DHWCYz_=HS%Q!zuAs_r&?=X>KI%CFH#70P?gapw"
    "JClXyvU&hx_9f~MkF_JjHB&C!k#uzV&4eeZOa6NYwt^zs!RTgZh}<usz<DiP-Z~<vxHBB@g-nd_rsFNM{QR(QOI*NDj?Ip)91Knu"
    "3*aFfC2Y{2@7A2cuB^(3EO8rf2o$@5VqI8pBb*}1ak)N)7qZ(75e$6Bg$$4Z)mh<<+MzO^3Kj@`PlO9h`>;;KG=Fr_1X&3fMXJ{@"
    "BNLDxOz?E&^fXRJjHVW`ykQ@#py>1;@dVuo5~8t1JahO``(*@b84=K-^$%#t7Q#}JP8Z~QV$=qDLU&34-r>tO0_^jIc>>TlC65P8"
    "XY0cIG<Ky&?C22!eMIn<>H@*FrG{wmyy|C_Vz)<dWa$bT{JeXK6yCak%AsGl8QfkSWdp-QU(&0;7Yy{#-)!0^q!}!n3>Juv?y_~F"
    "qYni&-Z`UQXR6o?^8x_1N@dE94#B*hRTC%Fo{hKy5z{#Vp8)+UuMptVY9o0<alT<6Si(xn{Lm8uxP`^05N=_ntm%aTb0lT}h%|al"
    "2z8h0&KVHJ5*Ra#^o+R8DGB~sYb8-oOZc7DO0ar`fxRFOiu^p%$GO3Ceksy9^rS+<1;H2eG9plGO+iq!jL_w-U5dRcV6-FWfOI;*"
    "Gk`Fb1EL?mga}F-wu1^MjqW%AHEg`17`&2weGcGaW(mE#6vP)^$qEf>WJA5)u!(e#dx)qsQs&57>?TodyWr=T>@FO*mFS7Wt{Da1"
    "d=!H_c+UXJGN|-oieQb2SAbF)ixyn_De!shsxuPx-xUX5Y!_hssc5FKo{z*EFbDRG3F6&|YvZWl=*|?bJ-|)gn<LFcLNIuD)HE><"
    "o<#k3n_SOXqjXdl^|Tw77X8UOG^G`oKCRLfQ9Hp}JTVntJ1?UK%h@OfM;ssAJJZhi<M3L3=Y;{bdax1%qP=x?-hwaDApO!LLV%|w"
    "fsjm#1-aN%RECk-B;|OB2Ke_V>Nhk{j>^r}oNTa|;)EA0oCcAbE0D}(Jq&-p#I1?46JIbgz7t<Cb53erP)jFI4tnL|c@kadW5Z6U"
    "y^NF0Uawmc?^8(UB8pM>#2auIh+Qcx4@9qwt-MZ|>qY#wQFFXC@-9l0Wn9qQ`Q^HZ<*`c-9C3WzG-o%wgxpAMZDl0rOq_JtFlttd"
    "rGtf$!;%2U<-2!*d-A(+6`vVzz#}=VnVt!V*D3C)EqZ{RnwX`I(<<Vf`6a=om9vulGV)&QjPQ5!j{5zx=$W}o14^I=zTb$&_Nb$+"
    "CQfj6hR+cWoCZ!7{<UTS6#lh_92Mw74VZ74GlDhr9PPxG&^)G84OO$Z=KBo>XhR{z>A=Yb=6QpIWc=6RyK2%&*<+HQ^pCZ@TIv)`"
    "ON1v5Mut{y9!3G?aBd{fCQUHCqfcR_nDDE5!Omf7-bS)t2tpghU_vowZNOu!)9B%pUV8%*tl_*7Kt8xM@0-G^?~>>{yJN7+GL&er"
    "+sniZdkRMNjgQiV!drvG`&2mkn~Wwv3Y7qwq8olR04R!Wg-F!xLzMHBI(`-)>vU@qM7ozDOM@6y2}rix4yD0k&~2O<fLO8HEF697"
    "3Skc;aBVRpV(+9i5SOHjY`{3lZ_V|lc~pbDh=Rz$HN}ms8c+edEZv_p9^*~h#i8ISGM;1!x|ouk0JaU9yZ(%137TJ1j9BDD0Q_20"
    "kbApao6{<wr!|FJVUAcs1M$@xqqPj`1N5f|p!5@3=_lyYZ#bq5)I{;wvsOOt6qTM~pCrKh3H$UD5b7sX)V~FhYI+d<1fKd0NmYVX"
    "{e-dl4RBRMUwKfh{U3zO`U#}<6Jo0d-}(v5^&7D3CzRJukguQcUq6Atu&dH8_+NrT{e+A92_*FsVyXt8`Uy+*8?fppl+{m=tDo>!"
    "KY_7+LT1%qT6kJS0zsji!oXRyIbp?X!k5JWJFKHCBT;p6P&mc?B&VhW_1aSEKmjSV`*waGO!2M7dU8-c`3>NpU0j#l_g%~xRw8m%"
    "U|%=rgqs+xo-owkcL0R#O>=q+vl$`4P$v>CkiiYAs3vA0kekde5Xi~HX%ZJsv2GebaXVwbfU!NFWIx*6$=Nv4IXQu*+iC115V-uc"
    "z~Iz8ydgP4#T^6NrnqD4_EHSTQ(TH&*9t<mfVJLs8Bf#toQyjL4!1p;kP@Ek?Qg)ib9$d(#dne@JO&=|zKEZt#X|fm)v>2}6DvO7"
    "(gWo95THKS>|l#&lY`-ILlZJfG3*1s4mh4UlgrnVaJ6-4TM{qj?2@B{j?ihN<#^&dIKh4ca0ro8PB4rZn$8bE?$iChL9(fh4k4ps"
    "v@0hqu_0r2MEV9dqf9j3Y*7@{Q~Uyqa>Z6CCp)l9(KW(`xk1kACe>Li>M^c27aiavI#cLpbB>P*CxDQsHfIdsz0e{6Y!4WHeoK@9"
    "YSAe6t~~F|@jG)6Q{O*&R$Mq_q#XRe4Z`SaE_Q8TB$2_b5INXsehOf45Z}SkJ7UXD=_q0mcmq%;i=$v2^#FCW`XE17d|fF9R?b5S"
    "kVjJ;_`!RO0DHvbl1zI0iM!sV*eP2MT)gHQ#YDCzO!Ac=s=tqC=RMnCD$@NR<D*@yDM)=+&dB>^+Tj;l2E&uAgX>tme#4Q#UYxm4"
    "Cm1$AdN4`R{sybv_1u70;4AigrM#I=fO{kt?=tEJpzp3NcG6LiOE2j)tV5#MO|y5;(RXk~?w<R=E$YdHcRhuAId>EHa&Z15+!DC-"
    "in<J2ldks)+!E9PJ{qrux6BS&b2fp48w$~!P8;0u?lRF}?IKp&6DLned<PCudWe9#R%?*P`<goQrDOIap8+$8q*=Y>!1+KO9lPYf"
    "Q%WC&!-BITP#^W)N&}ID4f~b`n&{39H&~~szOTL5lf=%M$p&+bEY|Xc;S^fm>A~A7r<JCkN)vBsK&Rg6sDHF_RIu8JkB&-_`YE&u"
    "mzwCCh_}4q8a!D93x@q8C^76TxmvJTdf`DqD|ZXjb0^gSt(FqrNO3|im$q!=O(zNZ9w=r6bF%2K+XX#3<U+BEr-h2eC*U~Ns^3Cu"
    "#l1mJ84$h{C?_JMH5nAY@reH3-%n|gkLZFy2Z>Cpo*L~bJ{+xB{{Hl{kJ4&iwVx-va@}!4jv(FN_R$Dr4_%%Ix44NYCo$+w&Nj@i"
    "M=t?TMlY7?L)PG!OE=jjPM(}dFel+~@YG^Yy0LgpFA#G6QDV@wV!tg9nO+y3Sa-^SvtKelTG3OcEoQ2hE&;f$%PnOW{~7E8S$A_w"
    "yv6+`w$ZK)JU@QY1GWz_F>qSZBD|xx=g{9-?jMuA$f4ZgAcMqg#o@<otfN@egU(a7=5%PD={gc0SFxzaqPuve=o8~-I8R9|cl^nZ"
    "w@`PEPT%aexZcP`VZFtxXWf4*_WZ*B4Y{j8N+yUH3i=96n8pSwEpH$;Amko;D&5k6Kx&>;)H>XqTs7d^E{_fzjd1TM6UqjnSapKJ"
    "HkWhKP3QO=oH%RnO^&)w9%zVxP|ojEyIWqTvi~hh`zF5*PnwiPKP5qAK|M#kSk!}V=8?2Mas50eeN<iC{Ua}zB%KKU`IcG0&5{J3"
    "_-muqyY&-434g1rfo$<9>H_Kx-qPYI02&M+bE-aZ)`V*SSuCbd_W3f_pVd14r0rQ0Q#~Mgg)>35z>b{w1Plh<T4=*&%cWzU^JdXr"
    "jNcGDJRA`K417z+VL&RIcv$zj$joyRriRArGP&>7Odp1)ZfOI3*=|{H&0>+f&}vhJ!1T@PkoE3#{qO537N5|4L?hL}5dvey#Ed%G"
    "NK1P|Px!~5_uq07=Z4;8Zo!DaIqr_qv0*bO{im`{0{hG?O1t+d)8kUl6V>>+G~%9VZ?P+$PuiqM;-nLj8zxJR38dcN#EmGI7*~7?"
    "&Skxqo+zj#thIfXp$3X#@TyP@O<1|R0oH`svVVBK^}{gL^fAp<Ck9Rgvp57q16;4Sn0t?whWcUue%xsIhlLcLaVLzk-<q&vehWWo"
    "X5zVXZeT$p#%0)=LyhJw`i_g7^uy{<y;%dfr_y1{_moTJp&HyCN0{fuEhyKjIVPfr@S3!-^{uzlb+0chf|}lSBXfPd7!CdP(PEO#"
    "kNWH`IyOG#_$qiO9J9LoTuv^+ODkU|2=H$6gZ6Syc%7C0b^WE+ru);Ja>6%{yVEF`vbRDpwM7qeJn-jCAH#m=NAZ@NQFD~wN%JV5"
    "t#~oOL`gAeVeBK5`O^|Uyl-08Uw0>a(g^_pL9{VocIK$u9bt3iHUJAFS@6T;YWvLrdnLI5zy?j;1+XWRKLG63&NCyh>6dVDEt}rs"
    "Qw39~<L1=>2|vCH&`_OThHx~Ac7TslZh%`J*QWr(@i=Wb#(jEN@oz$`0beZG9v#=tY@5VPSksT{m`{XTYVI>jF`Fty8poxl5aiof"
    "N%alpIT|U{CyHhcJEG_g>Zqd_PnS>LEOl&GMbqskF>|hA>?5}h0AuWMf}6QmPzOa0T|rJ3Q)?&|bMRmiM|#mk4@{hW`YAcSl@UG6"
    "gTB+LPiy*a<ald#eQAN;fl2gY7`D9iKnh&}2pPKeD0zZNtn{Z@=N3{3r&!TaAk>R|(i>T~X?nYU)bh=f<)m{b<{DyPxF`)aa&Br*"
    "t=223HWa%jm9);@5Ms^!2yEKIkFA~g)<k+Sw=>h_ubs6@f;q0(#mRSl3eaMAD~h?OgB#HqU3W`$u(>zgpc@H<5^r9Dje!2HJ|Mkn"
    "HPMT4qKY9Fmy>ocCW}?<;Mvm*)9)avqxUREom=*z1>L`q#!Z=Fj#xd~*=8c6FDOR_v^#c5L&zb&SE=0gEkhl+2ODS?Y)>Rwse_Te"
    "Pukh$M^D_Tv?vabmRUT{9x`mM1Mlg$+!?4ss`8m`-87dDXBo_!x7Oy$D+Dkp5tAPLPxZeDutfA)s&WqQDLL}y0RQ8y(aZdmGt(O}"
    "BRZrSdn>2-zBP<TCgX6)JiT~O$#noO&G$(s30*sIpAaQO)1qV$Z-}%rAy2JQC^PHGyKD3$M4cpRrE$Dy99%n&b16W2QRHs8sYk+k"
    "ErQp0QTX((H@nl`mX`}+)yOZ8PVaK)LXeZNuE%x#q$xwpXs^?YjU=}qBu;VH(G^b@dii~Uvrz&=P<JqIPp^rcZb3)BVttgH*7CA!"
    "r1L%f2#&n2i~-WbvsieMt-L~D^`Rw!??FtjT@<k-xGaZUqrhayW$CGPknqEVk?NRXaFIZ<o=yeP9ek$?XZ6hme$eZ1L>M`2pyFy<"
    "KD@}4^VUS!2k=*r8>eBo##{qKELwY#OCfbRPh!BDp|<C&xYbFkoXw$0|B+V$_Vpvn|67_qBi5AkEpyVv)XD8F7DGNBIz0F}r9u6c"
    "dH#M%NBfE)&?g{z-SeD&*GEooJLLO3vFmuin8?lv&!wxJoY4mOg(&tU@7oaHM%_7UmO6N~cxwmuLev>00k`{e%6%HelHvBN+BGB$"
    "sv{^^)KL!H9;3DT9n!?o(I{3tc%50$M_2tQ$gOLQIXLxTBtO=`iaUvJz)6n=7;;Gb&M3veTZu<P9k=}9d&Y;b_bJ6l#k>a)S-85M"
    "bz~2Z*^$8$Cd75AkXdb+HI;}#4RKL3@y69gvnJi>d*?+-7lkde`JF!AwAJ6T$OlHxE2n~;Lm;w)ng;sFD)#-3SVD(~_|D9Cpf^3="
    "bWso|v}eNdG(`0k^8?eaEoThY@f=WpH30F3OdU^pWz*DAyck;>D%Rq`N}H`M>qg3@W?GtUS&cot7MsZ$^35GNDb=CfS|$=xfIbde"
    "_Hj2~@NKtr^lf|)$!la3zL&#x9+uy6#u-vn@z?K7d<}DyE;*2V$hZs)po)Q|mK{++ooK))-!f||5FuaAlkbHW9G5Kr(VB|Ai4M~!"
    "(va%_c8F6km;psG1jCcR!h37t2~dyr&Qrd#61syXaV`LEFW9^=ma7en4A4f~z06tpGI|RpM|+71B0I10fO<#m0bGs4^e$mv+DjOl"
    "Vow%1PYb9R+LO6toYraY8EK*S%65+kA3Zzj&>iL=TXWK_yW#Qap7yklbL<au(G3@Ex=-k%t9a+rs?YuQ8^V@F9iZy$r#3xGLXH(c"
    "0SNz#UOzg*%bYfXk+V)|fZ_N?Iu+=FyWp#=oLR@Sp7K!y9@KY$D5C`2y5FJ#dF9%H23{#~(l_3RAa@YBXv@!IXXwKQnc^!WeAJo6"
    "h2)iK<ZdMamvh-kVs@g~EIB6~%gqD2G>y5IIprNC!JL-XkgvaXxxi8bF{e1#ykSasY9js5J*VrV2(`INYyC|_%S^0n4RVyX7q_6y"
    "x%nM#|M8|R;@gY0Y81nnlU*V7Ke9LkazM3)j06ttC|*}t?3NsSXSPC6WB`eCDx*o@D#*5yb#B_&zN?iSIjB8li@`iJ>JXveDU@%?"
    "g7Pg5tQn{VhG7s$2(+z?25`)jz_xq~@ph1(M)WIr#r+fm&evNmu*ktia;5|p;xQfoCOB8)IVZjRq7L`<$$KsnH)4<SLXHMFqbqOC"
    "D8?CW=`*O-Afa?z1)8NR!3MP27>`yPBuxy)t~>G6?SezA&4;Pd9(~LCVX^*}CHW~PbMdzv87{Cm2LN8F7$eQ@vO{{k8{3<nj?n<{"
    "D0*>6^ysuSRDNXx-A@F*rEB5)6yx(qfWkiYJ`Ha|n<`!WxHZK&;GD)yy8`op_vzBDiA4BKCRnrTJb6wX=7DEB>huJK=112qHuoNW"
    "*z0J=!}nVI8Xr|1IPHe-=!lTToa?oF9?c~eMgTMHnOseL6c7};-r*A+IlDAXKnwA`s|=3l7AwzB6hoL7S(V?O-(jR1J#09MGf(4^"
    "KfwJ-%rb;?O5fn{t=R$Kw~8S?j7~j*+JtBA2@nkKUio-qkIJq4T{|7Vp?z5KF3AAZWSo~glK0I?+<^0zrNU_?=hmECCK2yBZ6wyY"
    "PsSM0=JP}=F6Vmf5~Rc*xKDzvwDTlpN<;WJ?RX?~N=|`rX^6k{hH!q>M32zbl;L|!YPz<(5kO@maqwdP5(gTdijh+2!QS(1<MI85"
    "q#j|lX9@;Hgb+VY1O<YDH^lY`xc!u3(ZDW40Oz3CG2k5hkpk4p=o`2i35YmvD-jA*=Ysue!Y=691Ly)h7&vA4qRPNX5VHVahIg#Q"
    "RnWa~$h$~9^Cs~=03cGZ8gN{iHzYJ6rx0QYh{XJOF=;Dqc84n`-=$etL(Zr`7Qnk?jH?dR1<4elFOahH7KP%dqPpSIImdr*DMA}h"
    "OZc?`X`{<)24(+BFuw9m)Ov@LBN+S^Kslb-GEIeuMv3u;M32Q>(MLp9m(mUdt#^4R5m}GhEdtN}2xlG=S2x&$)cH7C>|=D~xQYO1"
    "BFB{n6g?_r66Vbna2FCiS6@JZ5_KSCl{#D#A6B`oLf=0HqrcG<eJ6Zu&-f_=dXO$~Stg!DRF6i0?J|oMFoI$PQvMA?dPm9^4y}r1"
    "y;F)JB9Riq5%!}f?9>IHzi&-+CUO)%K>6wOs+<zw3g+`3<?NwX<0)YQ+_DtdVeW0=kpPDFRnG_t&<k|!5qevAFJM$YG|-uW7MO7B"
    "Nuv6@9b%*F#akf$6<Yxbt;|YqBIO9xzlB4BPnk9*+yS&Iu-aY~;$JYvur60*1EBi*W^Sj(Nr0!pTQK!wY2cv|wmv<hApo#U%fcK5"
    "CK&$~bz$hB-JEy^j%WqBIO1M$O*2v$)a5H&=z2g>DJP9GA)|_10J=Oo-IyH`oiR98m6EOUy$gm+_%~p#;&Sku_#OZ-M)BcWv%J`Z"
    "GlM7Js!p-s2KB5UBeM#hI9C=0B$ysI_}(n=9hMUvKfOTh5JShWE8x_)wb=6{uhbDONh}qMy#-jwTFZ3+Cp9V${1i}-w*+?s0?@lt"
    "z#j=aA}d45&^>&G9Q-6RO_of|+Ivfa{8>-`@>Oim0MfODRXBI>oL}NbPw2WWc(n&io};kg<`G!ibCOrjren&-Nk00bd1r&6LRx|F"
    "v?C-8L7hrS7(vaQ3PN`)2wg5QL>@~LKVZ+vX_OpePtQ&(7X56s17PG&;a61e0<*4s50P!xt*A=kUHS4V#}p?sM4K}?TW$|^4O{rm"
    "5(w~AMzcH>VRRNbDwYT1CVR+-WUCTaJ!N4MoPi!2?DRrdhWGF+;42{oTP~T2ZS~~y=c9Nh=CeO<!5Z{Xm#6G8H*i8i0EYyil#=we"
    "Y`XEODKN<vFSw4VGf`}36wTgF&M?g!gpi2)Qy7hnEV(O}DI{o#nED2I=?)19mGbW_$ap?o#5jG0e%g~eCR)KOkklfjBY3GlF*;bP"
    "m=Lh!p*0>g(Q^o3ILr3wh?4cnL<G2?vlm>@=-;WsxTTI7h!%mH9ViSbC-Oz}iFt}N=%W%T)cX>%%+fQ<%&O_wR3|0G-v$|pHtIP^"
    "C>It_Qv6+vw<z^K#c=?#wsZbneL!JqI-F6D`RZ-?u9~>1yP=NtS*iOhrt^G#hiZswo|W%%%gGR@1!%sl5)}Ykser#}TqAo8wpggr"
    "PW$_IcH#&#N2(j>!{75J(UYcvZ#g0EwNotI?kRR``c9Bh=)|StKSk3OIe7&ZeH&iM(dzO~M61MN9>wUY_2fRJ&V%Ve7^^``rkwZv"
    "@gDd(-il=%8`;&eZWdd(LL0qaD>{FXUp&p?X@85Y9_(sM#NEztFD*ex5}Vp{az1yeIPWPodlz8UdQ-2AJmM47%k@daYaw2b@;%mj"
    "6M5DQm4EKU_(WCE-jQKk+;&gJnp=D)$9Ynlyq|P5aD8bYnv66JWX`A?pc)RYSuFx@&FRJRaA)w5Y#>^^1ylTaDwcFRrFl%bFgDLD"
    "wv1{ZX89B|dd89w+%R*}Ap*~nu-ZebvgdnOO^i}(yOBWfg)m}}3=Uh-C5MojrA@_Kj3r<wyx(7g*RUXgWuZ(%`u<mAjwt4d<bh5x"
    "P-)e41r{NqHrPQWk~N&rWmN?%suNBkZ<>t3J>3#nuNWw^Xumb#J};1U$hkyy(znXw9exJ^-%yFjNf#wpjJ0$`Izy2+=D(Re&-7I|"
    "&OAV9Eh{r9JY=&5_XHWEy)-Z^p}sLedX=;k!%*;cv=t$6lEv<Gq8H8Lo@xq|^Aw{mpWz2aQZm<r#LB7D(~Dg<V#9~EUH_L^0y2aw"
    ";U;n;Hb?Oom@Q4URIJsUR{WZ7X&@6T46;0;h#Qa2RZJZLEfICzw3_;ITKYyX@QA`NoHTms0IE>atEItQhf|^k2VJ`+5{l|0?=RZ;"
    "%b}+hgW+U&niX5g)ym`pG4F(rOv}k%bz`tK`H^v#cn$=7bEL8RnQwZgDQDg{WO`rD&IE$V9_Qx}PR;imW3)t0A2p|?loWs%@)!UL"
    "hmHZ3MCP6oX0kf`G#-63eoP!<+KX!MR2l(0&bG>aQ;xP}>{A#4PVFBns-PgS`_s_3PgmZeJ4X!fa18~{_$Ojbltlw{n0hj}IfT-_"
    "N)C;dTcUvL7yzawLV3VaO_<_Xjb|hdxs0PxEEDBa0#h$~z{F11K9N+Qi-^RHN*bA?fF19fWO2a1#_uY?MI1r4V*vuK|8NpxHLw7$"
    "f(6;!y>)4dqZ@n?&s#$8NZO3hJC+kZaaa*Ip@sv=QNSr|RRy+!xvk^b1LNxCBY_cTjzaLjZrLRx1Cr_*{N=b&HXwD5+hM~4QwiW8"
    "9mQ0^78f8qw!#@@EBNCU@E+=UbmzwpRK4eEi10<be9IWHb8g0?u{t3jh8?cQB_&Od1ae#ei4|1>-zrYTYiDkUJ<IWE29Ow>E9&?}"
    "^Ykq|<()ceQJ$4sQ1;a#V3X7ckf!dFYX;2i<4=1!r^yM9-EvnqD|Y?x0CW33%9%f7BQpDyp)!uvEpYJXR*ULe;L}gFj=sg?8Bfgn"
    "wA_L>Jfe;zG<8Uvbj!RE)$6c<WKgUT#R;=p`Z_7Z+xF@XGS1^VnSlwBn)e0@Ylh9HJJJ~Z*wi?d+D<U6*RGp&KY~Hgy$U}J1wLX<"
    "OUK-!I9WL0kr;UpCeHJo<tp`4!TZinI>LIYX+$`S?r_)mP573x;(Pb0J9L!G{MH*+yBgzB&KS9zaCp_m0)D`K<o!Bo0?YE020Q^^"
    "Ts1wpseInxiKo+JET6suP9-)+>-inr?DyH}NPgSM8NE%jvr7+l%Uv?LWy&qB&4gQ8dv5YPX}gqNJnK{eY)hw_#6H5r`F=~U=9?d0"
    "{Fa>drX}h;DA6v*6jwIu`ISA(P&{X3{1puaVKcH0isjP-VpMhd<%V}o9_mjeu#Y0fAvSOE+tjv(&P6$}zS2E%z|*-~7R0>A#q9^I"
    "(ktiJCr`|VM}+VG!$aZ@&0yU9Fw&J)Idf-6>3(~j3}Tsyaz!1I1Fr)H#fJ^&#pnU4uYYva*4{eOU2a)`*G4g1$WAp57!-9BY>3z4"
    ">&IK;gU1KQ2Tvs4Z2I#4b&d2WD+dFMxF*1S$|IVWqhfcqa?gO$_{qGjTw`#BjC;n|0i6rToOEU(Q`0epxJX+Q9v(W3@S=_eY=@`;"
    "nBb@fc=4;Fn<V5d+a+>Zl6aWKYYym~>?EGsvW6eku=f}_xcxp!LN*Sf^XYJc(1F@ERU$huKD^=gymF*?f@?xHDO$_mpI5jeSZyB<"
    "{gJ(IZ{@c5$c|!VePCA~x9=?MNgVVr{vcWO-3VHuaIfGWddoAU(L#J!$cMkWcM&I@EpZa|>Qmgnq?3aSltSvj{6YxIIF(Yv;f8aD"
    "7@Cx5?d;MTu2l~n#2f|e!nTpaDE31nR+1c;3W#BEl`C$u=B!Z@g|DX<q;kO8Mb63`z_O_a9Sp7anmKYm#rE_b08~p;#l(Ax^QRiX"
    "qtqu6&a9e)4q~J_=v#z0Y&B<RuMzlA2|oA~!l_cGLCSP9+LeeA(8*3j{2IB70V#EbJbel`0hU-7F0fp5bO0I|H+CPn8}SmpAyl(s"
    "eP!^++ed~BQ=KsjGk`ac&N%y~Scl+om3Rwh08F(T&bdzx0l;7)AAoDqfrnK31}^u_(+}ORPCuaJMA~?VM?kfF$1o<GPCu7k{>99Z"
    "-*4ew0lO9nvVKp-gcCXJPhlh*4wKhur_dj0aUzG;;w<M!Zo6cRPw`*9Z$`+9m&VOUE2B2)B7=FE-;qgb;%Rh7-W~{lrTv4VaZBC$"
    "G{Tsw!J1E`5;xzC-n8D0p7Z`Ba>c*Isfiw!*?7QnK0O<_vaI6<EQVxPxGHvKU6;r3)*XuGZFPjWf_KgkOR-7=$Z-J(_>0@cU)($#"
    "h{7Zm_>!UaVmNAkR{2ri&bKoAmq$&Ba&z3bFsndmiKemZog;v+Y<!33VdM+fRv|UNn4vdgY~BdPX+>x8M8D&t0{f1C<)K4Ah538R"
    "$sDUByhTWPZjIJ>)3(PSn*!@G7V8Q{1SCPya4fbGScFuJF%Y0WF=iPk;HR|Uq<I04^=6BJLA`Sonpf3Bm@VN^V40)@V!eXtg;$Y;"
    "tV|T_u`84%?2kZM@;bp?V3OueW?3!5efZ8>a+bo(kKdlal3Tej4)PIvd|UZA?18l2$L<>)g2N4SlFioyF~^4jN7P%C^l-1bf?L7W"
    "B!m^bEQP&tP;VAtM5^x@75Ba^gEm}&Pk<XtTgeV@Qx!!NuDc3!lX?P^sOy*h9%!WhYM(Sd$S&?`sg+Qt@n%&|fIW64t;D%jr07+?"
    "1(D#Dun_$G`;<#uQ5|>B_2Ng1k`V0Z-C{>=kp2LJGuk~f<rh~n4^T^C<zV;{nlPuQE+LA6im4b5!hTZFa-E%;5IQ;21X+X@07?Qa"
    "0HC^KO!k<%p-VV9-vHi=a{`*99m7R?iY&{UhSR9#n=-I>WXyZ@jUq4S#~_T<vLHx=5^%1&dX<AR_&b{4+3JCPM=yCUNjdx9lg_kf"
    "KH6gm0n=HF&UH|v;!H!-NjdIof3yh79W5G{XUgdaNoxFm?4$UWN%Bo?7lL?0i|~!OEs+80BVkZ?26zz?XhX6HvA&^Sl#jN=|NG8j"
    "3pwnU*b$O66U&N?)Mi)^=7{S36>~29o~&b1m-wieM3}lWB4<b644lPqF(M+b*=ok4Af~Ewibrs4r5GAe=<QJw=jQYp#fb(CA}5-L"
    "-OY`l+_pWPNrP3{m8}kP#LIzd2Q!HC`X)}wjd-g#)-vfShnGzUtj^4h+iuzH0KL}6Z6Feg$P3ZKUK!(9)QN;v4=@~2y@l{X&?~9U"
    "JeAB@GvhBuF+7D=f$!1b1uSnQRxP&6t$>)oDmHlFi;_)!8zknrd*fImCVeFE9Ss{4+6g7#b(O$F;!010cg<1g;8W`0S>o#hxc8{@"
    "mNkW9E{d7BFN%?F-#8_vC`fIVb_j0|DY&s%q57Vr6p68G=Ubj&kL_TAI6OFa3Sl`)PD9R#SdNh}>5dt0hMl!x<%G3rv}RVdCC7R&"
    "R)mQ(5S)Ok5V-+LhmN%2QN)P^5{Awlyt+iZ5LHx%P&qvSKq3bcE}tQqL|+B?1Wzg-F_8E`QF*f%B|9?egUntiDq!P<hys2{hAkii"
    "k?66=G>P-ex!s=zaJrNO=HV2#Bj0A;on1V^?k*@d_dIE8uVNG}%CH*UQ36b&8o+sYZ(3?8hc6yQ<%PsfFf8va3Gy;;I;LGk48~3U"
    "js&*3!bKxD^(Ii<RS?>ntSwF0uFUbtAD=RW`J}<$9R*7*5;&_0NQOH8B6xZ&w#usywk~>#JbdUCw4*C$HmtU6-@t72VvKluF+aPC"
    "=*)*+OB|#t%fyxH2F78#iZToaS;4O<{HY^tPr_O0JqRJ7UZl?|LK(iW{kn!-u^yC9l_~>vE)o>iNIZB-)2F;*8`UnmCR)l0C4OqX"
    "e5bV{vTCc02PW7W5A0tx1m2vjpseZT3kRJj1`_Z{JXj>rkQHhUI)%@E2emRGox<m*7F#L&iJV#MjH)Oar+%lWECKQ!J#b-$uKfo0"
    "CB3Y9UH>M0Jm6aOnC269C%BxRcnxphSzrO<<&W-Y$Ad8$^5b~RDZ!E`Y~NcGw-*6HyEW1BUCGrB+xJ<z!<+*8774!3cj1O)R{!jL"
    "NKh)VW?Gy_0!^=#X7zX7M9zyuD=&mL%A>Tc`W?LVg@(wSRTw(e**`hufyl&L7x*pi2+;$Ojkk(iB%kLy($@!j=RM_YhvdHJ)9e9t"
    "Q38Y8Z-!OWtB)(EoHH}QRS3kvxA3I6f8<et*RObAytKnKedH6S;Q{fCnv)&@@irk567U@v;a*7EeG-&US11fC?iF_5DG4@E5c(o<"
    "p6CJWCW8;Tc!4OWdoy-LmezdS^tg=lYOynJ{LUMYpTRI)ypH0=*zvdlSvOnGKpc#h&VwhTsPZ&UsHf5<9$pU{&}l@@4Y#apjX5Kv"
    "$(i7bYK6;;!4CQkd7{@K8wOQaUq^3fNn!}*ZV(OFuCmCWp<|C6<MN|vqoeUCG{nw$6!LjB@;PE|FQG`tx8ttGruAAh5mV(9$s%23"
    "&P~1-(tcwS%BymwQo#J+f~;pTyaQL>KT)h<<y<Vs9lu(Tno<l6XsWD^zh@r2#>25?=6AR$<WVzsHtofdLx~|g=-c}Q39zFd1m#P-"
    "ahSfuEX8&U2*xibVJN?x9%@Saaxk=!bFkmU0OG;%re{Rvu+AI!#>R5EtvHIE@NDafJ8L%Prp5G!0CG;4ut#gA(2l-s?2w(2OXE8m"
    "Gpg3`E{R|qZ)pv?YNumPbcb&y0h+Xu^I~5MsRS=0MMTFO2-54mIno8{;!d0k)BCmv0Irp53-h+_ug}5^Kv0DGKB?@P0sA?ala6^K"
    "Bg)^qBc?qaA7=42ge>p5H-jcC5jkP?kARvAL5yf&b0pMt8`Xzu*W9N>j%DcLx5Si9sW?`&HLZ?4tQ2FBA!~~x1FWc<B6uU>sxY}m"
    "uZg$BRUIX4EhLiq7J@7&ZX|OQI~w6i{RqOox+$<cKC0GwnGfd3ZPM7&CX_P-P*ej5BPuX7CT7lkCQ7fFBg8VzL3(mN5fqtFX%TrA"
    "F+$Z@hLpV}2&_iCXX(;uHCio#FFz&JYaEZKgu8vPXu|2MA#z#gCeoQAcrv7HV8?YPGVD&zfOCM1Ywo177~iuc=3FFZ33CdoJVm2~"
    "B)k=OKbT;4`I;kSq7ZZ#3$e_Sis8cwSjgbwe)GeGFcJU@kf?;;DV}o-KGyT~nTZ)u=S)asiIYaBRxD0B!i9;`K-{W$8TN>j#s~4x"
    "vsZP};uQgy#K>49vTL>NP-8XW^{PltFm#;(>3cIYQxyBLgPFoPHcB>ba#0q2-V-}RIzjIp%^&pfO+Ulgiu7Yv55ytG`7W`f@YEi+"
    "V83T;yW}9+T$uHuqqbT8$3Oq+zy06;>3{nFT$6PEafCVeIINpWB?oZo7D;Qp<$tM2K1O6Ie$BTt*GN<NB`1nn{#&{wv(1kdiISVi"
    "_dFSmXUYcUqZV^#M4S1ZkW$9)kI$MCz<xAwx?;z|InE`EmG8F%uHOY1W$;`7Tbn!hu>4)he2YEbR0mASlux$V(YH73M>H0*!I?su"
    "|Mp4z|7|ag-FU_+%a3*bS^W*6x9}Z|<6L?ifBReWZ#W;CbNugYq`l*^eE(<lM2BC`8}Gw;SNZL2+FHo({Ch`F=>%+Ca!$wpBkSt7"
    "t=CG8#FQx9=1_J?-z#^Db^SK@6i;iv!zJa--ygp}CC>ORfhm>A$291-#gQ8lV1M5oVZ!wOGbDlksK$^r)5o<;87864H`MY|s;rMe"
    "73*R_m8Wc%_LJqmxt+2#`W{eD2EOt)>Y8uQkf8iK7em(3R>mJv)8@0KZgKjVvO8h=IW@LxN@I;P(j(~DROFHGs#z`V6qbzYhn>Nj"
    "|0@d7_q5YKF-X7V-!e2i2UvsmpZxX>F7cJs{<rRq#MKQG&QTo@rsb8rr2SUFqHkS<O<-QNj(X)~-Y~XwFh!VG=I{HD-2N@*oI^3f"
    ")KmWY2F@%GeN(p!Ghp{p_oG*i=?L|@-208GcCbjqiF4>mwkh5G#}d9$&42Ur%A)z(Gq22}-|>$F@$z?ssr&k@ICS6M-ZDG=_OLr$"
    "cXLBkfGZQ@yE`nxIc?b#e`~a5)ck!{u7hTDyHA=Y%jL?<IUR2cR=Uy7_a0VA83T2b-!Ix9G7|mz(9;4t!b{m&Xk6FEuHQB%vhMxn"
    "b1QVwSH|h;*Y|$}oUp$>yt26c&eyAWd*Aa<&=6+$p*?2vFK`U}_OTfFx4>Ms(NC56&Xj;L&^H+<W54;hY){HU_L*@fS{xj$wHcDU"
    "vi7z;^X6J;57?Z)E_34Vw2R5#wjZ8YyI1S-aa<AXaDDUqw6If;C|(~MBM*2pGMCe~8INn9nC-ZNYh2q)3WfEZBRQYi!&Y8<hTnI>"
    "?6>`+$V!GGuRUfuxu4(Orh&@F@9#aS_(sNlM#Q%7zKGa_+xF6m;B5*ZV~8vYa%Ws_#B}@a=m^jD@d-kgFq00=p@rCUxC|IFyfW^v"
    "vn*#xTgREs5N121J#j#Tp0Fu;weL~p{fRdzU=g!GSKIu*6|BAQ96d7BdvYB=x-HlXmC62mW7Gb#b&7rY{Xbg%E)E@_4Nkx9nfh~H"
    "NAB4g#nGf`x(iH_yPgbqvm)?|l}V#FQ`hM`riN4B_<NJ3{Gb0{v6N;h8`t#rd0ksS*L|xj!7jhQ@+$>cV&V9EWtlLluq$<kO-25G"
    "aP6XN|NDPd*B+A;jT<uD9>_KCKV4EqleP7k5-bH(F|nIG&`pptW^mShX3&uy7!F^XA#DB1jD(Bofkp9^7xQl-Eos)E^*f0ubxzU6"
    "`7?r{gNm59rI=VR1uDYJ|1%V@Q3k(fsP}q2e4hLtlGZY=p0b-RfBidE9^qfQWaY31ev9M%lVN2-=nd<S@>|kC_$m|;^UAe*W++9y"
    "Zzi%bxt0I!niG?f{nI7LH*uq$nI_HB!xC$!-?65?XNp7$2HFLHOh8f8lcq%f`1bq1{)=zFW}fSs(n+aW3Rwi=LvQ^Q<w&dpjH8pk"
    "R}l$>7zZ)lQ}WY`u;?lH`U+<JO_8J#A8k_Xgs+zhy<j@#r-UGQQl22d<*)Rc*z!Wkx97+V$%!D$zmr>#)@8?Gvcgj^&I4e%7o4FR"
    "5adGD{wSzqIM*&q|M|wxkHruo@>d`rkWDx>qHr4(vbbP@uavSj1ukJMvqZBCAuljdTrS+TC4dL4<7WURIyQ#R>PV6>+Hewsx_t{V"
    "_#+1aO#B@)0X2W4>i5n6&yDCWUE=8P;_AXnHu9vPBc|CIBSeypLP}Azg20#|jbM-Mn4Js(6aU+9^~a8%kde)LPJR2Bu^~uC6OSJS"
    "G3nWk$?DG&$n0Hk@+QBQNY3;vg0nZ1A))4*%w8MM#;CgAL$3?R(B{ykc^2ZKOJrxqUXp4%>e{v6C8%%NIf?&GN1}KRDANO|t4kbe"
    "WI_^3n+FL{jl4?8X>+C63;3=7joj?~Uu_!66Mmibe`bV=6yTM*Hn)o4VEavSy`EQ&S;;zdD%**u<2|kfb5o7~O^s9$_H6H}KI-Tj"
    "FaA%MvN!g!`D^#kGuU36sae?fCw%&E+bw9^Putc%#X~p6l!8u}f>SZiO);jnyga#q|4MQ^?B74ItHUgE|F9{C(X&4YLx%CN`uXkn"
    "zlKi^bDjNb(B=($?*36CK8%|Dk!<+ymu0q<$JQH0wEjpQhQUVt@dg|gApMWG)i40lKTiL!r|%zyu){3j{>Y^ad)EFDdv(}}{UgZi"
    "_}FRt%`(&4Vc$&W@W<^r%-!*iAg;rnUVj9E9d?rcNJ54MVp19OlUshgXlL{o7fH)7TRip6JR$6Q$M0`P8e75N&Bo4ouyOIW<TPte"
    "@Y~BjHn*2^`>goiPWvA@iecgpV?DTtHqW@ZhRLh{c)bo&O#P8_820@5BbPPojxs@2)b;)^j0Hz$EX+w~nQnE#F>>$lNR5SYy(j(;"
    "xYBVjjU0lhnd}Y5-_|{dYP?K{@rS(vBX6PH;&1#fS@$pt!9U9MhrLGZ4aKF#(hV*z%J8?!M}2F1a?8D~{2noUQ)2y*qWJIdGa2?e"
    "|05GTjPRRWmcK{&f5ntVd5yE@)EWwxwv{;tYs>p@&V{Bt`hQ~i?4|lgN~Hgv@;k?Dhr3PYJ$4i)x9`P~KKcL1^|-bTaT^VLasN?|"
    "H_pjpZ7=Art(m_$XJ$<JNBv#4<L#0Z=qTN&V{sk+$d#x}%(=JC{q(;1op(lC{GVGn%By~}_8#`<vA%WA8IF<Hd3v<F&(3)PsdF-e"
    "e)-;et^6V>nk`5m$Q9Le!@RQpsD9ILUxU)7t+l>8Pkz_-llRRS63wTX%ZdzdtcAwX^Y^iFJu}CMN5D8BC;Z=k^MB4y*<)Yco^h1+"
    "iru!$Mz+pA+_0c`yeBZh$LHuP^4_4tyclo-U+=^>_`_;!F7^rL_Z@MZyzczE^Y-|6<yr((^Dv(F&o3uiF%k%iFY>pXY<~r&-%Kp4"
    "ui8c8lWPRZ&y3M9{rffOr`*fpdi^hcy&6O&q5B|iL?ts_CNQV@IuWRn0t)Mx5dmTzTKGg_2O0-W%tf17uQ4QcG@%EDXGSO~W`sZu"
    "r`51SDeALG4Mgod--h;I-!>t1v>EvlOWOpp_1BAE&Hpp;dj4W0K(nWy_!R$b=9*}B;@6i8>Thom2BF*#;#!}#iS-~-vyklj@V{?1"
    "@DemK&bs?GkuLi3Z6j}Gt7Y5PtZ^Ws>-cZ0l{@`EdlNA7CB#Vkw+2K`c+D8nA%(+O57t-`{+SqaZ-3bSKmM?7P?+ItG;=|iV8K4J"
    "BQ;2a_66NFIQ@SH*2h5M{}~_<&D=lyr<p1ZYy-19_<m0O{HASy*f%p$8W6-Zi|8=G<TW!oqr$k^tA60rHnTz;nAv9U{&D#4w#VnA"
    "pA!V}`*~gU(#-B|4sX|#Fb6+B3O+%Yo4Kb>@1$vmKzf_u_)pwc&Ae8qmu%+vL$%>o>xCAOhpd_Ma$rw4(_Ib_q3`F&e{E3w_q(D8"
    "_;AzT{vVQPeN(7-f2IM67jyjlD6))e#+2&He78sViTwP$0!aJ*6$VWF#KgLw_=GO&;}3_6+Q0D)j}>6bH@-*5cfhy^e>Nc3xtkY?"
    "tHcKsd*}mn!R)VjjJW#RJic6vIG^Qv?a%aS^Q@>w35r26PWIQzdRPGSm|T2j8=U6ii@{(v7avK(PPcyEe>}94`Sdsfyg?l-1vYs?"
    "5Zw09&qRKoCZ_c6L)rcCr%6LzF5`dw?_5TU91a3*4oTQFAD@>$u#yH6fJ?2LOwUFNYd`#$wy^kN^N1g&3G}Rp>0!cBNI|Tp*#6%G"
    ">mN*&*^M)cW!Sy{=DW-QEe8d_2535lug|wRY1C+=a+?eTjvJJ1@F$~9e8cdcESoFrp)zbg`OlBG4Ucp3kwdj$@&t-j&1owBwE|qK"
    "oh=-r8*Je&ea%b=hHn8M5Qh1`{I9+Wc0DmZ0nmUL00CMt#tVRghPML1hg86;p|St`-zDtpcs98$WHZbDKbcmVJr7bmjE#>K7i=`}"
    "@~YRs^+!p&^<`{nhDvzk@X>B(`Y#Od+QYBEo_b2jXV+Fd<vn}&1s6IPi2I++ST7z7ZpwS{0Cg*2Q$GF4#MU$$z*}X4?^>({UjXg`"
    "X>zPT**5dJ>29Eg7xyO<XcOoB$x<4xRasYq7m>5tW*tvV<d9IA;_y$_;s;MP_g1=Wng{)Y`*a(3j7LWD=JxX^n|+Js^Cu601I{-R"
    "_$XD)c1`}tk$;2ncQ=a79#CG*SFJ;OOmx%{ISj$`Pv966!UsoynHZd7w#><=FsTeCL?MkRXix$#>=j4mPavX`Z*LDh1EIy4PP6b)"
    "j>it_pAcLJm}*5>0;lfin`3SymWcYFAd<gZ963^GBF8mu7=qBGR!P`{(`;rvL=zGoV8(hNuv@;#j_@;(a3v&*37`Q9_s4#baNVPI"
    "bjw>E4Q%1HAtCb|)R8?;`A*|^gr$Ox3b#0W-SEhaz~-nUA2`%eG{Kc0ZS0%NFvl&$j4)^jZOxnzHpcllI|qHrJiYuME#ZBokX@W4"
    "hbqf5{V5Y(Rs!3H`rkK7;4E?gjf(@K)YuuEDvLz)=Mlwy^mxp497F%j4)9{cyNY!U59!ate|MY)21@VPzU0BjlXV9djxQdzPhl1Z"
    "!WZg%v;3{UZ+w@BfB@$_H~jA8F2Thy-yAOwG-H;}J!8C+3xW3MW;-b3Tf)kilvZQ$-)Mi$8Dm*^^y`0o3shk(&Zo7%_$_Ri#r=m%"
    "z)WD{cgyxEb7S3?^Mn4p-VR<m=ZQA=%rPDw1HRijHqzk#6q?|5!FlU^1EQU_{aum2(GEC#Gr0cqpy`Gt^5?M!4ycB=4<QS&?frj9"
    "ye>~77^2HP06KR;PFenPjUc%(x7I%oUvD0r+8fu`ZsB+CTik~}-pe^*`w-@MA2{c@PVXHtmdicX{bhm-y+Y87hYt#zJI24jyXViN"
    "qPNy5ed256Wih^#K-*{=VK&o{P5MivBf+K*a~2;i1Bt^NCiqbdSl<D4WgPR?T>iy}O>0@KKQlYpxw{@d^ROf;#_=2$8%%gHc9aiB"
    "5PQZkw=iu;#8dLmLw#G!wo(ii5$%yI{#p*ZFV?|G`>x;FH3!##n#PjQ+Q;Irl?00|zR<9*XcW?T|1zA68SbJEdSIyFe;zFPOP~iY"
    "i{a2H@vzQf1DLnX2A*9LWe#SYs)4QNgY#m)32(X#d(I~tn79~x66b2UKBQU<Am8TZ%3)3CyK=7QIk^)j_YOb0e1XyH#X8(o%Zs5q"
    "o8#d|qHNLk8xtGP$403jt>-LONS-VwPu+9!{IyL&%6I!F<>G^X^Qz(Fev^ja-C>bO;xMb&WOqo)rZ+&E!a6N4nYPKqfHE{EqY#`T"
    "oSp6yBacB;8#FzcLo&?1JuR->Mgq;)1kil{Im&;d`iU^~wpD{&v(*GwH?lPbqkuB@&m%D)3d)}c189`k(n73}1wTIVWK5qoC;s^Q"
    "ykv>kG#RYRVuv}LQPRy*bGY9q-X-g0RWS$rC}}EBBe{E@s?*-&Fb??|uFv6p%~kM=hv)S0mh)ogEji>-Jcm7?Q0V#=V}e&mCyPVg"
    "jXUv@<KiS<atWNbOD+|HGI-7E$b5v4WF5@Sb5>AtxJB#G0=rUY`(s6KkS7>Si(0~}T|@}jh@vilP>ec*XWNUN8x#p)NFryFsDd#?"
    "JcK_F>>depbnaT`JvE0EmLd&O3ckHpV*`VUH=A~{!DsgxXnHY+)ZY_0=(OMj6uBkPQR;d8JJi3v;A3FZ7=7a-jYJhlTrmfm>%+cn"
    "AJ4-?kE@_lH{snOpF?9;;0GftI3))sTO)hpQ)LqCSh>Tc2UUh)Xsq_(GU5vT-a&a40P#0=$o1O{AH8@ucmsE5YrsX!1~@oS@=g|r"
    "n{TvoGa(eK_RfHK!slSLbz`na^I@}?-=~c^Gd9v_`zeWc$NCKCLw*zd4*3vlB!oNFoi+F_<FH5P?%jM5j5kI)`pn%sI)_bFmEY*p"
    "rH*pfkFj!(j^QI^VwX7>?3*`m%N)#S#6B3)H~D1Zlw$0tCsv-UF;6RX+}wb=>GhNZw<YIb@tAQE*WEd9d>i<T@^Ro(MU6Z+-!OGY"
    "DR%y?7*$yB({sB}$U%~(k6v%!4eoZl<b)1$NYXBqpxp6p2*4wAU41ozCHN9gX^otne}^w>s{3AY@HDk}c{5S@_ws%5>{6_?P^mkE"
    "PMvb*fcm=@nh&_DdL+Rg6ajhSU?-9(8E2LT4t657T;t3gm&7<Ax84KKag8H~K;1W~%Wkd|9`TMEhmVy;H7BJcG+#KpX<hlt_X;)c"
    "mtq#Gn=fDE)Ysqf29NadnJu`dVKGznNE>(7I{th+d{)m$e4K7xuH)VnFR5`|Oz@zXzc2B&e%J$0iZ3xk;xHdRA2*xkg^V3P9~Y)D"
    "!A-H)09g-^wE6I(IA%)VFwOS7A)T0wtcT}#G0Fz~f&A7SG~M~^X5S<aLU(%G!Q#x$*C#mQ*;h)jW_PI%bGR*W7AECe47W2oxthz5"
    "g4HEsHYx04g!jp365Rm2X)=wIuN(#?`g#qX?_m!p@M|oFb4pR*<O__v<>W(+QHCbpfMh4t8aBmj`<4VHlbw_Jrj$_$$e}0YMM~f<"
    "VT_;IKp-im{N6Qh&B5R%n`W=43w2gVKxd;ob#i?;gvn(b^*iA38MbORiZ;DFl&21U2Y0Z#1G27<GDqK`bhfb=KgtQ|PszcKKiZZ("
    "1i$lvV2!fg`G9aS{K9<rDxhfU*=&FZ1N1-*aN_-xFozqKr-X9o`A{T$*xF*k8^GXBIdjC|pAR@8;y=#^cRj(a=kwCMtFsP7>5qRD"
    "qI7Q92b7#ZOkWP9=go6q@715|0dbH0I1|lkKDZl+6f_?&^_0^4aVD(id}xj5`v9-DNKgULOKXdpqA}si2;~H66}Q-xtZ;-nVK&fs"
    "!tBh3B_Z_KgyP4+4fRo9AFS#1m3yhS;7D<{Rcx{~c9iOo*Qw<w#XzEowWx{TB!dt@T&JV`gyLk9H6&!)e6anAGdS+0N`-x+c7s>-"
    "J=E6tM|UW7#-&AGOR^pb7=;n~Wk5*gFfP;lzDt6|Zcu**pW#PcNj1&gKzgZZF$n)0;DsG^^;P7Y@}0p3s6`vzQFMoA8+Vp##&{Vy"
    "vX1&T*tZuw;C{o(nV$eBo{GKP<PL~39~iAsA;$yg`oC!g2!9UA@_mOoy&n78aXEPE9hc+VNcfKS=*>Ef^TtilsE+g7j4DChW~(GN"
    "TI1$x{3v%w=j`}B$G-V(_VkjV9+VeYgV|mb!;+A?bSe=Kn?C3cw-_$HFM;VD)N6uIoOs552{bSUnuh3T4%Q(NTBt)KI8V5}^?#UR"
    "!N1vQmD^lxhM_mNB7n?Rse#vhcRviWR~Dg~d9#)TAJ%Cu_O%HkOnvX6Nu#G4cBQ*wkXCi~;?S<RUXp5H*D3nkdkWf^%;Ujxg=4>*"
    "SGGA8mB~JK-vVBbO5x)w{Jvui&Cp@RQvGQsd&!5V{`gGz3UihWfj++OGw3)s<4`@m-H>3vu~EMik1m}}$H6){veB@>KRSE%g&pVm"
    "Z@k=6z7FO@`X|Jy0jZ<VqujLgX>MaMlUV)HtWP>@H+*$CP&apV)K7iy@m5G@>15+i4cB*%gV(jAYq~L`E3DmQ)1kBnWnT`KISy|_"
    "pQTGX>UZZ%2<L6w@zm6!-rCoJm&;ThT5+q3>q_nEDU@_AF!d{u2RV(0G#Hnc0?k9lrR8_m+U~fiO-;=&_-MgcIY_@hdale#ctH=%"
    "8OGpd9<Kg(3lhpt9p`Us&cxI@P=W9Dz=FF5|I2&I*k8O#T%qqKtns~e%ZOgCnD>*ySB>c9TzjuyUWrPv*DA?gD}|@+m0q2fxzCx`"
    ">#ergZrxehyEJiVnkBTUy-WLg?N-iw)7N{=Bj4w{l}~sN@8Q<?9${p>4^wP~f(VcOF&0)@K^ZCJQ+SRwdN7k__OnYp>PS5l&7i&`"
    "QaDu}p=eBc8<2vHfwK}Rni)9N81G1nis5DpZvN#K4OGUD@$}LPb<fHp_vX=j2Kh1t)44mjb%u8Qi||0#`E@s?W1Ei1cxNqnyp<lY"
    "6%czqqL+mo2b{|PBHruaTTUg%PwMA;lro&PBXC;w?C=4kux@-YygNcl{Y8YK!?%{3P#nI=1P$QpC(whF>i|fA9N)ft)MT)@zX;2^"
    "`Hol_AfmM5Uw?kScj_11q+xTkil_SK<HlUs-%@Y+YVL@jnDrK)j4~zZCwD7=Ju+|N@e*yi*GrE81F^IEddiMOjDp++Yy76_iY-2D"
    "-5hc4R(8SSvrg{zd&P71&xPz~CgOkQ&703#Mr`<tpxTS`*#%4T78{?%*QUZ7;+YXKq~DWvLVa-$_6(g{Q&>%fB&LCqe|_+EEJ%Ky"
    "BhTyHtqvSO(;Y=(rrP)j9rBr_pWPK-3A$TaX(`e$GoM+$-l$|7E5Kk&9`}S|kFR2J1!w16m8b7A^N$M_guO{+UB*(&?>$_<zQg(Y"
    "FT<#F-G?xr%i1>H%-*v`dx<0Wbr*OD2XSYwT~FrWlN&V>M-X`|IppD)G9gHJb9PN>5IRD-=!WT$>50<}OWIL+<kFtR%_XTL-i}a5"
    "&CS-=ad$W@g4zu9_#0L!P@#mb?$1@GJA96BNLcBCEJ<wSJ!%v3!AE20A&`dDJtWfl`YWGgH?r{5o5mQBdxtfK`srX7-p^MMbvt$M"
    "P$Y#~9(saM9hfdEm3QWJeM5}}O&K%}JCO9H4x#^TNzsr&zTLFukasQ>1#<>q9NO|cd|iI9)O5+ql{z`C5%maTg%_#y!TmcqXYzLE"
    "*p)})3qJviiUIkEQmf=^>*^8tiPAWvKLL%0-i8l7#uZqM2rUqPv_Q}dZ&UalhfgXT={<!u9UX6CU$25vX(`7C05x5{UnZ!{a;rjG"
    "hdR8C+mI~xqn@CO%gytsKU#jOXsNc`b9++R=04h!>PO$Zyty<6TCX|$j_L`=fIHGpz`UGK?+f>?W|w-y@G-^=_7%v3WyPr09O)@-"
    "sZmP`6O*bp`9f1uBu{Ow%KB+ju#r>|%a5D7CwXJjBBnrNmNwaI)uWPCNDN%tCA7|6>v`&}J4^NE48<?;9!uW)Q}0dPqNPTy=gR06"
    "7@2wA7fr&19>LS0Ht$bgPNfCwo}bhzUvMR%zTo=99@vwGE|D_4q7x_diCFQUda0ugYUBI*r7~Ca%xxY-iAESo1kG|B0_N>U)NO_;"
    "P;GAAKx0>0PU}bCt=@|6fRSo8B4CuegE}Hn2HqB;4Al7OJW$is>Z+&}(z>nFanf>$*cwvHiMr`l<DS^U1DI)X8zp~JTHBGfq;`(d"
    "DpjW{43aq$GD3FEn@+$;6KOwHTR5h)2t6}A`iu2)wWikBZ=%tL2{TX)!Y15z`M#&rJHFCuy@k7AD@Rng?OKu?%d>v+-qP#y+`wj$"
    "zD#HOh@O#?6Z!yOS?w+3JGxieta+_i)BBBZbXU<PYxF>L30~Og($U@Ms-{*)G-kliCJ*NCm61@hB{goXH_uOsU#ROKUeRZ_Kn9l-"
    "XHeACwQZ+R=*)XV+ZA&b)VsV>wMI(eq@DoXz4=bn_q3D!HQ&lvQAA^ZlL#%u6=%Ef8YiHDd#%TJ&d&Hk@#6dPZs^EBV<AU*0!t=j"
    "EN+gdz$!p=$P{H(O&B!PhbbHpBvDRLHda%yT8_8rP)(GW31=H?6j5DfFW;jIKk89>*YyrqDSK)(9k{~LZa*oGLE&<Cs?7-7`&Z)K"
    "JfUoZyf5@)kg=s(4&bc*GN=Tlp^6<rDU}fF?@Xzt8`8zsDU*wmJHLlWF@G7Uf+{cpR*m9g1RUbO2%N<?m*QhRt+*K>^ih;_OTq{W"
    "!9013P@gE^FG}kLW=wsN@QR<E(q%x_hhr7uA%*<99qK-u-#u0C-3}$zPL~d4_s)aCYCq}`{Nd3)qZC}hvRW&t*Y#(Kc$4mAcy~lF"
    "uXR!b27V-E_x3t~*2?P<QABSNeorTy3MJ7A`lt!pXP(qss4s!1wL`7t)aFYSO6002r!Ufzkl&4z>q-1hHSk$F*3sdT3YSm=Q-1E6"
    "xYdeIm^##mN;)4G`A`-7oT9|%1+iTjE$XK4ITT4TKj1skRn`BJpb{?X1du-Uhk6)LF%%5`8w%Q(jMjhhRz3w{8{%;j+i6i*7!R~j"
    "Hszx7v8{k`%6fP<M_@MJGTzUZi`^1BDNEvVj^J#IiXnlZje5)|m{xeT<;PP{L-nxoxu$SyG;dcVwt0(6C-P2S@o{u>t^>s#k5GM+"
    "7HW$9#;3Zzi4n&)-$CN>J2yRm&XVZ7w4%6ySb3hAA30Rec)~SKr#LdQ6~bm%v50s;a|+2H_D_m8g>FJp*^u?T`3*Oi&%C1X0$vzX"
    "F<Gty^SbWQ>BHpV+X3BoIA3h+R##BJ$SC0Tn=3uJo4bI%H>qt&@fPY4BaV5|LoT2P$)I<F;^6u1Ei|;T>paXfrGPEiPiobA{HEG`"
    "SLqM*j*2AZQl}D)xQ$kHmW?K0>H)3CHTN`()q3`~mwE5+43iXVW#zr>E;1h3v(cE%^^%P?xwkq#OH<dHBSA6G?{mKabZ0Mje4gbC"
    "ZpWk4E;o34h!ExXvhx8xi_o{nVR}f)9@S&Y9j4Ezb4Fs~cj%yw+ez7Qhi8t+O%lA7@f3}4SqH65cfF<0lygiz!;$Bu7ZqXLWXm;Q"
    "oz9(95a6SH$tmGXJGO>201p#AMZe;;S?3XR9f$tbN6C5W<6^tG{wZ-+c6o|W-5V)?ia3non&s)Edbb2(-$mr@5Mm0&?qY36DtEKQ"
    "6;YX4FN4JId~zYUQc)G~NvS};R4q9+tQ$g>;1h?!^<b`6ezzUBV03nvj}#ZYpLbQE{8Pr_jPnu0O=XO}u$79)^0Vak;k{SX*MBYD"
    "X`9!dh;my-?s+F77UYcfQ`@Eg^-;`0)>E88Djy1Fu{(l${@^1|p`5AON}xYPcaXOc!$YUyMtKErV`XErm9q4hD@6ylyPIRMsH2j2"
    "&T<uREv7oryOS2P7R926GZbT2WX~thg^!a?a+-tb-tevnq~E^d*)F%q9Yu*IM0Y9)h38G-s*6JU;xqI~eC*7dZ*6l@ff0G>&uuV*"
    "Px-=JMTCO*1vT~a1v>32x(7u>igmyz|I;ICNX&Mp0zbY-#ZIJp{lYWq_<C)HZWc!|$*DMw2n=cc{O8_HC!<X@DrNVsf`zT;L*(Uo"
    "ucdFX?bdT!bq|GmVi~AjdRIC9j@{nQ+lwIX(BogQu2e7W0)*-A@>Kx6C6bLiu|IFPrvL3Ues?T@*HJmVOw#vsbQiVvdX4JzNV%(j"
    "jqrTJ5i&%6N=07Gro#g$zU~S~ebGISiJ<wD!jXc^c?+H0YZm5guR^1#Aaq)LxWb~tw88fqh<I^QEM~n7<}{0{(S??J+R`<Dl(z^<"
    "#;lTZ=!wo<DX|UjD;EqM7f0>@9Zr$s<_+`gdiOqpC%#3*xpz8U>R#SAL5k&r8RNXC+`Cbd_qDg_h8>S)de(XrQ7e44)0p{_*CQBp"
    "ig#%`BGIpVvq*44SAB)5rvHa}O`)_}A^kauzFh^+r=oZOlo_zdbq5P{`P37<xyyDHyG2O?3OK{N=|uV}j`zyb)o64jq5F1_ff<0z"
    "f_BK0rgL}7?jpmlokzUJJ$^>pwO?Ae07-PX`zQiP)!XwYMHRc#6?a?K<AVwg?Io5})N;Rfew6=8xq#e9dn7K8hmtG7f0gGh@}Y9_"
    "mRGXlAM~nX5+r#ao)@LPHJKXBs&1zOQ+4USr&QF-mR415QNbCHtz8vetQ#pQx`GDuQ<PSo(v!{|`CBoKkgAQ2+8&3*AGuPQacx2^"
    "Mvq?sZ?`(?P32n30A!M|ehdZ#h`xJKJgVd@GK+*hfa<iUXkS<6o+7gdQ-JwXFIov2%Q=+dgzk${k<kINCq<rA13KlL6n{x><#{fx"
    "A=*SMcNIN$1!m1z4V4~E22NFxO1-~-Qe0&zh`4Jdkvc!72JyY<y&DR+n2|eL>iEcu{!*o@{?d#gApWVYuPUA}K!|!dYo{vr>0hZ?"
    "^SUw$Xw`UO(s;q8eUk<X-g_F6s3Zg%Vah;P?Z{iDckW`Y)R1XG^p*IslCt$(Q<0baM=$w&$jXFbxtT;SD!E8`y_{{Dk1mOTpSPrl"
    "vtcF{Q5t(f1{q_sw2K5h&qs)xKg=`O3+4G&ycN(LOT}EU^j4oR`n_tqKhWv`D&JLExuh23`s~8nV2zg4Uz{r`*udv1<wh&wK-p)("
    ">_4~Wfx=mv8L$=e?7}I&gCfPeB55Gb$XXJ^KQ$G3QJSd4iaYB0tL)?D+$3KlOF>C-cC2KsCT7QP)PeJ}x?nWXl1nM*?Y&aA;6kkB"
    "l!KD?NJU<h#%c5DJdN&$9xt)v<!kq(0)y^eQf|!WeNvq<A9tW|q)f{5cl#-suV@%cMqL+gxqC;atBKd`beq^QUOE#9t#DkbQI<P("
    "xDv;)80l6qS2`iU<tau-$By|FhnFY7CW%U@@uXXp+-4pDP*RDNT>Eg9mp|zb#iMR`o_Su{ZRAO~wwI-h*cAiBHFRk|5dvM7PAtTy"
    "r7V9__DOOC?B~dd@5Ds9z~22Sc4>3moqlyT#G(XnSI~PjQAObWrFP0}r!<`>eRCu=ozL?xa`r(;8u?<-aytAUJa1-cN{8JWgpVD0"
    "gD5ZCKJHB+ua8~4MKaGdTm*k}Z_e)i8!i0QB0;1`_ubv;=0Pv3NO%qvVJm$~)PQ^SQW8#Q=0>PV`UDcjkMrUV&^O<Cj>{g-E>tWi"
    "6?rjjRBwB}?~uN#Q%g83)t0iJT5=syAJq*+?jxRR#hv5!veb0!aTgN49IsrX*lx=6zSf>JKnRBucMhSrU3sS$_miv_EpeO3%>?|>"
    "6+W<g1iQl&6-H00ODS}8k7K@k=@TfA<6eA`Pw73)bja;H1jX@V_EH}0?khAZGp7{Qbx9{BBg4(lUzZzF@+}9GXVsFFm@kJ$rVKZw"
    "CZo}@gZJy;29tA2e`?(<8Ijs(%<d-tbhVPx#C1)8JE2ex>uw;ID(0lWodn3m{+&*~axA!XR`BR|#C4GKfV;Xx-b@`szgM~ljg=-G"
    "-rqsLV(;&lnq{nR8t-_fzLLtLRAjB6JO^#2XS%*XqkVU8d%Wjfl4e=%DE2(JmTafMq-L*0lxUqa9Qoi4)2K;o8OH-~O~c6hl8~5g"
    "Ml~D^!3m|n3_RtI0xpW431?ubnJX|F<v`x^_N+SoJL}x|8hc3x8}QW8C>*O?k9i_`^;WRHT&Q{yO3jK%>ey07x)boiC5^6rT`5gD"
    "{a4ER7HHI!V3vQxGhv-KAvXRf8{xI)bqf!9iZGM1Etx!4k?h+_u_ciW8#yV#anKOpV<uz>#kml(Zh?^c9J+9Zn0~uLqgKIcDdzQP"
    "U`jl=mf)nVl@<cfQ`qu5q)DxShBo4}1gGpUvWw_&BO%k4fG%0i-6hb5|Hl0AJ<q-on};%6N7e~GdZaju2AxFB8u9TVoIK5y5A-3J"
    "+Y>F99FhMwgkwZf+U{aM6YG^|JVKT6^8P78v<UE$0-noQ1d-#Tcv@mFj>l2hCKK<EfTy>asFB@~v34(jZN&3x<ENMs-Zh7?A|zyY"
    "z@?`^X@>1j7myY);R;G+Z*C~QqbL!{2!lp26NiG!953pCj$AGG1Mr0Bv?w}i(Owe->WqWX*ONx|oklhkHFdgszHvwN*$b4K5(LC="
    "X~!N30?oNyespcP%L%?W+&6{TcLXj4wM3BcKx$J?EU5bh4EB@qI#1AlU=VPQ^NCwU1N8)Z5&U6yk&rh+soEffUGZ+|F6kPAnEyXL"
    "fEl#16w7{mg#9KY2e5Z2ME~gc_X(;921uEH8;zk_dBC87SHuA8&)?mmd;ak{_TO)U#vR98HvW;eupRHc<0x~s;pywx&&6+o;Te7Q"
    "x{&=Jhr+|}!SZ%X^Q!AGX5=Nv-&7-Xfc|bF=Y9Plnib+-|Iwnq!=ix3aEOEZ_bQ}<Mal8+np}_p96C@Ueapi6JpQ-39vHxG4I%c~"
    "P4Alux{=rWKhY-P`X<WUfbM%UXuzMN1@iZNvk&cw_9-^&Fy^J8h^T)GRABSG)V`IO4ih-6Ob?hr{Wkf<@^2aUvDoKpxBmij-eDR="
    "F-3>TErk#ruq_LM!Vb4W1`nnS^Su23;(yXdJ0pzBF&>j6Fv{-$+|VS|$HSAMJ^VMLSONEhu~hswA<_V~5x<B1cD!$ElTnHw@0bKM"
    "131PU{{JffTX_a*!v1H_8m~(PHkkcP0<b{>F<Z-T5l)V6KHlceGWah4Z$0}7TpvbZA$B4ooDAIM^I;j|J;(7f+kWrzo9EijxXN^t"
    "Cjg?6z5!w50A(M<=Y#Aiep@@dwpdsH<2U;=P}keHeloxvjI9ROk!1)+h&ydK*du;B-n#A8C}VM=UXF2|{NL7nFgO)1N=5?u{<pDA"
    "r(HYSwEJw3UI8s%|8JCMAB-Lj?kimB{u?kZJ{BO(_}s$rmob5c1*EpuI)7VThmbU4J_wiyz-#?)YdVOx*c-;kZ}n21YebC6fx0cg"
    "C-vP~{$Ee_)6Txy=RC7-cBTelC;K=t|8Q^~M4*I>&gYZgTHcQRPXIrl#WBv(fW_0`x$Btc#%~#i%TPoE=6<93y<>CEvjd#$_}}K4"
    "c!mC(ZQ5Nn7?`o!-86{A*bmBJEpQEc`GL7*o4AqVf1A&Tz?y(K;(dpkp0Q@Xc1)hfGeUS9o)Mx3ac?88ghyE9Z~c#Gi=Dr3{*Q05"
    "%>mFFZxgUP3_gjN7@gpi2rR&uxC9MV8M`+J>EwV_Gl46C8_qybV?f$UbW2#ZFrF^KEW8Zl{@xCMH~+n3-e5`Na}K81=MWkM?+@&y"
    "2I<cPoq7EKo8|k8HHCg^kbbgmy8&f7NMrebpZS}xkQ3*K5f1sAe8{*v{^#%MWpJ*0%!$(q$lLvlz!uAC+9X{)*=HZ)!ac&@8+QTc"
    "%J$*p{)Zja<ac55GZ_^VMwN{CHQ?MeIp=VTa+(P}iqk9p&+)>|$>#*N=ZsS};GQu02+&qPU$7S$t<>dx1h)iVBbajf*<pZFjvcx`"
    "#ylRhtJnWGe*<moto(f)9=63k1Ow`O48RUf2cY2`-2<rJ*aOhbI_-sHqtkgn!Z?kB<M$x6F6=O!UIA{#*X|uF?oc>u`h5+Zvai=m"
    "o`Gd--lj)0G&(l@Tlnp5f=}Q%g<1M^%-Rk9gzeiMp)&R|pAIp55h0O~t_{2mV?Z|WLLS``|1)xBAL641z~h$##oBn62lWMi#j!w="
    "yA<HJiytE-m44e^S|04t_RsQYj|+TYM$B9*0|GCPwrTexRd55aDXMGqT))A~ofELNRL%|vC8$Ooa0hxFOV-BzdgN9c@9U9Ad+@ph"
    "x#b&+(QfHo?f>&`;{SVR-Q$sR?Kk-%@VWt<`x?(b^S9Tv{v7qw-U~kG7jGPoSo-RH!DzYh+ulbr=izuTWV~_MKIV$=8ioO-w;uy<"
    "9^V^wpWdGHPi?_~OWyU6nYO0HrDDX{>#;fQTi1g{+gpHInPFkj|A@v&5GLwp2nTh24_hB-?LQ!kQF+@ZmwN-}>-xE{w+y}A2o`ny"
    "?DSHm;eYnQc$n*F*4CO9=>&J8W7B|3x5^m(r=31&!gaLi7qPT&&^MJCEBdqeEvLOUM(!Etn0-E{-F?^ZAUoHT`VZ)fuitTY#wpYv"
    "ux}-n)JNy7{B@fDl>cr2Fyb;Wwkh-<&=c!_J3B-b8h}waF14Cd?_5Go5nYJ)4n0N*;{EfRb2TU4-E4E>{mZ(xe`s{>?YHtRzgy8x"
    "caZR=_cHHgf6L>pJPu2av*7*58=pMt;M<({=|=e#d<fs^W1RZGeT(~c?ELO9d7t+OPH{9A|9;zC^^w1u1E|}XYR(JIII{rUqLJA5"
    "+xq6bpV5Ki{N8{}V+9|$op&<6(dhuREc<4(?1zzkd1*kML1p=u*fsGYF*3M2wcW0CQZWc_9>sKTrD=%B9!E%r6o+7!uF-k~W6nA^"
    "?zTpELlS`Y_)RoxV(ij42<je>=*ygP!oM6xRd1yj^g)kbsE{AhJ<oyZo_<S5l|Ta?<(+fjv6wld&4XsMX%Aq3^P`^QL54ZkPGWsY"
    "o(xw!$~<`DXCmL4(_?KRse2rr-MiH?rnKe!ZUcvc2Ms1~2wS=9v>ZY^FO)UZOM6vZg_&nb$Iv&@N467e&-LY11#iGfOdjLw>^sP)"
    "e&cF!GSQNp89S)|)sEs&+b(!LSUki?98UZn<(9-^p2tniYxjicmshfj-i$O8tR?@C_NMX})cy59==kly%55LM3gmv0m4GPDuXnZ+"
    "6OF5xHdzcfPG}sW@zeT>SNYHHuxJ!J=;zH?x|LV#^dq4%TAL!~!PViSCO#2bUO_W#2M5g1hOdcTqr<Nl{U7C0%)w`mqCX&#_R6P="
    "NI8D9Odr8s^MAj7*k*hKPj-KL;+gKOeP3Yh`ILvT%^C5;?_nuRk+MGxh_rkC$=~CN?e$wc?W278A5RJYA1<yg;!yjV6JXHpH=c<7"
    "yz%Vp;pyPdda^tNe(HPX?=$o151Tg&Ui-f(5UZg;8<-58_rA^dC5|W7KLI*q4*i*UEa5hhW?L18nWiQ-@Efnw{t5i1=VLv?hS2b?"
    "!yM8O4g%Q8zz^DTQ}yTD{{iHLzAZO!XPvWaj(>EXlJgx}Gc;vlS$E{#IINgErx;p$7MoUV>pRmDUT2}sQxo3n7Y+E}-lx=gYXh&1"
    "$L$6UhCPe{O}N`uM4&~&$Fppz+_splP1Ug(br1l4be=LE#jIWS9rukiDDAc!5Q<H^v9W>28^nnhLr!hl{XWbv%5ZHw$EJ6*GM@32"
    "9Brigl*DWErv0{2%;)XcN43Q^>OA37YEWS%$6emp9k&8B+ZHoqtvTNGwP81P2RZIY`>fKyu^DZx^x92*Ik=XNvTZ$es-D__`@VXP"
    "M=E|$XGXx`Xxens(X=5%8x)vZMBdT>4u&^v^6(r2i+N<@_U1@U3?Ab#xpvG>!vXZ!X*fTsgOjD4S*F)a0@`w$YQst|b>7;v)#)l`"
    "<8d!flW@n%HSAF(Sm#8j=Gay2sB%_q8Xa{<Q1(rA@Ev#7XgDR2^Oic;{=O3%4xl=UQ=;#1!}glv>%-maUdPXyd$eJ{d21#B&!#Vm"
    "`HbF~N2X&ZdcvZ3#1Omz_a=YJNP8;>&_Y4R(d<}lKeWv8<J>`1{h)X3HwPQ+*ho$f45U7&OUL>sXUrrhUdQ_ea_jyI9n@a|zR{gX"
    "STQ#@W&>_t+_B%{qqWYoUawJx;MU8YGi#2!g=15=%TNcscB0B0r`H|(z^%P4v`f(Ij*a9t<eg+)p87Mdj}Edf|9)NtUZ-9;W)cUh"
    "a~8WbXO)~?ZZr1HFTD<ucHY{6>g>EVJGSK&z(BcnSu7IernMjfVg1jJUge-Q^<d_WZqcN}j{+kVTB7k*;iq5>Q7{W=P2LTrb;vq4"
    "@$v>i59ADj>6L$pX?U`=g&a-QQ;HdN$%N(fUi#KFZ!P&9Q{uE&r_t`<NW5>Yb4%ZBuH}J)^@(Ce0^})Tx|47eF~v*v4R!h(2szQ3"
    ">0tr^(iASyQRX;tFl>bA=m7gAvVk7x&|=t1U={oX8)FzKqNYR&ZzN+M4fn4UbAL|*7Y-LDepESjO$oi!)IkA1IgB1eu~8FXK~-$@"
    "+BY=dQ*}p8SdPdBa-33FaO)^G28wBYtZAKXY>K_gn!4NCFe)ZbuYvt01S7D=PF+mq5;&3kj(dGD=hgaH1Me(NyQ><f*Xa(MR>H{o"
    ">!fCY4fkG~5GNB@EFS_t8bf$$4(jZH+3*l`mUBxEHlMrK_=KEtf{!K<P3t(HS_cUq++1156RYf<JIgtBZr!w{;aq3{65*2w0x4%e"
    "16ar$Bam{7WZ%@Z(JHw};+zWR62$He`Zj6<JDcWQtF?=!eaG9qAPC}t_mApK3}NNI)<=ikb6bEWPb;mBVL2-=7UkfaMvhUWNSyUg"
    "Kq-TY34Ie(S-_m2F8kTJUDSYSXG;!RySYPz^NA(dLF_C?gv)5606B58b`VJGXdk&GyO;ZC_j1#2aZm404jQ;g{pBl;ohUb4?6=54"
    "M@O%Tom)%@pq`TuKH=<cU>xB?%sR8&=<=>-uUAV_6A4U+&Nhaib80(Y@CG2n0_*0m-zTr?{gxdsBU@}`+2Z#49qy3#r?pcyg;<<x"
    "^Cou1E>|V6$py=RgRuo-gpG7&()b;x-V$=~Gx8)abX+-GXJOQYQF1xQ8_Y>~ykox|9SoyY=P4&k=%Ob2&II=86{$JpI}=TNYsUL$"
    "&dH9N(7q&Ysbd#Q)WIY=rLfo+;jcZg<CSx68NypTYLh6m0+Z?s%H(U>hV6&ef@}!?zgdjofI}U&`Gg5SY>x^vXV_c|8Pyyo17~R1"
    "rVu!gIp_sUso4qyGQEL+1Q4ldIs(C-y`J)&wC>DXipd+$t~NK9_hRxm97v3sa|3`|&K?N09?+!b`5IWHEVc#OZR7E)ZQ98?TVAc_"
    "pFkHig_MEsdoinX<kD!x<T+|*`<%DdN$*~{v>;Zyg0*}J>yDgbZTnxL>=`A$!bond<k*hCLc2E#8^s11m^IM?UOtOWwB|nkYnFs{"
    "=ROG~mpOKuMbkz)Jr)hX2cphK(*nvcc2Z!crYV<u6F?9=gdi~x0_oJ0zL{fN*`2SHGXf<d@KD)+KUPhrA{Q;V_sazifOqnx15jVq"
    "LDP|g*4{EZa;Zl#p+VTw*CP`lUcG=-?N<9o@r4jaK3cONDbd;<s58sp)PTJ{JQx(vUa}a5;0&z^-UF%3v;*y~1Q89?HiH&%_)CI~"
    "dUQenRQwZwahxi_8yqA~pao<Cttm(X>IgdG>p`MBelM^<O|^}bn22A~2_AWn<9^E@ap;dC3w*E8#I5}1z@rAz_1|Ly5>C`Z2-1N("
    "8yHqcD9R0WGKheO10)Qk{9&7gVDSimb~LSNUy|7@XC(Y)fTSAX3XD`!<pwCKk-^M)t$}sp{*g;=GZQxX?&6vXq*mkk0@Bs^s^}XN"
    "A=^L$PdsD4L<{CLuw6TceS-Cfj&}4~{6V)Ir=w>28dGJG#=wnj?16-fPmaeNngW{DB6`Lgm}EP0%nK?e#9U<*_739oOkg}t$-m)S"
    ";)HrY#VmTU8oStf5^_JNKAC}GN-Sq{>wDjXZ-G~9=K29pYc{WeUHf3&m4juIXdfHL-#ZQ86!sx@5$}$RN%tPV`F%6wmY?{=9^PJN"
    "M?)81;N^0$8F}kmtOHplLzh;dKZCmK)O!CNY^viZn@|4V>|4B+UhFmY^I)gAUl_`80?ch&<F{Be@LzWrPmODHUg-xmTD0@x1agco"
    "myrmFSQNHtS6=*oR?H8NG8xmwb97jD$L88RZ0_%d<Hf#VH*(XSmM8jfGvoJ*9mDc=pK4#fm`~CMbFA{{qUKBRkB1%ge)7OtECHQL"
    "_L*(2o&;xMPDbfJ-#`X>rZ9=7=~Um$U^4vivHymLg9Jqj&^@(3ur5=9#e(V?XY5f}&HgWcFKfTM+qd<TLU}X16olr)o^*d=%vF2x"
    "f0A<cjm*Nr+<MSVkVn#fGcF33`GenH2KNw=4~+eFz*>v9BG^!a_Enfg|J^ii0)<_;n@AoEYNOrvE&p?#O)}vZtz889`^MF5@e~AN"
    "Zt+=EW`Z5jTFkiQ**<BmIa1~SBYtySytNGOPh1JuNoQC1e{*C|Fh$%mWRQFg!QSv&WVSfQweo+H;5y&67T7NCPh8}_-@s!uZ@*`m"
    "g*JOB?`@9!J)iQs1v6^KU}7@OuvVb^7G+KBBIfOsb$3pf|NFY*f9{8cr_J>>N(Os@1tqP+T&es77tb-i&%gdZg{`Wva+psKO<<88"
    "^iVLyLjK<dk)ogk=8LD7#l&l7`TScSw8v29$$mP$TBSVy@Be>YSC(wSZCf|=UKOVv_-V<JWGj+Y)|AR#viI-|0Qv0X>!Nu<Hk&gs"
    "9AsPB%lqOz)njS!g5<t<^RmQ#@m-1I%{MA|%0&n;j%OpCats(9me-0XlQ$l}i#I^8Z@SFgqIrEAS`X{y87=FBbu!+?19Q9!N7qPa"
    "UpRg89%^6V>!9&1I^o0AE7N(G(%iXuWov#{%loX$sry~kKFXw34%@*r+h5}!`&5?0G2nEzxyCs_3IYM}#>w4Co-hcDOZm<A_q>1#"
    "!gqQYW(Pm#k+1g`<xJCk{iNhVJi0q_oLF+gab>hU@p~=|@?1H7EL`C{H69<=y)37vXoh3MG8>iSd4Vx$+&zw^pegKlO3wYHuM`o9"
    "-!$v&dC{MgHgRrR45e@M9F!1Bw4_rt$E4ByVC)*-h-gLejqG=~C;Q!P_|!YwpSM-FKgXvfG62*IeqMMihPo*bQoG%feCb{DO}Q1|"
    "=%RgKtR6n`<`Kdt#bIg(-U;Ko`0ZLxI6mcLt}$<E9xs%}<m4PN>gG+Eqt=s~vfjIF`g(GXJMTrIt=EcY3nDMpGidO{Ixtg=32VB*"
    "=;WBUNc5(ZF6QQzwNl1lJVd~Kgg{o`sJ-c-<XUs;>01c>a11-0{F+BF@Q$!i5Bt~YY%85H9`;4hN0}7Gi660^lV-nH)A&Zs-<RV}"
    "dEZ064QQbVWc5neuJbk(BS!CUcPbTNT^C^lUuvK<PhYBkG=|M1e#-exW1X=U<&{Rod8yJ-nN(9~P63iN)9-SmQ@f;e>QZjQ?^DsF"
    "`cvPiG4oQ}p>g%jd-GFOp=;ht73*c}hpiZ!wBXWso7CT#rm{(U3ZhzOI@?WSZ&IJ6@i}Q0rn)Izb(mCR_@>9UQl00u>nwiP?dn-)"
    "@wlGU{c6t@&oKX;YDV14LK!)!^l?4eKAIPk8c*}gt;xiVH1(aO><9m$mqF-x_Yv3DjJ;Q=$!#;Pt%n_5)kA`p(E=mvdT7045lp2$"
    "M_BI!Tjpzr-I0uG%5~cI9IWHC@1cD{8t&M>XG5tyhwTjwzcSw|`<7&-#aSA>)H7fI%1RANYU8O^I~7zwmrPb_VpB==o)7IKfhegj"
    "%7@4kg}~{!ju}=|4G&kwL*PHV`ODe-<;+*Uwzw?4N|>ab5A#dDzU{eWQMOTCYMqCrlP!b7u*d)8``C}qJnSO#!T%&H2gBPA)5fr7"
    "q+L@QJr)^|WIk%q!zzudUf8QuKO`#+6~bzcD*t?-0cgl;#>WYhIjPt7)TD;lQ<F=er{KA4bQ>Tflw3cykCIDwrsu$+BCFnqLNk<;"
    "`sY9<EGKK@el`xZ-2tvEHR(9DXko;}e?nhKrRz8qbP<4pTF$WtoYbopYf`Bdy2(xjV!sbPRy^<=80Hq-Xvd*H-)!^vhq~6VqmVwc"
    "Z7ouKM&}VEbU3U*NHV!WrwViCNkt|N@z9R5hqTx69)Nj4pK$z>qR^%`*qwLf0nF;fG;3(5vho&NHYN|zVWx1Lmfe2&kJ)zkmVGF%"
    "h*ppqOey1|5dIU^2|O4c(QTx~OkF>!HV;#meBfd6Jx0KDYBG6cD&tVxg&v-|x^n8>B2N@>!mLJ=gbEL&LoYZEjUlh-!4`RTA<TCl"
    "y1{l<t6c|#YCp7dyr{+l8uma|V{o1$&R+f4A^501IV!*tUMO*Rl$!}DZyn6p^jl0XdG)rM+M<2R>JGeRV25S|v`W>3hjFE-@Cvin"
    "drRjfTMjw*Y$?ekE-6LZvDQ)i_PlYF2yrPb+*2k@N%sz}#G}HNP_s@Rw*DuFEw9}H(M9_4m0~OOZ|d0--6*aVx(;ytbRYv>2YiKj"
    "=FYFH<#Sv~<}PdIwUf%p<a2sN)xkOx*XaA8DL%1?k$P=k!6~lrHJt;<VlW(agN`zzE>r_s)X>Hj7f`=!F#^*!M59D779Vg3x1QH3"
    "izM_Oi|wcnZe@#a_DRY4?`*RWZ%`DWajSAIGQsiLVQk<#9)W87z4sZBC`C;D5HXE2y{4x8lBRtFz*3=oZxO9UT7&&?=X(Z48jnSi"
    "b&Jg;T06vP7R8k!O?%{LI~x;ql+?mg<m)^VwHZZ~why{44UPkeJ_bc$=8^tg;^ICe`pfUy%J2aZLx>}vEgl^boBG{%iemY0i&<UH"
    "hV7-8Q=8PFcGomTw%Ww`eOB6zVV>x(ekC78j?-d5D(^QW`*?SG7qz<<Pg4wi0Qh1qx(wyfDhJJG(iFWXj+@5JjObJ)`J6s>9jIcy"
    "QuOKgW~#%6ZiatwL|z-ulgekMJHP5Sclw6nlt?_r9qF+}<;NIg-x*1lDujFPzVmqEw;ErU>Gz>#xDOHkUh@Wb7ONVlF3`zhP}FTm"
    "=Du~}$)95ld1PrfxYJk+jw|O3ard=VAyjqmo5GNW{7?m%raH&!7OJDHVtK4$iTtB)mC^O2dJ1zT)I@{opi$1g4NdW&9{%dlf3cOJ"
    "FG3wQq*=b@^!44}<@7ZK<H6&|VE7}!evCm_CLZ_)12M|KZ`i+2JaA<e?8IO|Btb*%G7URO_i#Z>41(bgc0;81&4=<h6$X7a1y?Z`"
    "l3-k_OD9Z~@)M>+kf8+G6V$~nhoAcMfBRDf_1A7i64iskg9_oYJwhrbcxJo%!M0-q4dLgN>4l=oSJ}gj{;<`ZugC<|T`m;*;sK;M"
    "1^HC;pE>0foPMxFV7B!UMl*e_>nrqTqG48rKW!|f`jd#=Sk>se0GCK-aQj=2?z-^nh508H^ZMuic(}z@vc{tkEVdTag1Dcx=^sKZ"
    ")}eoh+ZPXnz^v+Qfxp(<l_i_H$u;M)Gb(+~>wN%9*UPxmdQjIsda3f<Dxe)~szD{bwrk*r;R5)c@g+|`{^>4&pCJ5NzqA`iyYfMK"
    ")F95|0{l-u9*DeOn?SXRm|6{;tvvpR4)wJ?2b*S~OKbP>(l$2WcWw0;Kaod8pDo%ve)v7rVRxBFv);W>`_Wk(@$N?X>W?OW_(%W9"
    "^Z)h(2a=#iJ25S#79Yf+stO7@x}5O!p5D#}jZrN&{zspnFnO~28C{qF8i`#v0)80VzkhUr3aH)uj{wXS7EtC%gLn&7R!r+34u3T-"
    "Q5<$@?^(cm=3xyqLWpWrrS%_#X{fShIi_aJRf2<Pa`l&>9(ogcRaShPCstB|lxRi|f`tg!TX>(c@*0A7l?B64fCiZ%4Pshkr#$W7"
    "AH;T_jm5E8>T?uO+}fy&LM=0kcK1Of42OKiwe@peE~x~1iqkz*u$TxrW)KN%x*Fus^dQp4biWWurS0~X0(`)*>vOuIM2jivVWP;C"
    "cjqn6OP-P4`_5;V8F|4|^<97sFvdCz!aiSrdmn+MqQ&%mJ!pw6GID6^Zf&01JUtM1G+cDz9$knj<)E(|x;m|Eu*SQtL~t1lx*F*>"
    "VHED2KKnu6+4u3i>^pxi+gvLJES^87XW4u71-1x>0$`-U=sTu+T5}Mao-9-EB3wk(w-D7vE1A-Ro`D{u-Bd;&k*?!H;keQfp%Ilw"
    "w2+5%yx|zr%FhTtvb-EbpwY?Iv^L;@HAdl(2Vs463LUUh{?y5HPevU_zV&g0K#G^+GoWghBQoH#<h!|fB5XO<>noOc09G~cJ^-nT"
    "H63NOy>-Yn*Xdrvqns$0V5ha_Rv3IrPXK9^cX^W|aB9g|5my9kM}F_I0_sv7O9G(=t(~T`Ug9BOtHVdcyVz_$eXnL)d(9o#s#RE^"
    "lyxh8uqUdqOwB_a)OXWdJ}dD*hk)5xP2u2)9zt&?KIbSxxF$~BR9@n3PQ90yoKyTa)Ae3rMRM7#Y{t%6S9wqnj%Cn>(<a8I>O&kz"
    "^AJ<+em4E6p2ChB!n;lkOllPtZB%XoU^MZdeBq`meFz?#n1S86*-rp$tkXgZtV=ooFIwpY(r6o6TljlUuX<PSfxlOUv8gr}o~PPe"
    "IGpN7;d#1D;+i(`uszi#jaYUrlX!qmXWrN4+<{d~vs&Ze(U8`7xu!4o1p!vncf>tbn-E7{{+7fG_>}Xef@@2+LQnxu1qHg6i*_Z>"
    "t^BY(R;y?JFFzQLnu;`|&`Mbz;I8#?DxH7@^Li&Q4R~sR%j(pxRKvhRMAL=jDlhr~)vd;cEp$W;Sl?=7TPUT3KthIToM6ZS?tu5L"
    "f)1fd%s|DmvlB_Vk;w9eGy{bK!v2K`kYV9vL8H{33=c25BG;YOu)?s~6oeA(kOMsUNnV<=&G?{ZL}A!D*DFATT^J3X+ZB+#ttC=$"
    "6POrHg$3mV?A|sEzq_v4y+#kU?#`N7!upDM8!S%!HoA`_z!q>FngEZm9vLDP>fR<eoL~qf{dFucI1gIMkeg*4P=+cChz~7f9TwKc"
    "^8|K@@pabO?ZZgNfJ8B{ZCO`aV*>+n#Bh_ae(u+d*4N^}zBa}va4n3%L-NY*iNfZ)89<ikG^2cC7WJ0k>c%w1&@+4|rjXGxF%u1p"
    "3LS3`9BPnP3`nE%qDc&144jfA*9Y~4$L?(gvUb;0DPw0_Yk$<Yfoz-9x2@xu!G!>C6K%GxAV%mctM3eC43(+YVa7o*Tyeo?K0=3|"
    "=r@DO&ky6ImhyfK*K8GLluqE<41pA4))=4({T2)!B{66)r-ev`05#S4^-euTR*gbut_<=KjzVjS@7koULTL7oZcl;P%b_C+g&xF>"
    "3=3nENX_{6T<gwBWhiP`q6eb27;?_w(L-iU%@|Xw{84jFaDi(~HFXTLxj;;+l)4gOyBQd}uTria7~D-=77X#}Fp5^>2kLW-=?_!*"
    "lnpVwP7@*}#$t1O!YAO~(-|iD9t#iy>Z`DuwD!hg>a_<0w#DEs@qqyDafP{7dND-_&lRxictw0GjPxH*r;^oz%rGYJs-cG*{C50C"
    "thmMnN47U7<Sv_$irVeK2gQxuCgh_Ijeym$YrJ=QSqLn@`Wsg^lpr{Leu4{o+?0##{xGEq+CN?#-w3Jgl_2lU80qkgF^oDid>#r|"
    "{bPV+X8<k7?Z-{SJ8^k(g$6@l$FF98k5_olMIClWqjzH`Tm$3vXuuo20GAkTSlA63MvobR=3&=tvDspKC`rE0p6S*68l*EPy#b2p"
    "P%{tywepo3|LByqSl0@**P@=G{j`2MbO6@R;;Pl13WoY+W*H_QK0?nO=aD9mShiT;?(h8%{WC`({2Qnn&EJLTiPkk_H+E+ud~@>7"
    "k~22-M;fR;QM^y^s~z8%Fve;wGZ`XVE|F_<s9p>gzt0-jMcrCtxcBOZCYli-p+~HQi>;MQ!1|QdVgmOFE~3<6!bkeR(|5Z!y!p<("
    "$gAsG6LmcAu=t7n5QhP;DK6~%D)V39FA;encFJ+*_DJ4iCC1L0E3uilO%KOp$U_0nG<_UzU0J<Ct?j1A&a+;nK_Z6Tma=h+jk$XD"
    "YqaiCDh;o6y8h1}b-HdkRdPZQvQ4XYAyN^S4s5Gct5Xr=7tZRF&fZ02^ZBvLHEoKd=c7m*4||l*y55GN!$#mMw2W3xN`<wddS6jT"
    "3Qm3sgM&?3D|>^jVAHN$Fkz}wad7SN6*^VwGkK~+q?<nj!w)7?Jq#{}X6B|#I`(EdMs@A!#oB8)z82077XQt!Q9Mwl11Aecvw<-s"
    "I%3R&$LZwn2fb}N;MjKAvH}iofxCprF%dNv#<BtEq;!|%yt}Mt=jVU#&c79fP;`F;pdXBB!@v$vasu`5T^mjyBL#otpKBro9MW9#"
    "E3gXZ8fi&0{dPLax=hcHz&nB=Y#;(5Z(t|Qb!!dtJe70Qebp=eg9BfnD!pr?4$wtJ{<&?yiReIQB<#7?$^a3XYwCoBYNRLM+OlsC"
    "14JzffFsiG<GF@S(gW{oJKc3rImi3Us*inrXSwz});bbMN8)k2tbO{nrQ2MKU4RVDHDT_)%{1Yp84x>&mK)GHa~;P5ZHGKh)EDXV"
    "p#6?@E#CpX@E`KH+%>-Q9cz5sco7Cm9|1iC1L%Ao^EOSN-@eV+xi*4;TzuAg@|E_?TdU8e*YFEZ^8Yt|upGYX+n+yw^IE`N%1E+U"
    "Sgwd$g%R!Rz~w>9h?2MWp*6&fQy(R;=)eCG(X`gf1zpi$+AFsX#`TnU3qx$l)~*AgM7|XrHo?KWdLzPdt@F?`6Jqso5E3xx5P>)="
    "kMU72l<U;-@s<|ZWGKhjE3ZSW+;x-Jhm3kUAX|*LjdBfnk8))}M95ZyZSxh5>9Q8aC}AK~U$NFKgLDIU&N$=%lZwLDWPbbRRilcW"
    "$s3_%Rwai&Xr&HU^4Y2D6~pZd-Wg48U~vGh1n*h}<i$lC*?93hNHmG#x1j1HOQ?AQfh^x|gxbKE>i|4*NB}4z{C&{E1z>qavlxID"
    "4cj9;jS<-aAQOeHZO{z>B(o^2;>F6gc6$TJL$?=r?fs1gfMdR_q!>*`*diSOJdx_Jh>z;)AEULSq7IN!W@cUUL*8=?h4VTh(9`4P"
    "z%-Ipro#&OEKI{6dK;rqLlqRMYqv2THMDq61qzFS_MxhnJFbir9>n)maODmQ5UDac^mvY;08K-Z*T;0EnYF%8BQoD3OIW+vG*0rW"
    "dPERdUo3nGkrMjBj%7N;2~5F?Lk8fOR2<?2{tD8(cA6eZ71%GBl1uBk==USw&Vlw2py&u;U`=nQ=WpgkIXc$T8&{s!3>jnPDZ|QG"
    ")5uUSQ8$<yDxx>p9Vp^jgC%1qtZ#}C3aeFg3B1^BddnJ`Qnj+O4p{;7Ek{qlXF90G!02!s9ZaX!joCjk(!yeJfCS7eXIqzZ^TO0g"
    "AT@;0mT?|C$uR`RS~4SK!i~2%I?tU9n09xL4w>{3>pG$+fV`gwx{wSt3#)xI^cc;9)9wiX?wBR`AkWrk)j`()=z1Ne0Y=2m);Tpq"
    "V&!^DPEk*ouDKH!<T$DqhnRtIsW?;+$D2cAz-&!+zYM`sg^j^bLBL&(eyzpb&9SHEp~+*=9JklK$DYKMG=-E-z9ZJAmEIlpPgUkw"
    "9iH-4=Em&yC}%**COct<L(2MdUU+Q4)Ld4<9>Y$@J*If9!DOw>{aw{_4JNnMa|$B=>bWqOZY=#(j_i&4&3UA9Xu4Z<E2YPu?3Ebv"
    "V8={ATfG@hh<$NfYVVpNx7+v6*?iPXhP-;eJ~Vb9kO-nPQv*O9kJfyw1I6ttBhIguz|A;LbwroF?<Ydb-5IEuk=h=gMb=l!)sQjd"
    "9*0g_ZT0Lu4JQQoYx0C3p9b#wkC${DShgG$cr1?t&8>AmvaTsA571=D^4DaLz=B5!$92QzE{#Pn1pl><6JYW=2IqouB^d>F@<vw7"
    "Q6E+6l}8oqoj$5ymgo7KK|f;3VnOp(>eOJu(ZT^tu=sf5b30X5GejkNu0?47H)83vSeAg?yRDEJDMn@<9TtNTw`Q$q4);UyV7T50"
    "Ff$pY7J9Uw;y8`iZ8mr_1X+CoP7Ko`(7@p2Q{y!Lx46u9;-JbmfS_r1Iwa1T9Sw>4W~@|L^Mq%U^2)oV%K=fL!s#R$>7<oTWJuG*"
    "$JOPj(_vJXBION`k2|qo1u@zB&TD#Xz*(Zk1x=~FE?0E@@r8_@Cw8vG@*L>|So0+n`$gdW(jq$2$3_UI#kqlqFA7lX_+Cc>2P2$s"
    "(!{LRh4>2(v7e`%=AV4mMdw!okX##Bm`?D%0Mk0(u4{ByHx4kD)u68pyL+*n19*cTYc;@W>K(uvS7P?k**(%p+be<2we~2WHq{^>"
    "WA~Tp(+wtZ&~$z^*aQ35G|La*hn`+?%4@I(V%*x9TQI-!#E>IzP0#|5J=Ja4D`7jiUUabB;5W&`yun}6@mJ~Lj6QN+Ty&hZ1v>pZ"
    "uWPsGIKInyiJ=_88#A4N^{#8~ymt#Qo_rVQg@H8s2L9!d@D7lkzUeXkHN9;90NW^=rgL-KKr+EE#Nn0}{Lx3{Oh3M{>^2#KRX*se"
    "rB%P%YH)lWo(Q+C{kc}?8;6{#WhP9FU-QsWTLOtuHpZ~#wRq^lr&!`xHGhs}kI`8@FBHPn6UP5|g`jEYT_XE;k^Siz_%R=}zC7d0"
    "KQJaYlo12=jSM9J$wTgEGXN6f$Lt6HBhiUpTN#qCN|OYX1wPP-<Du!UrLBwrxE?OC(X3mxEsrd@*=@x5BdR<fn*O2r#zXVVU}F?@"
    "No3<6*FgVp(8NFOIsZ}JU^r7{9RNH9JXEvs6J(bZd0aQ<sVbV*tx@zSN6~|y&{RNgN8K3YD(c2q^YICH)S8X^>$hQ3#h^86PFlRX"
    "HEGrbGY55B?J^{0Wx9;MZ_zTC7X2Lbeek?TUVeNz_~${tqWvyb^~b-(@Pii7Lj?j-550B4{m_i*5NApv7rZhc`yuS^=(_vLM)|e@"
    "$`EX^-}c*Yal*K$-ZKgzXhY^<|7n){T~r`Ho3=a=>wUWe=x|sGjEFmb&EiL~;t6!MVoq7RebjLa*z`Dfy7f`PAFnN>`Kmv@-Cr`T"
    "E)s-d4?ITF&2+H_$oxsa<d-twn>>E4?u{bhg3>KeCY{KO;*pN#s7<pSirS{zl^Sbtw@_3(KJ@)H4}Ea7>Tk*B?z8R>v2$+lFzfG;"
    "b<p<6E?%@aN?Pd}D5>ngL16@-C24mu3~o-^!t3CdO6L3B$<Jbm&UtLM6SOP5&JQDcXLa&UA4hsW()&?P`xp8?cux8{-s=JK<Ih>m"
    "b;utv5J=a9_7~po=2;8%a4*Bbal~L*_l99VUhzA99q~r@A^eY+&%kt8bJVb-tH+0($s=83E@M>jt>f8mwevdPnzVSdas4yjv?kc_"
    "JOxnHuoL|KmV;hJ+VvMvZ^zv?|6LP|cU&(1FMr!LyRvv3cQ%c5cf$kQosp=ho4$9Ee|*2&=C<h<==Y$XT^qDh(*2-s8w5dipR;Ec"
    ")F6~CGuv{uy3^aVnVFP0QF|ygqCtRq8P!pl?%8jC+O>x?zGQ9Q0}Xl8@4uu6PAzW0caDm$^ai%g^oq;&bL4%G^528!{Za>3`3F}S"
    "2-qJ4h`<KKh<{bfBz2kuIOhWo8DP^k`a>>=J<NzdZ7yuO9&`^gR-jBDwDW2W`rS2Rv{QwYS~Lx_xs%f+P6peRp$>&;68zQ%{TLqx"
    "H~28T6<uxUdPUH38B@#dBKYH)PaIW8$U_{;2)54fSB@$dJbv}B-a;!bc6`@5jWR!Os{CyqJPg1z)Wh`KKirZCq}>g125Z5CG&mYe"
    "I<^BR*A~OIVe0wvxGulLcSJIzZV%U^A+;uMQ1WvmTAtT+G3@eDl3^G@wq5?lGXT(?*IQuE4g0G1T&V%RJT@p^uE9UKtsqo*9c2@g"
    "V-kNj1ST|Ejz2zw51K0r=~H{ae`n^HS&G+}zyC+H^4j%uGW^6fTc)ideH-c@K2(0<&K#-tPQ7;tO(p1r6H6FGDa}_^7G|ii4<Fb+"
    "F+762#VaXIE+eqk=mDHuKpV3G#?Dv7eghr2MdH!&{9h_Yate+G=r|m4%_Q9o7=OzoQ|YKM6K075UcoP2MDd9u)_4EN1@GQ*wivf>"
    "1X#J!L$S=TP@&0fn~wBU_}3lHis71K^LlsWzqg1dF*WXk@7l4oScfZc*%b>*4gHT;{4oDz2M*i?(Dy;}cJ$KSk1C6=>7rxqyZ0M{"
    "yRtpn#Ur68SRmUM=DYNTS!>E;{}s6GJa%w|qrzAE<O!wsk9j$e@x3mvlh*oQAAB#6i_Mn@FG0UWZ;mdX8as^Rih3CUmRBEJ!E82W"
    "|1+-1@<Q?<dm!$?r%&1OPq++Y1@8TP_`>EH_2;iyFEZI#+z*l`bgtU@06&UupZ3Cs=ghM`$r0=0vyWiKHW1PW{SzCVPyPe&CJvrD"
    "U{CNV6TAU~!cW;eE}o)5sCFGH42CLqP*|FM>S{D#+Vv^Z%>j$APuXtreEuo($jF;+NaB-6BCOm#b$O5UbZdgy!>4Sk2Jo#uZSo5P"
    "uTNVJPx#B&svmY;zWWZCLFPN6980k$gTzWIZ<?#@gpa5$_?sv4zz?QL)NfjK!FB&@dO7H^zZuW+YAX;c$bn%L26mNKUSTlU;<g<6"
    "#&|#5Jl;b-)e|S1CS?h%k3MDN)?pd*X%B|X8)ZRw(WGmclxk>~nRF4?9+f<q2f_;}xhDFeN;x&@K`%9F@`Sq?e13HO9xx{TOc#Bp"
    "N7<Od(H{)PD+AYgb6HZ|-fMrG_}lKAH<mKh+ukmd%i8_!I!nQq{8}=6Y8m6rt_->zwAp|9BNkl9`E({DZlsQ3FBOB=PCZC3*+2g?"
    "5DgfByrnmuUM<pZ`_B958jnx77fm`H9i%$>3IoVK8S}^_yprlB&D(bgS2z->Fkjiej|J<c^SC_N5QUo$LPnyycYh2$$wRfS7n4#e"
    "@90x!Z*7E}R&gFspLAnIssMvX(nUN9D96LDj@swPEs~&k&hfS&{viHXihdZR&`<TtQ+K{Z%bH*QS0&3?Qp$5U`1h0Y`R-h<e=DWg"
    "Eb*e(d_L(v2er8f1JR5CI4DMo|2PtBi&!|bxRk8<xQ=oW>W1O<9BN}6wF9&W;}^Qzc6`Tp^xu^dAcj5klfF2lMtW*z?HpTYJlFX?"
    "x|g>I&qFu#{3_M#t!J%`=r$zsjMk74IO6(9KK$+gLPwcnobS87JdHcs4fplm;}k>JLT!I^dmKW}XcUsa0<<8Oi5$WkM)`O*&IkW{"
    "^dH8_5SB-4jJ<y3-<T;4up*L~47zNNaVHpvF7bn6ePgC1|A{Rk0haS<5m8x@Znw%WdCJUFnJ!t*uQN3D3Zu+i$}#arE$Myi_s}a@"
    "uC&4P^*s{lnVxgg39zR+^w%fDbQ#qt5pK8Xy*#r#!g@$_IN*=@DRcD2gZez%t6JV%JFiyY-{UkUms7(HHD2f+YgKU=7><!ZkJVxH"
    "p(YHRFKk{l|B}Z%SS{LL_fya*zU+)fZ{j$={}Se&3_7R%RWZaysP46+Vom-%E}C>{ld(sA!!Zv+8an_4gLbT6@_w3*gg4CggTxJ8"
    "*G$NyWw4}FUuN4*Z5G~&;q@!Nu?&SV@uVLUIW~Fuxc`%n=nWgF?ne#a%nAwY)PrQx{?GpcMy!Vt"
)))
COUNTRY_POLYS = {}  # code -> (center_vec, cos_radius, [rings])
for _code, _polys in _poly_raw.items():
    _rings = []
    _sx = _sy = _sz = 0.0
    _n = 0
    for _poly in _polys:
        for _ri, _ring in enumerate(_poly):
            _pts = []
            for _qx, _qy in _ring:
                _lon = _math.radians(_qx / 25)
                _lat = _math.radians(_qy / 25)
                _clat = _math.cos(_lat)
                _v = (_clat * _math.sin(_lon), _math.sin(_lat),
                      _clat * _math.cos(_lon))
                _pts.append(_v)
                if _ri == 0:
                    _sx += _v[0]; _sy += _v[1]; _sz += _v[2]; _n += 1
            if len(_pts) >= 3:
                _rx = sum(v[0] for v in _pts); _ry = sum(v[1] for v in _pts)
                _rz = sum(v[2] for v in _pts)
                _rl = _math.sqrt(_rx*_rx + _ry*_ry + _rz*_rz) or 1.0
                _rc = (_rx/_rl, _ry/_rl, _rz/_rl)
                _rmd = min(v[0]*_rc[0] + v[1]*_rc[1] + v[2]*_rc[2]
                           for v in _pts)
                _rings.append((_ri > 0, _pts, _rc, _rmd))
    if not _rings or not _n:
        continue
    _L = _math.sqrt(_sx*_sx + _sy*_sy + _sz*_sz) or 1.0
    _center = (_sx/_L, _sy/_L, _sz/_L)
    _min_dot = 1.0
    for _hole, _pts, _rc, _rmd in _rings:
        for _v in _pts:
            _dot = _v[0]*_center[0] + _v[1]*_center[1] + _v[2]*_center[2]
            _min_dot = min(_min_dot, _dot)
    COUNTRY_POLYS[_code] = (_center, _min_dot, _rings)
del _poly_raw
CENTROIDS = {"AD":(42.5,1.5),"AE":(24,54),"AF":(33,65),"AG":(17.05,-61.8),"AI":(18.25,-63.16666666),"AL":(41,20),"AM":(40,45),"AO":(-12.5,18.5),"AQ":(-90,0),"AR":(-34,-64),"AS":(-14.33333333,-170),"AT":(47.33333333,13.33333333),"AU":(-27,133),"AW":(12.5,-69.96666666),"AX":(60.116667,19.9),"AZ":(40.5,47.5),"BA":(44,18),"BB":(13.16666666,-59.53333333),"BD":(24,90),"BE":(50.83333333,4),"BF":(13,-2),"BG":(43,25),"BH":(26,50.55),"BI":(-3.5,30),"BJ":(9.5,2.25),"BL":(18.5,-63.41666666),"BM":(32.33333333,-64.75),"BN":(4.5,114.66666666),"BO":(-17,-65),"BQ":(12.18,-68.25),"BR":(-10,-55),"BS":(24.25,-76),"BT":(27.5,90.5),"BV":(-54.43333333,3.4),"BW":(-22,24),"BY":(53,28),"BZ":(17.25,-88.75),"CA":(60,-95),"CC":(-12.5,96.83333333),"CD":(0,25),"CF":(7,21),"CG":(-1,15),"CH":(47,8),"CI":(8,-5),"CK":(-21.23333333,-159.76666666),"CL":(-30,-71),"CM":(6,12),"CN":(35,105),"CO":(4,-72),"CR":(10,-84),"CU":(21.5,-80),"CV":(16,-24),"CW":(12.116667,-68.933333),"CX":(-10.5,105.66666666),"CY":(35,33),"CZ":(49.75,15.5),"DE":(51,9),"DJ":(11.5,43),"DK":(56,10),"DM":(15.41666666,-61.33333333),"DO":(19,-70.66666666),"DZ":(28,3),"EC":(-2,-77.5),"EE":(59,26),"EG":(27,30),"EH":(24.5,-13),"ER":(15,39),"ES":(40,-4),"ET":(8,38),"FI":(64,26),"FJ":(-18,175),"FK":(-51.75,-59),"FM":(6.91666666,158.25),"FO":(62,-7),"FR":(46,2),"GA":(-1,11.75),"GB":(54,-2),"GD":(12.11666666,-61.66666666),"GE":(42,43.5),"GF":(4,-53),"GG":(49.46666666,-2.58333333),"GH":(8,-2),"GI":(36.13333333,-5.35),"GL":(72,-40),"GM":(13.46666666,-16.56666666),"GN":(11,-10),"GP":(16.25,-61.583333),"GQ":(2,10),"GR":(39,22),"GS":(-54.5,-37),"GT":(15.5,-90.25),"GU":(13.46666666,144.78333333),"GW":(12,-15),"GY":(5,-59),"HK":(22.267,114.188),"HM":(-53.1,72.51666666),"HN":(15,-86.5),"HR":(45.16666666,15.5),"HT":(19,-72.41666666),"HU":(47,20),"ID":(-5,120),"IE":(53,-8),"IL":(31.47,35.13),"IM":(54.25,-4.5),"IN":(20,77),"IO":(-6,71.5),"IQ":(33,44),"IR":(32,53),"IS":(65,-18),"IT":(42.83333333,12.83333333),"JE":(49.25,-2.16666666),"JM":(18.25,-77.5),"JO":(31,36),"JP":(36,138),"KE":(1,38),"KG":(41,75),"KH":(13,105),"KI":(1.41666666,173),"KM":(-12.16666666,44.25),"KN":(17.33333333,-62.75),"KP":(40,127),"KR":(37,127.5),"KW":(29.5,45.75),"KY":(19.5,-80.5),"KZ":(48,68),"LA":(18,105),"LB":(33.83333333,35.83333333),"LC":(13.88333333,-60.96666666),"LI":(47.26666666,9.53333333),"LK":(7,81),"LR":(6.5,-9.5),"LS":(-29.5,28.5),"LT":(56,24),"LU":(49.75,6.16666666),"LV":(57,25),"LY":(25,17),"MA":(32,-5),"MC":(43.73333333,7.4),"MD":(47,29),"ME":(42.5,19.3),"MF":(18.08333333,-63.95),"MG":(-20,47),"MH":(9,168),"MK":(41.83333333,22),"ML":(17,-4),"MM":(22,98),"MN":(46,105),"MO":(22.16666666,113.55),"MP":(15.2,145.75),"MQ":(14.666667,-61),"MR":(20,-12),"MS":(16.75,-62.2),"MT":(35.83333333,14.58333333),"MU":(-20.28333333,57.55),"MV":(3.25,73),"MW":(-13.5,34),"MX":(23,-102),"MY":(2.5,112.5),"MZ":(-18.25,35),"NA":(-22,17),"NC":(-21.5,165.5),"NE":(16,8),"NF":(-29.03333333,167.95),"NG":(10,8),"NI":(13,-85),"NL":(52.5,5.75),"NO":(62,10),"NP":(28,84),"NR":(-0.53333333,166.91666666),"NU":(-19.03333333,-169.86666666),"NZ":(-41,174),"OM":(21,57),"PA":(9,-80),"PE":(-10,-76),"PF":(-15,-140),"PG":(-6,147),"PH":(13,122),"PK":(30,70),"PL":(52,20),"PM":(46.83333333,-56.33333333),"PN":(-25.06666666,-130.1),"PR":(18.25,-66.5),"PS":(31.9,35.2),"PT":(39.5,-8),"PW":(7.5,134.5),"PY":(-23,-58),"QA":(25.5,51.25),"RE":(-21.15,55.5),"RO":(46,25),"RS":(44,21),"RU":(60,100),"RW":(-2,30),"SA":(25,45),"SB":(-8,159),"SC":(-4.58333333,55.66666666),"SD":(15,30),"SE":(62,15),"SG":(1.36666666,103.8),"SH":(-15.95,-5.72),"SI":(46.11666666,14.81666666),"SJ":(78,20),"SK":(48.66666666,19.5),"SL":(8.5,-11.5),"SM":(43.76666666,12.41666666),"SN":(14,-14),"SO":(10,49),"SR":(4,-56),"SS":(7,30),"ST":(1,7),"SV":(13.83333333,-88.91666666),"SX":(18.033333,-63.05),"SY":(35,38),"SZ":(-26.5,31.5),"TC":(21.75,-71.58333333),"TD":(15,19),"TF":(-49.25,69.167),"TG":(8,1.16666666),"TH":(15,100),"TJ":(39,71),"TK":(-9,-172),"TL":(-8.83333333,125.91666666),"TM":(40,60),"TN":(34,9),"TO":(-20,-175),"TR":(39,35),"TT":(11,-61),"TV":(-8,178),"TW":(23.5,121),"TZ":(-6,35),"UA":(49,32),"UG":(1,32),"UM":(19.3,166.633333),"US":(38,-97),"UY":(-33,-56),"UZ":(41,64),"VA":(41.9,12.45),"VC":(13.25,-61.2),"VE":(8,-66),"VG":(18.431383,-64.62305),"VI":(18.35,-64.933333),"VN":(16.16666666,107.83333333),"VU":(-16,167),"WF":(-13.3,-176.2),"WS":(-13.58333333,-172.33333333),"XK":(42.666667,21.166667),"YE":(15,48),"YT":(-12.83333333,45.16666666),"ZA":(-29,24),"ZM":(-15,30),"ZW":(-20,30)}


def load_font(size, bold=False):
    for path in FONT_CANDIDATES:
        p = path
        if bold:
            p = (path.replace("Regular", "Bold")
                     .replace("DejaVuSans.ttf", "DejaVuSans-Bold.ttf"))
        if os.path.exists(p):
            return ImageFont.truetype(p, size)
    return ImageFont.load_default()


# Larger type, fewer rows: readability beats density on 320x170.
F_TITLE = load_font(16, bold=True)
F_ROW = load_font(14)
F_ROW_BOLD = load_font(14, bold=True)
F_SMALL = load_font(12)
TRACKING = 0.7  # extra letter spacing, helps dyslexic readers


def text_w(draw, text, font):
    return draw.textlength(text, font=font) + TRACKING * max(0, len(text) - 1)


def draw_text(draw, xy, text, font, fill):
    x, y = xy
    for ch in text:
        draw.text((x, y), ch, font=font, fill=fill)
        x += draw.textlength(ch, font=font) + TRACKING
    return x


def truncate(draw, text, font, max_w):
    if text_w(draw, text, font) <= max_w:
        return text
    while text and text_w(draw, text + "...", font) > max_w:
        text = text[:-1]
    return text + "..."


def fetch_json(relpath, max_age=21600):
    """Fetch a dataset JSON file with a disk cache. Returns parsed JSON."""
    os.makedirs(CACHE, exist_ok=True)
    cache_file = os.path.join(CACHE, relpath.replace("/", "_"))
    if os.path.exists(cache_file) and time.time() - os.path.getmtime(cache_file) < max_age:
        with open(cache_file, "rb") as f:
            return json.loads(f.read().decode("utf-8"))
    req = urllib.request.Request(f"{BASE}/{relpath}",
                                 headers={"User-Agent": "famelack-zero-cardputerzero"})
    with urllib.request.urlopen(req, timeout=20) as r:
        data = r.read()
    with open(cache_file, "wb") as f:
        f.write(data)
    return json.loads(data.decode("utf-8"))


LOAD_TIMEOUT = 12    # seconds without a first frame before giving up
STALL_TIMEOUT = 15   # seconds without a new frame mid-stream


def pick_rendition(probe_csv):
    """From ffprobe csv (index,codec_type,height) pick the smallest
    video rendition at least 170px tall - decoding 1080p to show
    320x170 wastes CPU and is a main source of lag/drift. Falls back
    to the largest available, or None if no video stream."""
    vids = []
    for line in probe_csv.splitlines():
        parts = line.strip().split(",")
        if len(parts) >= 3 and parts[1] == "video":
            try:
                vids.append((int(parts[0]), int(parts[2] or 0)))
            except ValueError:
                vids.append((int(parts[0]), 0))
    if not vids:
        return None
    tall = [v for v in vids if v[1] >= 170]
    if tall:
        return min(tall, key=lambda v: v[1])[0]
    return max(vids, key=lambda v: v[1])[0]


class Player:
    """Stream playback via an ffmpeg subprocess.

    ffmpeg reports progress on stdout; a reader thread tracks the frame
    counter so a stream that hangs while loading (or stalls mid-play)
    is detected instead of looking frozen forever.
    """

    def __init__(self):
        self.proc = None
        self.station = None
        self.started = 0
        self.frame = 0
        self.frame_at = 0
        self.audio = True
        self._log = None
        self._reader = None

    def play(self, station, audio=True, vindex=0):
        self.stop()
        url = station["sources"]["streams"][0]
        # Verified on Gh0st OS hardware: mpv has no fbdev output; ffmpeg
        # writing RGB565 to the panel + PulseAudio (PipeWire) works.
        fb = find_fb()
        # A/V sync: genpts + fps filter (constant frame rate with
        # real timestamps) + aresample async (audio stretched/squeezed
        # to the timestamps) keeps sound and picture together over
        # time instead of drifting apart after a few minutes.
        # -re: read at native speed. HLS arrives in multi-second
        # chunks; without it ffmpeg decodes each chunk in a burst,
        # picture goes out immediately and sound queues behind it.
        # (Lesson from robmac21/tablo-zero, same device/OS.)
        base = ["ffmpeg", "-hide_banner", "-loglevel", "warning",
                "-progress", "pipe:1", "-stats_period", "0.5",
                "-fflags", "+genpts",
                "-thread_queue_size", "512",
                "-re", "-threads:v", "3",
                "-rw_timeout", "8000000",
                "-reconnect", "1", "-reconnect_streamed", "1",
                "-reconnect_delay_max", "5", "-i", url]
        # setpts holds the picture 150ms: sound reaches the speaker
        # later than ffmpeg produces it (PipeWire buffers).
        video = ["-map", f"0:{vindex}",
                 "-vf", ("yadif=mode=0:deint=interlaced,fps=20,"
                         "scale=320:170:force_original_aspect_ratio=decrease"
                         ":flags=fast_bilinear,pad=320:170:(ow-iw)/2:(oh-ih)/2,"
                         "setpts=PTS+0.15/TB"),
                 "-avoid_negative_ts", "make_zero",
                 "-pix_fmt", "rgb565le", "-f", "fbdev", fb]
        # buffer_duration: without it PulseAudio queues ~2s of sound,
        # running well behind the picture (tablo-zero finding).
        sound = ["-map", "0:a:0?", "-ac", "2", "-ar", "48000",
                 "-af", "aresample=async=1000:first_pts=0",
                 "-avoid_negative_ts", "make_zero",
                 "-name", "Famelack Zero", "-buffer_duration", "150",
                 "-f", "pulse", "default"]
        attempts = [(True, base + video + sound), (False, base + video)] \
            if audio else [(False, base + video)]
        for with_audio, cmd in attempts:
            try:
                os.makedirs(STATE, exist_ok=True)
                self._log = open(os.path.join(STATE, "player.log"), "ab")
                self._log.write(("CMD: " + " ".join(cmd) + "\n").encode())
                self._log.flush()
                self.frame = 0
                self.started = self.frame_at = time.time()
                self.proc = subprocess.Popen(
                    cmd, stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE, stderr=self._log)
                self._reader = threading.Thread(
                    target=self._read_progress, args=(self.proc,),
                    daemon=True)
                self._reader.start()
                time.sleep(0.7)
                if self.proc.poll() is None:
                    self.audio = with_audio
                    break
                self._close_log()
                self.proc = None
            except FileNotFoundError:
                self._close_log()
                self.proc = None
        self.station = station if self.proc else None
        return self.proc is not None

    def _read_progress(self, proc):
        try:
            for raw in proc.stdout:
                line = raw.decode("utf-8", "replace").strip()
                if line.startswith("frame="):
                    try:
                        n = int(line[6:])
                    except ValueError:
                        continue
                    if n > self.frame:
                        if self.frame == 0 and self._log:
                            try:
                                self._log.write(b"FIRST FRAME\n")
                                self._log.flush()
                            except Exception:
                                pass
                        self.frame = n
                        self.frame_at = time.time()
        except Exception:
            pass

    def _close_log(self):
        if self._reader and self._reader.is_alive():
            self._reader.join(timeout=0.5)
        self._reader = None
        if self._log:
            try:
                self._log.close()
            except Exception:
                pass
            self._log = None

    def stop(self):
        if self.proc and self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                try:
                    self.proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    pass
        self._close_log()
        self.proc = None
        self.station = None
        self.frame = 0

    @property
    def playing(self):
        return self.proc is not None and self.proc.poll() is None

    def stalled(self, now=None):
        if not self.playing:
            return False
        now = time.time() if now is None else now
        if self.frame == 0:
            return now - self.started > LOAD_TIMEOUT
        return now - self.frame_at > STALL_TIMEOUT


class App:
    def __init__(self):
        self.screen = "home"          # home | list | search
        self.home_items = ["Favorites", "Countries", "Categories"]
        self.home_idx = 0
        self.title = ""
        self.items = []               # list of (label, payload)
        self.idx = 0
        self.offset = 0
        self.mode = None              # favorites | countries | categories | channels
        self.channels = []
        self.search_text = ""
        self.all_items = []       # unfiltered list items
        self.filter_text = None   # None = not filtering
        self.failed = self._load_failed()  # nanoids shown red until they play
        self.recent_ok = self._load_recent()  # nanoid -> last played ts
        self._status_until = 0
        self.toast = None
        self.toast_until = 0
        self.globe_lon = 20.0
        self.globe_lat = 20.0
        self.globe_zoom = 1.0
        self._globe_frame_at = 0
        self._globe_tick_at = 0
        self._probe_seq = 0  # cancels a pending probe on Esc/new pick
        self.status = "Loading dataset..."
        self.dataset_status = self.status
        self.player = Player()
        self._was_playing = False
        self.favorites = self._load_favorites()
        self.countries = None
        self.dirty = True
        self.running = True
        threading.Thread(target=self._load_countries, daemon=True).start()

    # ---------- data ----------
    @staticmethod
    def _fav_keys(station):
        """Identity of a channel for favorites: dataset id and stream
        URL. The same channel can appear under different ids (e.g.
        country vs category lists); either match means duplicate."""
        keys = set()
        if station.get("nanoid"):
            keys.add(("id", station["nanoid"]))
        try:
            keys.add(("url", station["sources"]["streams"][0]))
        except Exception:
            pass
        return keys

    def _is_favorite(self, station):
        keys = self._fav_keys(station)
        return any(keys & self._fav_keys(f) for f in self.favorites)

    def _load_favorites(self):
        try:
            with open(os.path.join(STATE, "favorites.json")) as f:
                favs = json.load(f)
        except Exception:
            return []
        seen, out = set(), []
        for fav in favs:  # drop duplicates if the file ever gained any
            keys = self._fav_keys(fav)
            if keys & seen:
                continue
            seen |= keys
            out.append(fav)
        return out[:15]

    def _save_favorites(self):
        os.makedirs(STATE, exist_ok=True)
        with open(os.path.join(STATE, "favorites.json"), "w") as f:
            json.dump(self.favorites, f)

    def _load_failed(self):
        try:
            with open(os.path.join(STATE, "failed.json")) as f:
                return {n for n in json.load(f) if n}
        except Exception:
            return set()

    def _save_failed(self):
        try:
            os.makedirs(STATE, exist_ok=True)
            with open(os.path.join(STATE, "failed.json"), "w") as f:
                json.dump(sorted(self.failed), f)
        except Exception:
            pass

    def _load_recent(self):
        try:
            with open(os.path.join(STATE, "recent_ok.json")) as f:
                return {k: v for k, v in json.load(f).items()
                        if time.time() - v < 86400}
        except Exception:
            return {}

    def _save_recent(self):
        try:
            os.makedirs(STATE, exist_ok=True)
            with open(os.path.join(STATE, "recent_ok.json"), "w") as f:
                json.dump(self.recent_ok, f)
        except Exception:
            pass

    def _mark_failed(self, station):
        # Red until a later attempt actually produces a first frame;
        # persisted so the mark survives closing the app.
        nanoid = station.get("nanoid") if station else None
        if nanoid:
            self.failed.add(nanoid)
            self._save_failed()
            # A failure revokes trusted status: probe it next time.
            if self.recent_ok.pop(nanoid, None) is not None:
                self._save_recent()
        self.status = "Channel failed to load"
        self.show_toast("Channel failed to load")
        self._status_until = time.time() + 2
        self.dirty = True

    def _load_countries(self):
        try:
            meta = fetch_json("countries_metadata.json")
            self.countries = sorted(
                [(v["country"], code, v["channelCount"])
                 for code, v in meta.items() if v.get("hasChannels")])
            total = sum(c[2] for c in self.countries)
            self.status = f"{total:,} channels, {len(self.countries)} countries"
        except Exception as e:
            self.status = f"Dataset load failed: {e}"
        self.dataset_status = self.status
        self.dirty = True

    def _open_list(self, mode, title, items):
        self.mode, self.title, self.items = mode, title, items
        self.all_items = items
        self.filter_text = None
        self.idx = self.offset = 0
        self.screen = "list"
        self.dirty = True

    def _open_channels(self, title, relpath):
        self.status = f"Loading {title}..."
        self.dirty = True

        def work():
            try:
                data = fetch_json(relpath)
                channels = [s for s in data
                            if s.get("sources", {}).get("streams")]
                channels.sort(key=lambda s: s["name"].lower())
                self.channels = channels
                self._open_list("channels", title,
                                [(s["name"], s) for s in channels])
                self.status = f"{len(channels)} channels - Tab: favorite"
            except Exception as e:
                self.status = f"Load failed: {e}"
            self.dirty = True
        threading.Thread(target=work, daemon=True).start()

    # ---------- input ----------
    def key(self, k):
        if k == "q" and self.screen == "home":
            self.running = False
            return
        if self.screen == "home":
            if k == "up":
                self.home_idx = (self.home_idx - 1) % len(self.home_items)
            elif k == "down":
                self.home_idx = (self.home_idx + 1) % len(self.home_items)
            elif k in ("enter", "right"):
                self._home_select()
            elif k == "esc":
                pass  # never self-close on bare Esc; launcher handles close
        elif self.screen == "search":
            if k == "esc":
                self.screen = "home"
            elif k == "backspace":
                self.search_text = self.search_text[:-1]
            elif k == "enter":
                self._do_search()
            elif len(k) == 1 and k.isprintable():
                self.search_text += k
        else:  # list
            if self.filter_text is not None:
                if k == "esc":
                    self.filter_text = None
                    self.items = self.all_items
                    self.idx = self.offset = 0
                elif k == "backspace":
                    self.filter_text = self.filter_text[:-1]
                    self._apply_filter()
                elif k == "enter":
                    self.filter_text = None
                    self._list_select()
                elif k == "up" and self.items:
                    self.idx = (self.idx - 1) % len(self.items)
                elif k == "down" and self.items:
                    self.idx = (self.idx + 1) % len(self.items)
                elif len(k) == 1 and k.isprintable():
                    self.filter_text += k
                    self._apply_filter()
                self.dirty = True
                return
            if k == "up" and self.items:
                self.idx = (self.idx - 1) % len(self.items)
            elif k == "down" and self.items:
                self.idx = (self.idx + 1) % len(self.items)
            elif k == "left" and self.items:   # page up (wraps)
                self.idx = (self.idx - 7) % len(self.items)
            elif k == "right" and self.items:  # page down (wraps)
                self.idx = (self.idx + 7) % len(self.items)
            elif k in ("/", "s") and self.mode in ("countries", "channels"):
                self.filter_text = ""
                self.status = "Type to filter, Enter select, Esc clear"
            elif k == "esc":
                self._probe_seq += 1  # cancel any pending channel check
                if self.player.playing:
                    self.player.stop()
                    self.status = "Stopped"
                else:
                    self.screen = "home"
            elif k in ("f", "tab") and self.mode == "channels" and self.items:
                self._toggle_favorite(self.items[self.idx][1])
            elif k in ("enter",):
                self._list_select()
        self.dirty = True

    def _apply_filter(self):
        q = self.filter_text.lower()
        self.items = [it for it in self.all_items if q in it[0].lower()]
        self.idx = self.offset = 0
        self.status = f"Filter: {self.filter_text}_  ({len(self.items)} matches)"

    def _home_select(self):
        choice = self.home_items[self.home_idx]
        if choice == "Favorites":
            self.channels = self.favorites
            self._open_list("channels", "Favorites",
                            [(s["name"], s) for s in self.favorites])
            self.status = f"{len(self.favorites)} favorites (Tab toggles)"
        elif choice == "Countries":
            if self.countries is None:
                self.status = "Still loading countries..."
                return
            self._open_list("countries", "Countries",
                            [(f"{name} ({count})", code)
                             for name, code, count in self.countries])
        elif choice == "Categories":
            self._open_list("categories", "Categories",
                            [(c.replace("-", " ").title(), c) for c in CATEGORIES])
        elif choice == "Search":
            self.screen = "search"
            self.search_text = ""

    def _list_select(self):
        if not self.items:
            return
        label, payload = self.items[self.idx]
        if self.mode == "countries":
            name = label.rsplit(" (", 1)[0]
            self._open_channels(name, f"countries/{payload.lower()}.json")
        elif self.mode == "categories":
            self._open_channels(label, f"categories/{payload}.json")
        elif self.mode == "channels":
            station = payload
            self._probe_seq += 1
            if self.player.playing and self.player.station is station:
                self.player.stop()
                self.status = "Stopped"
            else:
                if (self._is_favorite(station)
                        or station.get("nanoid") in self.recent_ok):
                    # Trusted channel: play immediately, no probe delay.
                    if self.player.play(station):
                        self.status = f"Loading: {station['name']} (Esc stops)"
                        self.show_toast(f"Loading {station['name']}...")
                    else:
                        self._mark_failed(station)
                else:
                    self.show_toast(f"Checking {station['name']}...")
                    threading.Thread(target=self._probe_and_play,
                                     args=(station, self._probe_seq),
                                     daemon=True).start()

    def _probe_and_play(self, station, seq):
        url = station["sources"]["streams"][0]
        try:
            r = subprocess.run(
                ["ffprobe", "-v", "error", "-rw_timeout", "3000000",
                 "-show_entries", "stream=index,codec_type,height",
                 "-of", "csv=p=0", url],
                capture_output=True, timeout=6)
            vindex = pick_rendition(r.stdout.decode("utf-8", "replace"))
            ok = r.returncode == 0 and vindex is not None
        except Exception:
            ok, vindex = False, 0
        if seq != self._probe_seq:
            return  # user moved on while checking; do not play/mark
        if not ok:
            self._mark_failed(station)
            return
        if self.player.play(station, vindex=vindex or 0):
            self.status = f"Loading: {station['name']} (Esc stops)"
            self.show_toast(f"Loading {station['name']}...")
        else:
            self._mark_failed(station)
        self.dirty = True

    def _toggle_favorite(self, station):
        if self._is_favorite(station):
            keys = self._fav_keys(station)
            self.favorites = [s for s in self.favorites
                              if not (keys & self._fav_keys(s))]
            self.status = f"Removed favorite: {station['name']}"
            self.show_toast("Removed from favorites")
        elif len(self.favorites) >= 15:
            self.status = "Favorites full (15 max) - Tab removes one"
            self.show_toast("Favorites full (15 max)")
            return
        else:
            self.favorites.append(station)
            self.status = f"Favorited ({len(self.favorites)}/15): {station['name']}"
            self.show_toast(f"Favorited ({len(self.favorites)}/15)")
        self._save_favorites()

    def _do_search(self):
        query = self.search_text.strip().lower()
        if not query:
            return
        self.status = f"Searching '{query}' in favorites + loaded lists..."
        pool = self.favorites + [s for s in self.channels
                                 if s not in self.favorites]
        hits = [s for s in pool if query in s["name"].lower()]
        self.channels = hits
        self._open_list("channels", f"Search: {query}",
                        [(s["name"], s) for s in hits])
        self.status = f"{len(hits)} matches (open a country first for more)"

    # ---------- rendering ----------
    def show_toast(self, text, seconds=1.5):
        self.toast = text
        self.toast_until = time.time() + seconds
        self.dirty = True

    def tick(self):
        if self.screen == "home":
            now = time.time()
            dt = min(0.1, now - self._globe_tick_at) if self._globe_tick_at else 0.033
            self._globe_tick_at = now
            self.globe_lon = (self.globe_lon + dt * 6.0 + 180) % 360 - 180
            self.globe_lat += (22.0 - self.globe_lat) * min(1.0, dt * 2)
            self.globe_zoom = 1.0
            if now - self._globe_frame_at > 0.066:  # ~15 fps is plenty
                self._globe_frame_at = now
                self.dirty = True
        if self.screen == "list" and self.mode == "countries" and self.items:
            now = time.time()
            dt = min(0.1, now - self._globe_tick_at) if self._globe_tick_at else 0.033
            self._globe_tick_at = now
            code = self.items[self.idx][1]
            tlat, tlon = CENTROIDS.get(code, (self.globe_lat, self.globe_lon))
            # Frame-rate independent easing: same motion at any fps.
            k = 1 - 2.718281828 ** (-dt * 5.0)
            dlon = (tlon - self.globe_lon + 180) % 360 - 180
            self.globe_lon = (self.globe_lon + dlon * k + 180) % 360 - 180
            self.globe_lat += (tlat - self.globe_lat) * k
            self.globe_zoom += (2.4 - self.globe_zoom) * k
            if now - self._globe_frame_at > 0.033:
                self._globe_frame_at = now
                self.dirty = True
        if not (self.screen == "list" and self.mode == "countries") \
                and self.screen != "home":
            self.globe_zoom = 1.0
            self._globe_tick_at = 0
        if self.toast and time.time() > self.toast_until:
            self.toast = None
            self.dirty = True
        if self._status_until and time.time() > self._status_until:
            self._status_until = 0
            if self.mode == "channels" and self.screen == "list":
                self.status = f"{len(self.items)} channels - Tab: favorite, S: search"
            elif self.screen == "home":
                self.status = self.dataset_status
            self.dirty = True
        playing = self.player.playing
        if playing and self.player.frame > 0 and self.player.station:
            nanoid = self.player.station.get("nanoid")
            if nanoid in self.failed:
                self.failed.discard(nanoid)
                self._save_failed()
                self.dirty = True
            # Remember it really played, so the next start within
            # 24h skips the probe (v0.2.4 loaded this file but
            # never wrote it).
            if nanoid and time.time() - self.recent_ok.get(nanoid, 0) > 300:
                self.recent_ok[nanoid] = time.time()
                self._save_recent()
            if self.status.startswith("Loading"):
                self.status = f"Playing: {self.player.station['name']}"
                self.dirty = True
        if playing and self.player.stalled():
            station = self.player.station
            # One silent retry: a blocked audio path can stall the
            # whole ffmpeg pipeline even when the stream itself is fine.
            if self.player.audio and self.player.play(station, audio=False):
                self.status = f"Retrying without sound: {station['name']}"
                self.show_toast("Retrying...")
                self._was_playing = True
                self.dirty = True
                return
            self.player.stop()
            self._mark_failed(station)
            self._was_playing = False
            return
        if self._was_playing and not playing and self.player.station:
            self._mark_failed(self.player.station)
            self.player.station = None
        self._was_playing = playing

    def render(self):
        img = Image.new("RGB", (W, H), BG)
        d = ImageDraw.Draw(img)
        if self.screen == "home":
            # Slowly spinning transparent globe behind everything;
            # header/footer drawn over it clip its edges.
            self._draw_globe(d, img, 272, 84, 58, None, alpha=0.32)
        # header
        d.rectangle([0, 0, W, 26], fill=BAR)
        d.rectangle([0, 26, W, 28], fill=ACCENT)
        title = "Famelack Zero" if self.screen == "home" else self.title
        if self.screen == "search":
            title = "Search channels"
        draw_text(d, (10, 4), truncate(d, title, F_TITLE, 230), F_TITLE, FG)
        if self.player.playing:
            d.ellipse([W - 20, 8, W - 10, 18], fill=PLAY)
        # body
        if self.screen == "home":
            pass  # background globe drawn before header/footer
            y = 36
            counts = {"Favorites": f"{len(self.favorites)}/15",
                      "Countries": str(len(self.countries)) if self.countries else "...",
                      "Categories": str(len(CATEGORIES))}
            for i, item in enumerate(self.home_items):
                sel = i == self.home_idx
                if sel:
                    d.rounded_rectangle([6, y - 4, W - 6, y + 22], radius=8,
                                        fill=SEL_BG)
                    d.rounded_rectangle([6, y - 4, 11, y + 22], radius=2,
                                        fill=ACCENT)
                self._home_icon(d, item, 24, y + 9,
                                ACCENT if sel else DIM)
                draw_text(d, (42, y), item, F_ROW_BOLD if sel else F_ROW,
                          FG if sel else ROW)
                if counts.get(item):
                    c = counts[item]
                    cw = text_w(d, c, F_SMALL)
                    d.rounded_rectangle([W - 18 - cw, y + 1, W - 10, y + 17],
                                        radius=8, fill=BAR if sel else (28, 31, 40))
                    draw_text(d, (W - 14 - cw, y + 2), c, F_SMALL, DIM)
                y += 32
        elif self.screen == "search":
            d.rounded_rectangle([10, 46, W - 10, 76], radius=8,
                                outline=ACCENT, width=2)
            draw_text(d, (18, 53), self.search_text + "_", F_ROW, FG)
            draw_text(d, (10, 90), "Enter: search    Esc: back", F_SMALL, DIM)
            draw_text(d, (10, 110), "Searches favorites + last opened list.",
                      F_SMALL, DIM)
        else:
            rows = 5
            row_h = 20
            margin = 1  # selection never sits on the first/last visible row
            if self.idx == 0:
                self.offset = 0
            else:
                self.offset = min(max(self.offset, self.idx - (rows - 1 - margin)),
                                  self.idx - margin)
                self.offset = max(0, self.offset)
            fav_keys = set()
            for f in self.favorites:
                fav_keys |= self._fav_keys(f)
            list_w = 196 if self.mode == "countries" else W - 14
            y = 34
            for i in range(self.offset, min(len(self.items), self.offset + rows)):
                label, payload = self.items[i]
                sel = i == self.idx
                if sel:
                    d.rounded_rectangle([6, y - 3, list_w, y + 17], radius=7,
                                        fill=SEL_BG)
                    d.rounded_rectangle([6, y - 3, 11, y + 17], radius=2,
                                        fill=ACCENT)
                color = FG if sel else ROW
                marker, marker_color = "", color
                if self.mode == "channels" and isinstance(payload, dict):
                    if payload.get("nanoid") in self.failed:
                        color = FAILED
                        marker, marker_color = "x", FAILED
                    if self._fav_keys(payload) & fav_keys:
                        marker, marker_color = "*", ACCENT
                    if self.player.playing and self.player.station is payload:
                        color = PLAY
                        marker, marker_color = ">", PLAY
                x = 16
                if marker:
                    draw_text(d, (x, y), marker, F_ROW_BOLD, marker_color)
                    x += 14
                font = F_ROW_BOLD if sel else F_ROW
                draw_text(d, (x, y), truncate(d, label, font, list_w - 10 - x),
                          font, color)
                y += row_h
            if not self.items:
                hint = ("No favorites yet - Tab adds one"
                        if self.title == "Favorites" else "(empty)")
                draw_text(d, (16, 64), hint, F_ROW, DIM)
            elif len(self.items) > rows:
                pos = f"{self.idx + 1}/{len(self.items)}"
                draw_text(d, (W - 12 - text_w(d, pos, F_SMALL), 6), pos,
                          F_SMALL, DIM)
                track_h = rows * row_h - 6
                thumb_h = max(12, track_h * rows // len(self.items))
                thumb_y = 34 + (track_h - thumb_h) * self.offset // max(
                    1, len(self.items) - rows)
                sbx = list_w + 4 if self.mode == "countries" else W - 8
                d.rounded_rectangle([sbx, 34, sbx + 4, 34 + track_h],
                                    radius=2, fill=BAR)
                d.rounded_rectangle([sbx, thumb_y, sbx + 4, thumb_y + thumb_h],
                                    radius=2, fill=ACCENT)
        if self.screen == "list" and self.mode == "countries" and self.items:
            code = self.items[self.idx][1]
            self._draw_globe(d, img, 262, 86, 42, code)
        # footer: status + clear key instructions for this screen
        d.rectangle([0, H - 36, W, H], fill=BAR)
        draw_text(d, (10, H - 33), truncate(d, self.status, F_SMALL, W - 20),
                  F_SMALL, FG)
        if self.filter_text is not None:
            hint = "Type to filter - Enter select - Esc clear"
        elif self.screen == "home":
            hint = "Up/Down move - Enter open"
        elif self.mode == "countries":
            hint = "S search country - Enter open - Esc back"
        elif self.mode == "categories":
            hint = "S search - Enter open - Esc back"
        elif self.title == "Favorites":
            hint = "Enter play/stop - Tab remove - S search"
        else:
            hint = "Enter play/stop - Tab favorite - S search"
        draw_text(d, (10, H - 17), hint, F_SMALL, ACCENT)
        # semitransparent toast popup (1.5s)
        if self.toast and time.time() <= self.toast_until:
            overlay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
            od = ImageDraw.Draw(overlay)
            text = truncate(od, self.toast, F_ROW_BOLD, W - 60)
            tw = text_w(od, text, F_ROW_BOLD)
            x0 = max(8, (W - tw) / 2 - 16)
            x1 = min(W - 8, (W + tw) / 2 + 16)
            y0, y1 = H // 2 - 22, H // 2 + 22
            od.rounded_rectangle([x0, y0, x1, y1], radius=12,
                                 fill=(24, 27, 36, 215),
                                 outline=(255, 176, 32, 255), width=1)
            draw_text(od, ((W - tw) / 2, H // 2 - 9), text, F_ROW_BOLD,
                      (242, 240, 233, 255))
            img = Image.alpha_composite(img.convert("RGBA"), overlay).convert("RGB")
        return img

    def _draw_globe(self, d, img, cx, cy, r, code, alpha=1.0):
        import math
        ocean = (17, 25, 38)
        # Draw land on its own layer; the circular mask clips it to
        # the disc, replacing per-polygon disc clipping (the slow part).
        layer = Image.new("RGB", (2 * r, 2 * r), ocean)
        gd = ImageDraw.Draw(layer)
        ox, oy = cx - r, cy - r
        land = (96, 116, 145)
        border = (52, 66, 88)
        d.ellipse([cx - r, cy - r, cx + r, cy + r], fill=ocean,
                  outline=(70, 82, 104), width=1)
        lat0 = math.radians(self.globe_lat)
        lon0 = math.radians(self.globe_lon)
        slat0, clat0 = math.sin(lat0), math.cos(lat0)
        slon0, clon0 = math.sin(lon0), math.cos(lon0)
        scale = r * self.globe_zoom
        center_vec = (clat0 * slon0, slat0, clat0 * clon0)
        # Visible cap angular radius; cull countries outside it.
        cap_cos = math.sqrt(max(0.0, 1 - 1 / self.globe_zoom ** 2)) \
            if self.globe_zoom > 1 else 0.0
        cap_sin = math.sqrt(max(0.0, 1 - cap_cos ** 2))
        disc = [(cx + (r - 1) * math.cos(a), cy + (r - 1) * math.sin(a))
                for a in [i * math.pi / 24 for i in range(48)]]

        def project(ring):
            # View-space transform, clip to front hemisphere (z>=0.02),
            # project, then clip to the disc.
            pts = []
            min_z = 1.0
            for vx, vy, vz in ring:
                x = vx * clon0 - vz * slon0
                c = vz * clon0 + vx * slon0
                y = clat0 * vy - slat0 * c
                z = slat0 * vy + clat0 * c
                if z < min_z:
                    min_z = z
                pts.append((x, y, z))
            if min_z >= 0.02:
                clipped = pts
            else:
                clipped = []
                for i in range(len(pts)):
                    cur, prv = pts[i], pts[i - 1]
                    cur_in, prv_in = cur[2] >= 0.02, prv[2] >= 0.02
                    if cur_in != prv_in:
                        t = (0.02 - prv[2]) / (cur[2] - prv[2])
                        clipped.append(tuple(prv[k] + t * (cur[k] - prv[k])
                                             for k in range(3)))
                    if cur_in:
                        clipped.append(cur)
            if len(clipped) < 3:
                return None
            return [(cx + scale * x, cy - scale * y) for x, y, z in clipped]

        def draw_country(ccode, fill, outline):
            entry = COUNTRY_POLYS.get(ccode)
            if not entry:
                return
            for hole, ring, rc, rmd in entry[2]:
                rdot = (rc[0] * center_vec[0] + rc[1] * center_vec[1]
                        + rc[2] * center_vec[2])
                if rdot < cap_cos * rmd - cap_sin * math.sqrt(
                        max(0.0, 1 - rmd ** 2)):
                    continue
                poly = project(ring)
                if poly:
                    gd.polygon([(px - ox, py - oy) for px, py in poly],
                               fill=ocean if hole else fill, outline=outline)

        for ccode, (center, min_dot, rings) in COUNTRY_POLYS.items():
            if ccode == code:
                continue
            dot = (center[0] * center_vec[0] + center[1] * center_vec[1]
                   + center[2] * center_vec[2])
            # Skip if even the nearest point of the country is off-cap:
            # cos(cap + radius) via angle addition on cosines.
            if dot < cap_cos * min_dot - cap_sin * math.sqrt(
                    max(0.0, 1 - min_dot ** 2)):
                continue
            draw_country(ccode, land, border)
        # Selected country on top, filled amber with a bright border.
        if code:
            draw_country(code, (255, 176, 32), (255, 214, 120))
        if alpha < 1.0:
            layer = Image.blend(Image.new("RGB", layer.size, BG), layer, alpha)
        mask = Image.new("L", (2 * r, 2 * r), 0)
        ImageDraw.Draw(mask).ellipse([0, 0, 2 * r - 1, 2 * r - 1], fill=255)
        img.paste(layer, (ox, oy), mask)
        if alpha >= 1.0:
            d.ellipse([cx - r, cy - r, cx + r, cy + r],
                      outline=(70, 82, 104), width=1)
        marker = CENTROIDS.get(code) if code else None
        if marker:
            mlat, mlon = marker
            lat = math.radians(mlat)
            dl = math.radians(mlon) - lon0
            if slat0 * math.sin(lat) + clat0 * math.cos(lat) * math.cos(dl) > 0:
                x = cx + scale * math.cos(lat) * math.sin(dl)
                y = cy - scale * (clat0 * math.sin(lat)
                                  - slat0 * math.cos(lat) * math.cos(dl))
                pulse = 4 + 1.5 * math.sin(time.time() * 4)
                d.ellipse([x - pulse, y - pulse, x + pulse, y + pulse],
                          outline=(255, 240, 210), width=1)

    @staticmethod
    def _home_icon(d, item, cx, cy, color):
        """Simple geometric icons: star / globe / grid. No emoji."""
        if item == "Favorites":
            pts = []
            import math
            for k in range(10):
                r = 8 if k % 2 == 0 else 3.5
                a = -math.pi / 2 + k * math.pi / 5
                pts.append((cx + r * math.cos(a), cy + r * math.sin(a)))
            d.polygon(pts, fill=color)
        elif item == "Countries":
            d.ellipse([cx - 8, cy - 8, cx + 8, cy + 8], outline=color, width=2)
            d.line([cx - 8, cy, cx + 8, cy], fill=color, width=1)
            d.arc([cx - 4, cy - 8, cx + 4, cy + 8], 90, 270, fill=color, width=1)
            d.arc([cx - 4, cy - 8, cx + 4, cy + 8], 270, 90, fill=color, width=1)
        else:  # Categories: 2x2 grid
            for dx in (-8, 1):
                for dy in (-8, 1):
                    d.rounded_rectangle([cx + dx, cy + dy, cx + dx + 7, cy + dy + 7],
                                        radius=2, fill=color)

# ---------- device IO ----------
def find_fb():
    for env in ("LV_LINUX_FBDEV_DEVICE", "APPLAUNCH_LINUX_FBDEV_DEVICE"):
        if os.environ.get(env):
            return os.environ[env]
    try:
        with open("/proc/fb") as f:
            for line in f:
                if "st7789" in line or "panel" in line:
                    return "/dev/fb" + line.split()[0]
    except Exception:
        pass
    for cand in ("/dev/fb_lcd", "/dev/fb0"):
        if os.path.exists(cand):
            return cand
    return "/dev/fb0"


def find_keyboard():
    for env in ("LV_LINUX_KEYBOARD_DEVICE", "APPLAUNCH_LINUX_KEYBOARD_DEVICE"):
        if os.environ.get(env):
            return os.environ[env]
    for cand in ("/dev/input/cardputer-zero-internal",
                 "/dev/input/by-path/platform-3f804000.i2c-event"):
        if os.path.exists(cand):
            return cand
    return None


# Linux evdev key codes we care about (KEY_* from input-event-codes.h)
KEYMAP = {1: "esc", 28: "enter", 14: "backspace", 15: "tab",
          103: "up", 108: "down", 105: "left", 106: "right",
          17: "w", 30: "a", 31: "s", 32: "d", 33: "f", 16: "q",
          2: "1", 3: "2", 4: "3", 5: "4", 6: "5", 7: "6", 8: "7", 9: "8",
          57: " "}
# Letters for search typing (US layout rows)
for _row, _codes in (("qwertyuiop", range(16, 26)),
                     ("asdfghjkl", range(30, 39)),
                     ("zxcvbnm", range(44, 51))):
    for _ch, _code in zip(_row, _codes):
        KEYMAP.setdefault(_code, _ch)


def run_device(app):
    import mmap
    fb_path = find_fb()
    fb = open(fb_path, "r+b")
    mm = mmap.mmap(fb.fileno(), W * H * 2)
    kb_path = find_keyboard()
    kb = open(kb_path, "rb", buffering=0) if kb_path else None
    if kb:
        os.set_blocking(kb.fileno(), False)

    # RGB565 conversion via translation tables + big-int OR:
    # ~30x faster than a per-pixel Python loop, which was the main
    # cause of choppy animation on the device.
    _RH = bytes(v & 0xF8 for v in range(256))
    _GH = bytes((v & 0xFC) >> 5 for v in range(256))
    _GL = bytes((v & 0x1C) << 3 for v in range(256))
    _BL = bytes(v >> 3 for v in range(256))

    def blit(img):
        raw = img.tobytes()
        n = len(raw) // 3
        r, g, b = raw[0::3], raw[1::3], raw[2::3]
        high = (int.from_bytes(r.translate(_RH), "big")
                | int.from_bytes(g.translate(_GH), "big")).to_bytes(n, "big")
        low = (int.from_bytes(g.translate(_GL), "big")
               | int.from_bytes(b.translate(_BL), "big")).to_bytes(n, "big")
        buf = bytearray(n * 2)
        buf[0::2] = low
        buf[1::2] = high
        mm.seek(0)
        mm.write(buf)

    fmt = "llHHi"  # input_event: timeval, type, code, value (64-bit)
    size = struct.calcsize(fmt)
    while app.running:
        app.tick()
        # While loading (no frame yet) the UI still redraws so the
        # Loading status is visible; once video flows, ffmpeg owns
        # the framebuffer and the UI stops drawing over it.
        if app.dirty and not (app.player.playing and app.player.frame > 0):
            blit(app.render())
            app.dirty = False
        if kb:
            try:
                data = kb.read(size * 16)
            except BlockingIOError:
                data = None
            if data:
                for off in range(0, len(data) - size + 1, size):
                    _, _, typ, code, value = struct.unpack_from(fmt, data, off)
                    if typ == 1 and value == 1 and code in KEYMAP:  # EV_KEY press
                        app.key(KEYMAP[code])
        else:
            time.sleep(0.05)
        time.sleep(0.02)
    app.player.stop()


def run_sim(app, frames_dir):
    os.makedirs(frames_dir, exist_ok=True)
    n = 0

    def snap():
        nonlocal n
        app.tick()
        app.render().save(os.path.join(frames_dir, f"frame_{n:03d}.png"))
        n += 1

    snap()
    for line in sys.stdin:
        k = line.strip().lower()
        if not k:
            continue
        if k.startswith("wait"):
            time.sleep(float(k.split()[1]) / 1000 if len(k.split()) > 1 else 0.5)
        else:
            for token in k.split():
                app.key(token)
        snap()
        if not app.running:
            break
    app.player.stop()
    print(f"sim: wrote {n} frames to {frames_dir}")


def main():
    app = App()

    def on_term(signum, frame):
        app.running = False
    signal.signal(signal.SIGTERM, on_term)
    signal.signal(signal.SIGINT, on_term)

    if "--sim" in sys.argv:
        idx = sys.argv.index("--sim")
        frames = sys.argv[idx + 1] if idx + 1 < len(sys.argv) else "frames"
        run_sim(app, frames)
    else:
        run_device(app)


if __name__ == "__main__":
    main()
