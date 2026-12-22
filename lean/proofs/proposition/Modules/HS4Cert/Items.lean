import HS4Cert.Core

/-! The 321 items of the certificate identity `RHS - LHS = 0` of trureturing `SparseReflection`.

Item `(w, a, b)` stands for `w * a * b`. Chunk `C k` (k < 17) holds the 16 weighted squares
`ref_q i * ref_swap (ref_q i)` of `ref_rawBlock k`; chunk `CL` holds the squares `ref_m j * ref_swap (ref_m j)`
of `ref_lhs` with weight `451584` and `-62720 * ref_normPoly ^ 3`, with the square of `ref_normPoly` checked
once as `n2lit`. -/

open D5.S3.Quantum.Entanglement.HiguchiSudbery
open private ref_q0 ref_q1 ref_q2 ref_q3 ref_q4 ref_q5 ref_q6 ref_q7 ref_q8 ref_q9 ref_q10 ref_q11 ref_q12 ref_q13 ref_q14 ref_q15 ref_q16 ref_q17 ref_q18 ref_q19 ref_q20 ref_q21 ref_q22 ref_q23 ref_q24 ref_q25 ref_q26 ref_q27 ref_q28 ref_q29 ref_q30 ref_q31 ref_q32 ref_q33 ref_q34 ref_q35 ref_q36 ref_q37 ref_q38 ref_q39 ref_q40 ref_q41 ref_q42 ref_q43 ref_q44 ref_q45 ref_q46 ref_q47 ref_q48 ref_q49 ref_q50 ref_q51 ref_q52 ref_q53 ref_q54 ref_q55 ref_q56 ref_q57 ref_q58 ref_q59 ref_q60 ref_q61 ref_q62 ref_q63 ref_q64 ref_q65 ref_q66 ref_q67 ref_q68 ref_q69 ref_q70 ref_q71 ref_q72 ref_q73 ref_q74 ref_q75 ref_q76 ref_q77 ref_q78 ref_q79 ref_q80 ref_q81 ref_q82 ref_q83 ref_q84 ref_q85 ref_q86 ref_q87 ref_q88 ref_q89 ref_q90 ref_q91 ref_q92 ref_q93 ref_q94 ref_q95 ref_q96 ref_q97 ref_q98 ref_q99 ref_q100 ref_q101 ref_q102 ref_q103 ref_q104 ref_q105 ref_q106 ref_q107 ref_q108 ref_q109 ref_q110 ref_q111 ref_q112 ref_q113 ref_q114 ref_q115 ref_q116 ref_q117 ref_q118 ref_q119 ref_q120 ref_q121 ref_q122 ref_q123 ref_q124 ref_q125 ref_q126 ref_q127 ref_q128 ref_q129 ref_q130 ref_q131 ref_q132 ref_q133 ref_q134 ref_q135 ref_q136 ref_q137 ref_q138 ref_q139 ref_q140 ref_q141 ref_q142 ref_q143 ref_q144 ref_q145 ref_q146 ref_q147 ref_q148 ref_q149 ref_q150 ref_q151 ref_q152 ref_q153 ref_q154 ref_q155 ref_q156 ref_q157 ref_q158 ref_q159 ref_q160 ref_q161 ref_q162 ref_q163 ref_q164 ref_q165 ref_q166 ref_q167 ref_q168 ref_q169 ref_q170 ref_q171 ref_q172 ref_q173 ref_q174 ref_q175 ref_q176 ref_q177 ref_q178 ref_q179 ref_q180 ref_q181 ref_q182 ref_q183 ref_q184 ref_q185 ref_q186 ref_q187 ref_q188 ref_q189 ref_q190 ref_q191 ref_q192 ref_q193 ref_q194 ref_q195 ref_q196 ref_q197 ref_q198 ref_q199 ref_q200 ref_q201 ref_q202 ref_q203 ref_q204 ref_q205 ref_q206 ref_q207 ref_q208 ref_q209 ref_q210 ref_q211 ref_q212 ref_q213 ref_q214 ref_q215 ref_q216 ref_q217 ref_q218 ref_q219 ref_q220 ref_q221 ref_q222 ref_q223 ref_q224 ref_q225 ref_q226 ref_q227 ref_q228 ref_q229 ref_q230 ref_q231 ref_q232 ref_q233 ref_q234 ref_q235 ref_q236 ref_q237 ref_q238 ref_q239 ref_q240 ref_q241 ref_q242 ref_q243 ref_q244 ref_q245 ref_q246 ref_q247 ref_q248 ref_q249 ref_q250 ref_q251 ref_q252 ref_q253 ref_q254 ref_q255 ref_q256 ref_q257 ref_q258 ref_q259 ref_q260 ref_q261 ref_q262 ref_q263 ref_q264 ref_q265 ref_q266 ref_q267 ref_q268 ref_q269 ref_q270 ref_q271 ref_m0 ref_m1 ref_m2 ref_m3 ref_m4 ref_m5 ref_m6 ref_m7 ref_m8 ref_m9 ref_m10 ref_m11 ref_m12 ref_m13 ref_m14 ref_m15 ref_m16 ref_m17 ref_m18 ref_m19 ref_m20 ref_m21 ref_m22 ref_m23 ref_m24 ref_m25 ref_m26 ref_m27 ref_m28 ref_m29 ref_m30 ref_m31 ref_m32 ref_m33 ref_m34 ref_m35 ref_m36 ref_m37 ref_m38 ref_m39 ref_m40 ref_m41 ref_m42 ref_m43 ref_m44 ref_m45 ref_m46 ref_m47 ref_normPoly ref_swap prime_encode
  from D5.S3.Quantum.Entanglement.HiguchiSudbery.SparseReflection

namespace HS4Cert

def n2lit : Poly := dlit 136 0x2df8dc10000020002785dcf00000400021fa7a1000002000202c5650000040001d9742b0000040001ba8e6b0000040001a36c69000004000197090500000400016895a7000004000168421900000200015245a700000400014b57b70000040001364daf000004000130bf7900000200012587ad000004000122d14900000400010df86300000400010ac5c10000040000ef29510000020000ecbca30000040000ec5b290000040000d9bc4d0000040000d929cb0000040000cb32e70000040000c7bba50000040000c0e33f0000040000b325c50000040000b0f0870000040000a5696d00000400009b913100000200009a040b00000400009822a30000040000957bdd00000400008eb469000004000086c611000004000082e7e1000002000080837300000400007d5ff90000040000734fd700000400006ccd5d00000400006cb27f0000040000689d71000004000066270d000004000063b5c700000400006037df00000400005d89f30000040000553ce5000004000055123d000004000052634300000400004c24f100000400004bf2d100000200004b936b0000040000492313000004000046085f000004000044beeb00000400003f0fd300000400003e0a6500000400003b895100000400003990cd000004000036c1ff000004000034a72f000004000032096b000004000030824500000400003008a500000400002de65300000400002d444100000400002ba1d90000020000271f8b000004000024d94b0000040000246851000004000023e3730000040000237d91000004000022f625000004000021e42500000400001e82ff00000400001e610900000200001e060700000400001b560500000400001a7fd1000004000018d67500000400001836e9000004000016d81b00000400001636610000040000161c89000004000014b8310000040000143cb9000004000013632900000400001149e9000004000010eb47000004000010aae70000040000105257000004000010180900000200000ef8df00000400000d916d00000400000cd2eb00000400000c956900000400000c804a00000400000c7aa300000400000b677900000400000b0e1100000400000abf5600000400000ab353000004000009d6c9000002000008ea7f000004000008bfb2000004000008a4d50000040000082dc70000040000080bee000004000007c9d3000004000007366d00000400000720da0000040000063ad100000400000616f3000004000005bfc600000400000546160000040000053fed000004000004b8cd0000040000041acd000004000004045a000004000003f0a5000004000003c4e10000020000030b72000004000002de250000040000028a620000040000028a5f0000040000023e05000004000001d962000004000001b66100000200000172220000040000016347000004000000ef79000004000000e5160000040000009a6a00000400000082d1000002000000545a0000040000003664000002

theorem n2_ok : msort 24 (bmulTo 0 0 1 (prime_encode ref_normPoly) (prime_encode ref_normPoly) []) = n2lit := by
  apply eq_of_beq; decide +kernel

def C0 : List Item := [
  (3, prime_encode ref_q0, prime_encode (ref_swap ref_q0)),
  (372, prime_encode ref_q1, prime_encode (ref_swap ref_q1)),
  (3, prime_encode ref_q2, prime_encode (ref_swap ref_q2)),
  (372, prime_encode ref_q3, prime_encode (ref_swap ref_q3)),
  (3, prime_encode ref_q4, prime_encode (ref_swap ref_q4)),
  (372, prime_encode ref_q5, prime_encode (ref_swap ref_q5)),
  (3, prime_encode ref_q6, prime_encode (ref_swap ref_q6)),
  (372, prime_encode ref_q7, prime_encode (ref_swap ref_q7)),
  (3, prime_encode ref_q8, prime_encode (ref_swap ref_q8)),
  (372, prime_encode ref_q9, prime_encode (ref_swap ref_q9)),
  (3, prime_encode ref_q10, prime_encode (ref_swap ref_q10)),
  (372, prime_encode ref_q11, prime_encode (ref_swap ref_q11)),
  (3, prime_encode ref_q12, prime_encode (ref_swap ref_q12)),
  (372, prime_encode ref_q13, prime_encode (ref_swap ref_q13)),
  (3, prime_encode ref_q14, prime_encode (ref_swap ref_q14)),
  (372, prime_encode ref_q15, prime_encode (ref_swap ref_q15))]

def C1 : List Item := [
  (1, prime_encode ref_q16, prime_encode (ref_swap ref_q16)),
  (124, prime_encode ref_q17, prime_encode (ref_swap ref_q17)),
  (1, prime_encode ref_q18, prime_encode (ref_swap ref_q18)),
  (124, prime_encode ref_q19, prime_encode (ref_swap ref_q19)),
  (1, prime_encode ref_q20, prime_encode (ref_swap ref_q20)),
  (124, prime_encode ref_q21, prime_encode (ref_swap ref_q21)),
  (1, prime_encode ref_q22, prime_encode (ref_swap ref_q22)),
  (124, prime_encode ref_q23, prime_encode (ref_swap ref_q23)),
  (1, prime_encode ref_q24, prime_encode (ref_swap ref_q24)),
  (124, prime_encode ref_q25, prime_encode (ref_swap ref_q25)),
  (1, prime_encode ref_q26, prime_encode (ref_swap ref_q26)),
  (124, prime_encode ref_q27, prime_encode (ref_swap ref_q27)),
  (1, prime_encode ref_q28, prime_encode (ref_swap ref_q28)),
  (124, prime_encode ref_q29, prime_encode (ref_swap ref_q29)),
  (1, prime_encode ref_q30, prime_encode (ref_swap ref_q30)),
  (124, prime_encode ref_q31, prime_encode (ref_swap ref_q31))]

def C2 : List Item := [
  (1, prime_encode ref_q32, prime_encode (ref_swap ref_q32)),
  (124, prime_encode ref_q33, prime_encode (ref_swap ref_q33)),
  (1, prime_encode ref_q34, prime_encode (ref_swap ref_q34)),
  (124, prime_encode ref_q35, prime_encode (ref_swap ref_q35)),
  (1, prime_encode ref_q36, prime_encode (ref_swap ref_q36)),
  (124, prime_encode ref_q37, prime_encode (ref_swap ref_q37)),
  (1, prime_encode ref_q38, prime_encode (ref_swap ref_q38)),
  (124, prime_encode ref_q39, prime_encode (ref_swap ref_q39)),
  (1, prime_encode ref_q40, prime_encode (ref_swap ref_q40)),
  (124, prime_encode ref_q41, prime_encode (ref_swap ref_q41)),
  (1, prime_encode ref_q42, prime_encode (ref_swap ref_q42)),
  (124, prime_encode ref_q43, prime_encode (ref_swap ref_q43)),
  (1, prime_encode ref_q44, prime_encode (ref_swap ref_q44)),
  (124, prime_encode ref_q45, prime_encode (ref_swap ref_q45)),
  (1, prime_encode ref_q46, prime_encode (ref_swap ref_q46)),
  (124, prime_encode ref_q47, prime_encode (ref_swap ref_q47))]

def C3 : List Item := [
  (3, prime_encode ref_q48, prime_encode (ref_swap ref_q48)),
  (372, prime_encode ref_q49, prime_encode (ref_swap ref_q49)),
  (3, prime_encode ref_q50, prime_encode (ref_swap ref_q50)),
  (372, prime_encode ref_q51, prime_encode (ref_swap ref_q51)),
  (3, prime_encode ref_q52, prime_encode (ref_swap ref_q52)),
  (372, prime_encode ref_q53, prime_encode (ref_swap ref_q53)),
  (3, prime_encode ref_q54, prime_encode (ref_swap ref_q54)),
  (372, prime_encode ref_q55, prime_encode (ref_swap ref_q55)),
  (3, prime_encode ref_q56, prime_encode (ref_swap ref_q56)),
  (372, prime_encode ref_q57, prime_encode (ref_swap ref_q57)),
  (3, prime_encode ref_q58, prime_encode (ref_swap ref_q58)),
  (372, prime_encode ref_q59, prime_encode (ref_swap ref_q59)),
  (3, prime_encode ref_q60, prime_encode (ref_swap ref_q60)),
  (372, prime_encode ref_q61, prime_encode (ref_swap ref_q61)),
  (3, prime_encode ref_q62, prime_encode (ref_swap ref_q62)),
  (372, prime_encode ref_q63, prime_encode (ref_swap ref_q63))]

def C4 : List Item := [
  (3, prime_encode ref_q64, prime_encode (ref_swap ref_q64)),
  (372, prime_encode ref_q65, prime_encode (ref_swap ref_q65)),
  (3, prime_encode ref_q66, prime_encode (ref_swap ref_q66)),
  (372, prime_encode ref_q67, prime_encode (ref_swap ref_q67)),
  (3, prime_encode ref_q68, prime_encode (ref_swap ref_q68)),
  (372, prime_encode ref_q69, prime_encode (ref_swap ref_q69)),
  (3, prime_encode ref_q70, prime_encode (ref_swap ref_q70)),
  (372, prime_encode ref_q71, prime_encode (ref_swap ref_q71)),
  (1, prime_encode ref_q72, prime_encode (ref_swap ref_q72)),
  (124, prime_encode ref_q73, prime_encode (ref_swap ref_q73)),
  (1, prime_encode ref_q74, prime_encode (ref_swap ref_q74)),
  (124, prime_encode ref_q75, prime_encode (ref_swap ref_q75)),
  (1, prime_encode ref_q76, prime_encode (ref_swap ref_q76)),
  (124, prime_encode ref_q77, prime_encode (ref_swap ref_q77)),
  (1, prime_encode ref_q78, prime_encode (ref_swap ref_q78)),
  (124, prime_encode ref_q79, prime_encode (ref_swap ref_q79))]

def C5 : List Item := [
  (1, prime_encode ref_q80, prime_encode (ref_swap ref_q80)),
  (124, prime_encode ref_q81, prime_encode (ref_swap ref_q81)),
  (1, prime_encode ref_q82, prime_encode (ref_swap ref_q82)),
  (124, prime_encode ref_q83, prime_encode (ref_swap ref_q83)),
  (1, prime_encode ref_q84, prime_encode (ref_swap ref_q84)),
  (124, prime_encode ref_q85, prime_encode (ref_swap ref_q85)),
  (1, prime_encode ref_q86, prime_encode (ref_swap ref_q86)),
  (124, prime_encode ref_q87, prime_encode (ref_swap ref_q87)),
  (3, prime_encode ref_q88, prime_encode (ref_swap ref_q88)),
  (372, prime_encode ref_q89, prime_encode (ref_swap ref_q89)),
  (3, prime_encode ref_q90, prime_encode (ref_swap ref_q90)),
  (372, prime_encode ref_q91, prime_encode (ref_swap ref_q91)),
  (3, prime_encode ref_q92, prime_encode (ref_swap ref_q92)),
  (372, prime_encode ref_q93, prime_encode (ref_swap ref_q93)),
  (3, prime_encode ref_q94, prime_encode (ref_swap ref_q94)),
  (372, prime_encode ref_q95, prime_encode (ref_swap ref_q95))]

def C6 : List Item := [
  (3, prime_encode ref_q96, prime_encode (ref_swap ref_q96)),
  (372, prime_encode ref_q97, prime_encode (ref_swap ref_q97)),
  (3, prime_encode ref_q98, prime_encode (ref_swap ref_q98)),
  (372, prime_encode ref_q99, prime_encode (ref_swap ref_q99)),
  (3, prime_encode ref_q100, prime_encode (ref_swap ref_q100)),
  (372, prime_encode ref_q101, prime_encode (ref_swap ref_q101)),
  (3, prime_encode ref_q102, prime_encode (ref_swap ref_q102)),
  (372, prime_encode ref_q103, prime_encode (ref_swap ref_q103)),
  (1, prime_encode ref_q104, prime_encode (ref_swap ref_q104)),
  (124, prime_encode ref_q105, prime_encode (ref_swap ref_q105)),
  (1, prime_encode ref_q106, prime_encode (ref_swap ref_q106)),
  (124, prime_encode ref_q107, prime_encode (ref_swap ref_q107)),
  (1, prime_encode ref_q108, prime_encode (ref_swap ref_q108)),
  (124, prime_encode ref_q109, prime_encode (ref_swap ref_q109)),
  (1, prime_encode ref_q110, prime_encode (ref_swap ref_q110)),
  (124, prime_encode ref_q111, prime_encode (ref_swap ref_q111))]

def C7 : List Item := [
  (1, prime_encode ref_q112, prime_encode (ref_swap ref_q112)),
  (124, prime_encode ref_q113, prime_encode (ref_swap ref_q113)),
  (1, prime_encode ref_q114, prime_encode (ref_swap ref_q114)),
  (124, prime_encode ref_q115, prime_encode (ref_swap ref_q115)),
  (1, prime_encode ref_q116, prime_encode (ref_swap ref_q116)),
  (124, prime_encode ref_q117, prime_encode (ref_swap ref_q117)),
  (1, prime_encode ref_q118, prime_encode (ref_swap ref_q118)),
  (124, prime_encode ref_q119, prime_encode (ref_swap ref_q119)),
  (3, prime_encode ref_q120, prime_encode (ref_swap ref_q120)),
  (372, prime_encode ref_q121, prime_encode (ref_swap ref_q121)),
  (3, prime_encode ref_q122, prime_encode (ref_swap ref_q122)),
  (372, prime_encode ref_q123, prime_encode (ref_swap ref_q123)),
  (3, prime_encode ref_q124, prime_encode (ref_swap ref_q124)),
  (372, prime_encode ref_q125, prime_encode (ref_swap ref_q125)),
  (3, prime_encode ref_q126, prime_encode (ref_swap ref_q126)),
  (372, prime_encode ref_q127, prime_encode (ref_swap ref_q127))]

def C8 : List Item := [
  (3, prime_encode ref_q128, prime_encode (ref_swap ref_q128)),
  (372, prime_encode ref_q129, prime_encode (ref_swap ref_q129)),
  (3, prime_encode ref_q130, prime_encode (ref_swap ref_q130)),
  (372, prime_encode ref_q131, prime_encode (ref_swap ref_q131)),
  (1, prime_encode ref_q132, prime_encode (ref_swap ref_q132)),
  (124, prime_encode ref_q133, prime_encode (ref_swap ref_q133)),
  (1, prime_encode ref_q134, prime_encode (ref_swap ref_q134)),
  (124, prime_encode ref_q135, prime_encode (ref_swap ref_q135)),
  (1, prime_encode ref_q136, prime_encode (ref_swap ref_q136)),
  (124, prime_encode ref_q137, prime_encode (ref_swap ref_q137)),
  (1, prime_encode ref_q138, prime_encode (ref_swap ref_q138)),
  (124, prime_encode ref_q139, prime_encode (ref_swap ref_q139)),
  (3, prime_encode ref_q140, prime_encode (ref_swap ref_q140)),
  (372, prime_encode ref_q141, prime_encode (ref_swap ref_q141)),
  (3, prime_encode ref_q142, prime_encode (ref_swap ref_q142)),
  (372, prime_encode ref_q143, prime_encode (ref_swap ref_q143))]

def C9 : List Item := [
  (3, prime_encode ref_q144, prime_encode (ref_swap ref_q144)),
  (372, prime_encode ref_q145, prime_encode (ref_swap ref_q145)),
  (3, prime_encode ref_q146, prime_encode (ref_swap ref_q146)),
  (372, prime_encode ref_q147, prime_encode (ref_swap ref_q147)),
  (1, prime_encode ref_q148, prime_encode (ref_swap ref_q148)),
  (124, prime_encode ref_q149, prime_encode (ref_swap ref_q149)),
  (1, prime_encode ref_q150, prime_encode (ref_swap ref_q150)),
  (124, prime_encode ref_q151, prime_encode (ref_swap ref_q151)),
  (1, prime_encode ref_q152, prime_encode (ref_swap ref_q152)),
  (124, prime_encode ref_q153, prime_encode (ref_swap ref_q153)),
  (1, prime_encode ref_q154, prime_encode (ref_swap ref_q154)),
  (124, prime_encode ref_q155, prime_encode (ref_swap ref_q155)),
  (3, prime_encode ref_q156, prime_encode (ref_swap ref_q156)),
  (372, prime_encode ref_q157, prime_encode (ref_swap ref_q157)),
  (3, prime_encode ref_q158, prime_encode (ref_swap ref_q158)),
  (372, prime_encode ref_q159, prime_encode (ref_swap ref_q159))]

def C10 : List Item := [
  (3, prime_encode ref_q160, prime_encode (ref_swap ref_q160)),
  (372, prime_encode ref_q161, prime_encode (ref_swap ref_q161)),
  (3, prime_encode ref_q162, prime_encode (ref_swap ref_q162)),
  (372, prime_encode ref_q163, prime_encode (ref_swap ref_q163)),
  (1, prime_encode ref_q164, prime_encode (ref_swap ref_q164)),
  (124, prime_encode ref_q165, prime_encode (ref_swap ref_q165)),
  (1, prime_encode ref_q166, prime_encode (ref_swap ref_q166)),
  (124, prime_encode ref_q167, prime_encode (ref_swap ref_q167)),
  (1, prime_encode ref_q168, prime_encode (ref_swap ref_q168)),
  (124, prime_encode ref_q169, prime_encode (ref_swap ref_q169)),
  (1, prime_encode ref_q170, prime_encode (ref_swap ref_q170)),
  (124, prime_encode ref_q171, prime_encode (ref_swap ref_q171)),
  (3, prime_encode ref_q172, prime_encode (ref_swap ref_q172)),
  (372, prime_encode ref_q173, prime_encode (ref_swap ref_q173)),
  (3, prime_encode ref_q174, prime_encode (ref_swap ref_q174)),
  (372, prime_encode ref_q175, prime_encode (ref_swap ref_q175))]

def C11 : List Item := [
  (3, prime_encode ref_q176, prime_encode (ref_swap ref_q176)),
  (372, prime_encode ref_q177, prime_encode (ref_swap ref_q177)),
  (3, prime_encode ref_q178, prime_encode (ref_swap ref_q178)),
  (372, prime_encode ref_q179, prime_encode (ref_swap ref_q179)),
  (1, prime_encode ref_q180, prime_encode (ref_swap ref_q180)),
  (124, prime_encode ref_q181, prime_encode (ref_swap ref_q181)),
  (1, prime_encode ref_q182, prime_encode (ref_swap ref_q182)),
  (124, prime_encode ref_q183, prime_encode (ref_swap ref_q183)),
  (1, prime_encode ref_q184, prime_encode (ref_swap ref_q184)),
  (124, prime_encode ref_q185, prime_encode (ref_swap ref_q185)),
  (1, prime_encode ref_q186, prime_encode (ref_swap ref_q186)),
  (124, prime_encode ref_q187, prime_encode (ref_swap ref_q187)),
  (3, prime_encode ref_q188, prime_encode (ref_swap ref_q188)),
  (372, prime_encode ref_q189, prime_encode (ref_swap ref_q189)),
  (3, prime_encode ref_q190, prime_encode (ref_swap ref_q190)),
  (372, prime_encode ref_q191, prime_encode (ref_swap ref_q191))]

def C12 : List Item := [
  (3, prime_encode ref_q192, prime_encode (ref_swap ref_q192)),
  (372, prime_encode ref_q193, prime_encode (ref_swap ref_q193)),
  (1, prime_encode ref_q194, prime_encode (ref_swap ref_q194)),
  (124, prime_encode ref_q195, prime_encode (ref_swap ref_q195)),
  (1, prime_encode ref_q196, prime_encode (ref_swap ref_q196)),
  (124, prime_encode ref_q197, prime_encode (ref_swap ref_q197)),
  (3, prime_encode ref_q198, prime_encode (ref_swap ref_q198)),
  (372, prime_encode ref_q199, prime_encode (ref_swap ref_q199)),
  (3, prime_encode ref_q200, prime_encode (ref_swap ref_q200)),
  (372, prime_encode ref_q201, prime_encode (ref_swap ref_q201)),
  (1, prime_encode ref_q202, prime_encode (ref_swap ref_q202)),
  (124, prime_encode ref_q203, prime_encode (ref_swap ref_q203)),
  (1, prime_encode ref_q204, prime_encode (ref_swap ref_q204)),
  (124, prime_encode ref_q205, prime_encode (ref_swap ref_q205)),
  (3, prime_encode ref_q206, prime_encode (ref_swap ref_q206)),
  (372, prime_encode ref_q207, prime_encode (ref_swap ref_q207))]

def C13 : List Item := [
  (3, prime_encode ref_q208, prime_encode (ref_swap ref_q208)),
  (372, prime_encode ref_q209, prime_encode (ref_swap ref_q209)),
  (1, prime_encode ref_q210, prime_encode (ref_swap ref_q210)),
  (124, prime_encode ref_q211, prime_encode (ref_swap ref_q211)),
  (1, prime_encode ref_q212, prime_encode (ref_swap ref_q212)),
  (124, prime_encode ref_q213, prime_encode (ref_swap ref_q213)),
  (3, prime_encode ref_q214, prime_encode (ref_swap ref_q214)),
  (372, prime_encode ref_q215, prime_encode (ref_swap ref_q215)),
  (3, prime_encode ref_q216, prime_encode (ref_swap ref_q216)),
  (372, prime_encode ref_q217, prime_encode (ref_swap ref_q217)),
  (1, prime_encode ref_q218, prime_encode (ref_swap ref_q218)),
  (124, prime_encode ref_q219, prime_encode (ref_swap ref_q219)),
  (1, prime_encode ref_q220, prime_encode (ref_swap ref_q220)),
  (124, prime_encode ref_q221, prime_encode (ref_swap ref_q221)),
  (3, prime_encode ref_q222, prime_encode (ref_swap ref_q222)),
  (372, prime_encode ref_q223, prime_encode (ref_swap ref_q223))]

def C14 : List Item := [
  (3, prime_encode ref_q224, prime_encode (ref_swap ref_q224)),
  (372, prime_encode ref_q225, prime_encode (ref_swap ref_q225)),
  (1, prime_encode ref_q226, prime_encode (ref_swap ref_q226)),
  (124, prime_encode ref_q227, prime_encode (ref_swap ref_q227)),
  (1, prime_encode ref_q228, prime_encode (ref_swap ref_q228)),
  (124, prime_encode ref_q229, prime_encode (ref_swap ref_q229)),
  (3, prime_encode ref_q230, prime_encode (ref_swap ref_q230)),
  (372, prime_encode ref_q231, prime_encode (ref_swap ref_q231)),
  (3, prime_encode ref_q232, prime_encode (ref_swap ref_q232)),
  (372, prime_encode ref_q233, prime_encode (ref_swap ref_q233)),
  (1, prime_encode ref_q234, prime_encode (ref_swap ref_q234)),
  (124, prime_encode ref_q235, prime_encode (ref_swap ref_q235)),
  (1, prime_encode ref_q236, prime_encode (ref_swap ref_q236)),
  (124, prime_encode ref_q237, prime_encode (ref_swap ref_q237)),
  (3, prime_encode ref_q238, prime_encode (ref_swap ref_q238)),
  (372, prime_encode ref_q239, prime_encode (ref_swap ref_q239))]

def C15 : List Item := [
  (3, prime_encode ref_q240, prime_encode (ref_swap ref_q240)),
  (372, prime_encode ref_q241, prime_encode (ref_swap ref_q241)),
  (1, prime_encode ref_q242, prime_encode (ref_swap ref_q242)),
  (124, prime_encode ref_q243, prime_encode (ref_swap ref_q243)),
  (1, prime_encode ref_q244, prime_encode (ref_swap ref_q244)),
  (124, prime_encode ref_q245, prime_encode (ref_swap ref_q245)),
  (3, prime_encode ref_q246, prime_encode (ref_swap ref_q246)),
  (372, prime_encode ref_q247, prime_encode (ref_swap ref_q247)),
  (3, prime_encode ref_q248, prime_encode (ref_swap ref_q248)),
  (372, prime_encode ref_q249, prime_encode (ref_swap ref_q249)),
  (1, prime_encode ref_q250, prime_encode (ref_swap ref_q250)),
  (124, prime_encode ref_q251, prime_encode (ref_swap ref_q251)),
  (1, prime_encode ref_q252, prime_encode (ref_swap ref_q252)),
  (124, prime_encode ref_q253, prime_encode (ref_swap ref_q253)),
  (3, prime_encode ref_q254, prime_encode (ref_swap ref_q254)),
  (372, prime_encode ref_q255, prime_encode (ref_swap ref_q255))]

def C16 : List Item := [
  (6272, prime_encode ref_q256, prime_encode (ref_swap ref_q256)),
  (6272, prime_encode ref_q257, prime_encode (ref_swap ref_q257)),
  (6272, prime_encode ref_q258, prime_encode (ref_swap ref_q258)),
  (6272, prime_encode ref_q259, prime_encode (ref_swap ref_q259)),
  (6272, prime_encode ref_q260, prime_encode (ref_swap ref_q260)),
  (6272, prime_encode ref_q261, prime_encode (ref_swap ref_q261)),
  (6272, prime_encode ref_q262, prime_encode (ref_swap ref_q262)),
  (6272, prime_encode ref_q263, prime_encode (ref_swap ref_q263)),
  (6272, prime_encode ref_q264, prime_encode (ref_swap ref_q264)),
  (6272, prime_encode ref_q265, prime_encode (ref_swap ref_q265)),
  (6272, prime_encode ref_q266, prime_encode (ref_swap ref_q266)),
  (6272, prime_encode ref_q267, prime_encode (ref_swap ref_q267)),
  (6272, prime_encode ref_q268, prime_encode (ref_swap ref_q268)),
  (6272, prime_encode ref_q269, prime_encode (ref_swap ref_q269)),
  (6272, prime_encode ref_q270, prime_encode (ref_swap ref_q270)),
  (6272, prime_encode ref_q271, prime_encode (ref_swap ref_q271))]

def CL : List Item := [
  (451584, prime_encode ref_m0, prime_encode (ref_swap ref_m0)),
  (451584, prime_encode ref_m1, prime_encode (ref_swap ref_m1)),
  (451584, prime_encode ref_m2, prime_encode (ref_swap ref_m2)),
  (451584, prime_encode ref_m3, prime_encode (ref_swap ref_m3)),
  (451584, prime_encode ref_m4, prime_encode (ref_swap ref_m4)),
  (451584, prime_encode ref_m5, prime_encode (ref_swap ref_m5)),
  (451584, prime_encode ref_m6, prime_encode (ref_swap ref_m6)),
  (451584, prime_encode ref_m7, prime_encode (ref_swap ref_m7)),
  (451584, prime_encode ref_m8, prime_encode (ref_swap ref_m8)),
  (451584, prime_encode ref_m9, prime_encode (ref_swap ref_m9)),
  (451584, prime_encode ref_m10, prime_encode (ref_swap ref_m10)),
  (451584, prime_encode ref_m11, prime_encode (ref_swap ref_m11)),
  (451584, prime_encode ref_m12, prime_encode (ref_swap ref_m12)),
  (451584, prime_encode ref_m13, prime_encode (ref_swap ref_m13)),
  (451584, prime_encode ref_m14, prime_encode (ref_swap ref_m14)),
  (451584, prime_encode ref_m15, prime_encode (ref_swap ref_m15)),
  (451584, prime_encode ref_m16, prime_encode (ref_swap ref_m16)),
  (451584, prime_encode ref_m17, prime_encode (ref_swap ref_m17)),
  (451584, prime_encode ref_m18, prime_encode (ref_swap ref_m18)),
  (451584, prime_encode ref_m19, prime_encode (ref_swap ref_m19)),
  (451584, prime_encode ref_m20, prime_encode (ref_swap ref_m20)),
  (451584, prime_encode ref_m21, prime_encode (ref_swap ref_m21)),
  (451584, prime_encode ref_m22, prime_encode (ref_swap ref_m22)),
  (451584, prime_encode ref_m23, prime_encode (ref_swap ref_m23)),
  (451584, prime_encode ref_m24, prime_encode (ref_swap ref_m24)),
  (451584, prime_encode ref_m25, prime_encode (ref_swap ref_m25)),
  (451584, prime_encode ref_m26, prime_encode (ref_swap ref_m26)),
  (451584, prime_encode ref_m27, prime_encode (ref_swap ref_m27)),
  (451584, prime_encode ref_m28, prime_encode (ref_swap ref_m28)),
  (451584, prime_encode ref_m29, prime_encode (ref_swap ref_m29)),
  (451584, prime_encode ref_m30, prime_encode (ref_swap ref_m30)),
  (451584, prime_encode ref_m31, prime_encode (ref_swap ref_m31)),
  (451584, prime_encode ref_m32, prime_encode (ref_swap ref_m32)),
  (451584, prime_encode ref_m33, prime_encode (ref_swap ref_m33)),
  (451584, prime_encode ref_m34, prime_encode (ref_swap ref_m34)),
  (451584, prime_encode ref_m35, prime_encode (ref_swap ref_m35)),
  (451584, prime_encode ref_m36, prime_encode (ref_swap ref_m36)),
  (451584, prime_encode ref_m37, prime_encode (ref_swap ref_m37)),
  (451584, prime_encode ref_m38, prime_encode (ref_swap ref_m38)),
  (451584, prime_encode ref_m39, prime_encode (ref_swap ref_m39)),
  (451584, prime_encode ref_m40, prime_encode (ref_swap ref_m40)),
  (451584, prime_encode ref_m41, prime_encode (ref_swap ref_m41)),
  (451584, prime_encode ref_m42, prime_encode (ref_swap ref_m42)),
  (451584, prime_encode ref_m43, prime_encode (ref_swap ref_m43)),
  (451584, prime_encode ref_m44, prime_encode (ref_swap ref_m44)),
  (451584, prime_encode ref_m45, prime_encode (ref_swap ref_m45)),
  (451584, prime_encode ref_m46, prime_encode (ref_swap ref_m46)),
  (451584, prime_encode ref_m47, prime_encode (ref_swap ref_m47)),
  (-62720, n2lit, prime_encode ref_normPoly)]

def IT : List Item := C0 ++ C1 ++ C2 ++ C3 ++ C4 ++ C5 ++ C6 ++ C7 ++ C8 ++ C9 ++ C10 ++ C11 ++ C12 ++ C13 ++ C14 ++ C15 ++ C16 ++ CL

theorem IT_len : IT.length = 321 := by decide +kernel

end HS4Cert
