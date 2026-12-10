/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CurlingNumberPartial.Defs
public import CurlingNumberPartial.R64.M001
public import CurlingNumberPartial.R64.M002
public import CurlingNumberPartial.R64.M004
public import CurlingNumberPartial.R64.M006
public import CurlingNumberPartial.R64.M007
public import CurlingNumberPartial.R64.M008
public import CurlingNumberPartial.R64.M010
public import CurlingNumberPartial.R64.M014
public import CurlingNumberPartial.R64.M016
public import CurlingNumberPartial.R64.M017
public import CurlingNumberPartial.R64.M019
public import CurlingNumberPartial.R64.M022
public import CurlingNumberPartial.R64.M027
public import CurlingNumberPartial.R64.M030
public import CurlingNumberPartial.R64.M031
public import CurlingNumberPartial.R64.M032
public import CurlingNumberPartial.R64.M034
public import CurlingNumberPartial.R64.M036
public import CurlingNumberPartial.R64.M041
public import CurlingNumberPartial.R64.M065
public import CurlingNumberPartial.R64.M081
public import CurlingNumberPartial.R64.M083
public import CurlingNumberPartial.R64.M085
public import CurlingNumberPartial.R64.M097
public import CurlingNumberPartial.R64.M098
public import CurlingNumberPartial.R64.M103

@[expose] public section

namespace CurlingPartialBank.ReachesOneOfEventualSquaresThirteen

open CurlingNumberPartial

namespace CurlingNumberPartial.BinaryResetWindow

open CurlingPartialR64.M036.CurlingRecurrence.CurlingMissingTransition
open CurlingPartialR64.M010.CurlingNumberPartial.RecordWindow
open CurlingPartialR64.M097.CoveredAlphabet
open CurlingPartialR64.M098.GeneratedCover
open CurlingPartialR64.M032.CurlingNumberPartial.FloorRun
/-- The final two of the recurrent nine-letter marker starts another five
binary outputs, including the two itself. -/
private theorem recurrent_binary_thirteen {L : List ℤ} (ne : L ≠ [])
    (never : ∀ t, k (S L t) ≠ 1) (B : ℕ) :
    ∃ a ≥ B, ∀ j < 13, k (S L (a+j)) = 2 ∨ k (S L (a+j)) = 3 := by
  obtain ⟨n,late,mark⟩ := recurrent_222322232 L ne never (2*L.length+B+9)
  let a := n-L.length-9
  have coord : n = L.length+a+9 := by dsimp [a]; omega
  have low (v : ℕ) : 2 ≤ k (S L v) := by
    have := one_le_k (S_ne_nil ne v)
    have := never v
    omega
  have readAt (j : ℕ) (hj : j < 9) := mark.2 (8-j) (by change 8-j < 9; omega)
  have marker (j : ℕ) (hj : j < 9) :
      some (Int.ofNat (k (S L (a+j)))) =
        ([2,3,2,2,2,3,2,2,2] : List ℤ)[8-j]? := by
    have h := readAt j hj
    rwa [show n-1-(8-j)=L.length+(a+j) by omega, word_generated] at h
  have last := marker 8 (by decide)
  have two : k (S L (a+8)) = 2 := Int.ofNat.inj (Option.some.inj last)
  refine ⟨a,by dsimp [a]; omega,fun j hj => ?_⟩
  by_cases early : j < 9
  · have h := marker j early
    have mem := List.mem_of_getElem? h.symm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h <;>
      first | exact Or.inl (Int.ofNat.inj h) | exact Or.inr (Int.ofNat.inj h)
  · have hi := five_after_two (j := j-8) (by dsimp [a]; omega) two (by omega)
      (fun i _ => low _)
    rw [show a+8+(j-8)=a+j by omega] at hi
    have := low (a+j)
    omega

/-- If late terminal squares have periods at most thirteen, the alphabet
beyond one occurrence of the recurrent reset consists of two and three. -/
private theorem binary_tail_of_thirteen_periods {L : List ℤ} (ne : L ≠ [])
    (never : ∀ t, k (S L t) ≠ 1) {B : ℕ}
    (cover : ∀ t ≥ B, ∃ Q : List ℤ, Q ≠ [] ∧ Q.length ≤ 13 ∧ Q ++ Q <:+ S L t) :
    ∃ N, ∀ t ≥ N, k (S L t) = 2 ∨ k (S L t) = 3 := by
  obtain ⟨s,late,start⟩ := recurrent_binary_thirteen ne never (B+26)
  let a := s-26
  have base : a+26=s := by dsimp [a]; omega
  refine ⟨s,fun t ht => ?_⟩
  let j := t-s
  let Y := runBlock L a (27+j)
  have yl : Y.length = 27+j := runBlock_length ..
  have entry (i : ℕ) (hi : i < Y.length) :
      Y[i]? = some (Int.ofNat (k (S L (a+i)))) := block_letter (by omega)
  have init (u : ℕ) (hu : u < 13) (x : ℤ) (atX : Y[26+u]? = some x) : x=2 ∨ x=3 := by
    have fits : 26+u < Y.length := by
      by_contra! bad
      simp [List.getElem?_eq_none bad] at atX
    have eq := Option.some.inj (atX.symm.trans (entry _ fits))
    rcases start u hu with h|h <;> rw [← base,Nat.add_assoc] at h <;> simp_all
  have sqs (i : ℕ) (lo : 26+13 ≤ i) (fit : i < Y.length) :
      ∃ Q : List ℤ, Q ≠ [] ∧ Q.length ≤ 13 ∧ Q++Q <:+ Y.take (i+1) := by
    obtain ⟨Q,qn,size,sq⟩ := cover (a+(i+1)) (by omega)
    exact ⟨Q,qn,size,square_in_block (by omega) (by omega) sq⟩
  have good := propagate init sqs j (by omega) _ (entry (26+j) (by omega))
  rw [show a+(26+j)=t by dsimp [j]; omega] at good
  exact good.imp Int.ofNat.inj Int.ofNat.inj

end CurlingNumberPartial.BinaryResetWindow

namespace CurlingNumberPartial.BinarySquareExclusion

open CurlingPartialR64.M103.RecurrentCover
open CurlingPartialR64.M036.CurlingRecurrence.CurlingMissingTransition
abbrev T := CurlingPartialR64.M103.RecurrentCover.Tree

def certificate : T :=
  let c0 : T := .split (.power 1) (.split (.power 1) (.power 1))
  let c1 : T := .split (.power 13) c0
  let c2 : T := .split (.power 4) c1
  let c3 : T := .split (.power 1) c2
  let c4 : T := .forced .square
  let c5 : T := .split (.power 21) c4
  let c6 : T := .split (.power 4) c5
  let c7 : T := .forced c6
  let c8 : T := .split (.power 1) c7
  let c9 : T := .forced c8
  let c10 : T := .forced c9
  let c11 : T := .forced c10
  let c12 : T := .split (.power 1) c11
  let c13 : T := .forced c12
  let c14 : T := .forced c13
  let c15 : T := .forced c14
  let c16 : T := .split (.power 4) c15
  let c17 : T := .forced c16
  let c18 : T := .forced c17
  let c19 : T := .split (.power 1) c18
  let c20 : T := .forced c19
  let c21 : T := .forced c20
  let c22 : T := .forced c21
  let c23 : T := .split (.power 1) c22
  let c24 : T := .forced c23
  let c25 : T := .forced c24
  let c26 : T := .forced c25
  let c27 : T := .split (.power 4) c26
  let c28 : T := .forced c27
  let c29 : T := .split (.power 1) c28
  let c30 : T := .forced c29
  let c31 : T := .forced c30
  let c32 : T := .forced c31
  let c33 : T := .split (.power 1) c32
  let c34 : T := .forced c33
  let c35 : T := .forced c34
  let c36 : T := .forced c35
  let c37 : T := .split (.power 4) c36
  let c38 : T := .forced c37
  let c39 : T := .forced c38
  let c40 : T := .split (.power 1) c39
  let c41 : T := .forced c40
  let c42 : T := .forced c41
  let c43 : T := .forced c42
  let c44 : T := .split (.power 1) c43
  let c45 : T := .forced c44
  let c46 : T := .forced c45
  let c47 : T := .forced c46
  let c48 : T := .split (.power 4) c47
  let c49 : T := .forced c48
  let c50 : T := .split (.power 1) c49
  let c51 : T := .forced c50
  let c52 : T := .forced c51
  let c53 : T := .forced c52
  let c54 : T := .split (.power 1) c53
  let c55 : T := .forced c54
  let c56 : T := .forced c55
  let c57 : T := .forced c56
  let c58 : T := .split c3 c57
  let c59 : T := .forced c7
  let c60 : T := .split (.power 1) c59
  let c61 : T := .forced c60
  let c62 : T := .forced c61
  let c63 : T := .forced c62
  let c64 : T := .split (.power 1) c63
  let c65 : T := .forced c64
  let c66 : T := .forced c65
  let c67 : T := .forced c66
  let c68 : T := .split (.power 4) c67
  let c69 : T := .forced c68
  let c70 : T := .split (.power 1) c69
  let c71 : T := .forced c70
  let c72 : T := .forced c71
  let c73 : T := .forced c72
  let c74 : T := .split (.power 1) c73
  let c75 : T := .forced c74
  let c76 : T := .forced c75
  let c77 : T := .forced c76
  let c78 : T := .split (.power 4) c77
  let c79 : T := .forced c78
  let c80 : T := .forced c79
  let c81 : T := .split (.power 1) c80
  let c82 : T := .forced c81
  let c83 : T := .forced c82
  let c84 : T := .forced c83
  let c85 : T := .split (.power 1) c84
  let c86 : T := .forced c85
  let c87 : T := .forced c86
  let c88 : T := .forced c87
  let c89 : T := .split (.power 4) c88
  let c90 : T := .forced c89
  let c91 : T := .split (.power 1) c90
  let c92 : T := .forced c91
  let c93 : T := .forced c92
  let c94 : T := .forced c93
  let c95 : T := .split (.power 1) c94
  let c96 : T := .forced c95
  let c97 : T := .forced c96
  let c98 : T := .forced c97
  let c99 : T := .split (.power 4) c98
  let c100 : T := .forced c99
  let c101 : T := .forced c100
  let c102 : T := .split (.power 1) c101
  let c103 : T := .forced c102
  let c104 : T := .forced c103
  let c105 : T := .forced c104
  let c106 : T := .split (.power 1) c105
  let c107 : T := .forced c106
  let c108 : T := .forced c107
  let c109 : T := .forced c108
  let c110 : T := .split c58 c109
  let c111 : T := .split (.power 9) c0
  let c112 : T := .split (.power 9) c111
  let c113 : T := .split (.power 1) c112
  let c114 : T := .forced c113
  let c115 : T := .forced c114
  let c116 : T := .forced c115
  let c117 : T := .split (.power 1) c116
  let c118 : T := .forced c117
  let c119 : T := .forced c118
  let c120 : T := .forced c119
  let c121 : T := .split c110 c120
  let c122 : T := .split (.power 1) c121
  let c123 : T := .split (.power 1) .square
  let c124 : T := .forced c123
  let c125 : T := .forced c124
  let c126 : T := .forced c125
  let c127 : T := .split c122 c126
  let c128 : T := .split c127 c126
  let c129 : T := .split (.power 5) c0
  let c130 : T := .split (.power 5) c129
  let c131 : T := .split (.power 1) c130
  let c132 : T := .forced c131
  let c133 : T := .forced c132
  let c134 : T := .forced c133
  let c135 : T := .split c128 c134
  let c136 : T := .split (.power 1) c135
  let c137 : T := .split c136 .square
  let c138 : T := .split c137 .square
  let c139 : T := .forced c138
  let c140 : T := .split (.power 4) c139
  let c141 : T := .split (.power 1) c140
  let c142 : T := .forced c141
  let c143 : T := .forced c142
  let c144 : T := .forced c143
  let c145 : T := .split (.power 1) c144
  let c146 : T := .forced c145
  let c147 : T := .forced c146
  let c148 : T := .forced c147
  let c149 : T := .split (.power 1) c148
  let c150 : T := .forced c149
  let c151 : T := .forced c150
  let c152 : T := .forced c151
  let c153 : T := .split (.power 4) c152
  let c154 : T := .split (.power 1) c153
  let c155 : T := .split c6 c4
  let c156 : T := .split (.power 1) c155
  let c157 : T := .split (.power 7) c4
  let c158 : T := .split (.power 1) c157
  let c159 : T := .forced c158
  let c160 : T := .forced c159
  let c161 : T := .forced c160
  let c162 : T := .split c156 c161
  let c163 : T := .split (.power 21) c126
  let c164 : T := .forced c163
  let c165 : T := .split (.power 4) c164
  let c166 : T := .forced c165
  let c167 : T := .forced c166
  let c168 : T := .split (.power 1) c167
  let c169 : T := .forced c168
  let c170 : T := .forced c169
  let c171 : T := .forced c170
  let c172 : T := .split (.power 1) c171
  let c173 : T := .forced c172
  let c174 : T := .forced c173
  let c175 : T := .forced c174
  let c176 : T := .split (.power 4) c175
  let c177 : T := .forced c176
  let c178 : T := .split (.power 1) c177
  let c179 : T := .forced c178
  let c180 : T := .forced c179
  let c181 : T := .forced c180
  let c182 : T := .split (.power 1) c181
  let c183 : T := .forced c182
  let c184 : T := .forced c183
  let c185 : T := .forced c184
  let c186 : T := .split (.power 4) c185
  let c187 : T := .forced c186
  let c188 : T := .forced c187
  let c189 : T := .split (.power 1) c188
  let c190 : T := .forced c189
  let c191 : T := .forced c190
  let c192 : T := .forced c191
  let c193 : T := .split (.power 1) c192
  let c194 : T := .forced c193
  let c195 : T := .forced c194
  let c196 : T := .forced c195
  let c197 : T := .split (.power 4) c196
  let c198 : T := .forced c197
  let c199 : T := .split (.power 1) c198
  let c200 : T := .forced c199
  let c201 : T := .forced c200
  let c202 : T := .forced c201
  let c203 : T := .split (.power 1) c202
  let c204 : T := .forced c203
  let c205 : T := .forced c204
  let c206 : T := .forced c205
  let c207 : T := .split (.power 4) c206
  let c208 : T := .forced c207
  let c209 : T := .forced c208
  let c210 : T := .split (.power 1) c209
  let c211 : T := .forced c210
  let c212 : T := .forced c211
  let c213 : T := .forced c212
  let c214 : T := .split (.power 1) c213
  let c215 : T := .forced c214
  let c216 : T := .forced c215
  let c217 : T := .forced c216
  let c218 : T := .split c162 c217
  let c219 : T := .split c218 c4
  let c220 : T := .split (.power 1) c219
  let c221 : T := .split (.power 3) c4
  let c222 : T := .split c220 c221
  let c223 : T := .split c222 c126
  let c224 : T := .split c223 c4
  let c225 : T := .split (.power 4) c224
  let c226 : T := .split (.power 10) c4
  let c227 : T := .split (.power 1) c226
  let c228 : T := .forced c227
  let c229 : T := .forced c228
  let c230 : T := .forced c229
  let c231 : T := .split (.power 1) c230
  let c232 : T := .forced c231
  let c233 : T := .forced c232
  let c234 : T := .forced c233
  let c235 : T := .split c225 c234
  let c236 : T := .split c235 c4
  let c237 : T := .split (.power 1) c236
  let c238 : T := .split c237 c126
  let c239 : T := .split (.power 6) c4
  let c240 : T := .split (.power 1) c239
  let c241 : T := .forced c240
  let c242 : T := .forced c241
  let c243 : T := .forced c242
  let c244 : T := .split c238 c243
  let c245 : T := .split c244 c4
  let c246 : T := .split (.power 1) c245
  let c247 : T := .split c246 .square
  let c248 : T := .split (.power 2) c4
  let c249 : T := .split c247 c248
  let c250 : T := .forced c249
  let c251 : T := .split (.power 4) c250
  let c252 : T := .forced c251
  let c253 : T := .split (.power 1) c252
  let c254 : T := .forced c253
  let c255 : T := .forced c254
  let c256 : T := .forced c255
  let c257 : T := .split (.power 1) c256
  let c258 : T := .forced c257
  let c259 : T := .forced c258
  let c260 : T := .forced c259
  let c261 : T := .split (.power 4) c260
  let c262 : T := .forced c261
  let c263 : T := .forced c262
  let c264 : T := .split (.power 1) c263
  let c265 : T := .forced c264
  let c266 : T := .forced c265
  let c267 : T := .forced c266
  let c268 : T := .split (.power 1) c267
  let c269 : T := .forced c268
  let c270 : T := .forced c269
  let c271 : T := .forced c270
  let c272 : T := .split (.power 4) c271
  let c273 : T := .forced c272
  let c274 : T := .split (.power 1) c273
  let c275 : T := .forced c274
  let c276 : T := .forced c275
  let c277 : T := .forced c276
  let c278 : T := .split (.power 1) c277
  let c279 : T := .forced c278
  let c280 : T := .forced c279
  let c281 : T := .forced c280
  let c282 : T := .split c154 c281
  let c283 : T := .split c6 c234
  let c284 : T := .split c283 c4
  let c285 : T := .split (.power 1) c284
  let c286 : T := .split c285 c126
  let c287 : T := .split c286 c243
  let c288 : T := .split c287 c4
  let c289 : T := .split (.power 1) c288
  let c290 : T := .split c289 .square
  let c291 : T := .split c290 c248
  let c292 : T := .split c291 c4
  let c293 : T := .split (.power 4) c292
  let c294 : T := .split c293 c4
  let c295 : T := .split (.power 1) c294
  let c296 : T := .split c295 c161
  let c297 : T := .split c296 c217
  let c298 : T := .split c297 c4
  let c299 : T := .split (.power 1) c298
  let c300 : T := .split c299 c221
  let c301 : T := .split c300 c126
  let c302 : T := .forced c301
  let c303 : T := .split (.power 4) c302
  let c304 : T := .forced c303
  let c305 : T := .forced c304
  let c306 : T := .split (.power 1) c305
  let c307 : T := .forced c306
  let c308 : T := .forced c307
  let c309 : T := .forced c308
  let c310 : T := .split (.power 1) c309
  let c311 : T := .forced c310
  let c312 : T := .forced c311
  let c313 : T := .forced c312
  let c314 : T := .split (.power 4) c313
  let c315 : T := .forced c314
  let c316 : T := .split (.power 1) c315
  let c317 : T := .forced c316
  let c318 : T := .forced c317
  let c319 : T := .forced c318
  let c320 : T := .split (.power 1) c319
  let c321 : T := .forced c320
  let c322 : T := .forced c321
  let c323 : T := .forced c322
  let c324 : T := .split (.power 4) c323
  let c325 : T := .forced c324
  let c326 : T := .forced c325
  let c327 : T := .split (.power 1) c326
  let c328 : T := .forced c327
  let c329 : T := .forced c328
  let c330 : T := .forced c329
  let c331 : T := .split (.power 1) c330
  let c332 : T := .forced c331
  let c333 : T := .forced c332
  let c334 : T := .forced c333
  let c335 : T := .split c282 c334
  c335

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem valid : check 13 certificate [2,3,2,2,2,3,2,2,2] = true := by
  decide +kernel

/-- An eventually binary orbit with a square of period at most 13 at
every sufficiently late cut must reach one. -/
private theorem hit_of_binary_cover_13 {L : List ℤ} {N B : ℕ} (ne : L ≠ [])
    (bin : ∀ t ≥ N, k (S L t) = 2 ∨ k (S L t) = 3)
    (cover : ∀ t ≥ B, ∃ Q : List ℤ, Q ≠ [] ∧ Q.length ≤ 13 ∧ Q ++ Q <:+ S L t) :
    ∃ t, k (S L t) = 1 := by
  by_contra! never
  exact excludes ne never bin cover certificate _ valid (recurrent_222322232 L ne never)

end CurlingNumberPartial.BinarySquareExclusion

namespace ShortSquareOrbit
open CurlingNumberPartial
/-- Every nonempty integer seed reaches one if, before the first
one, every sufficiently late state ends in a square of period at most thirteen. -/
theorem reaches_one_of_eventual_squares_thirteen (L : List ℤ) (ne : L ≠ [])
    (bounded : ∃ B, ∀ t ≥ B, (∀ i ≤ t, k (S L i) ≠ 1) →
      ∃ Q : List ℤ, Q ≠ [] ∧ Q.length ≤ 13 ∧ Q ++ Q <:+ S L t) :
    ∃ t, k (S L t) = 1 := by
  by_contra! never
  obtain ⟨B,atCut⟩ := bounded
  have cover (t : ℕ) (late : B ≤ t) := atCut t late (fun i _ => never i)
  obtain ⟨N,bin⟩ := BinaryResetWindow.binary_tail_of_thirteen_periods ne never cover
  obtain ⟨t,hit⟩ := BinarySquareExclusion.hit_of_binary_cover_13 ne bin cover
  exact never t hit

end ShortSquareOrbit

end CurlingPartialBank.ReachesOneOfEventualSquaresThirteen
