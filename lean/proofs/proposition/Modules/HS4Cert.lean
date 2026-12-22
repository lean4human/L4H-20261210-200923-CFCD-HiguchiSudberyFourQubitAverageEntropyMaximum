import HS4Cert.Band0
import HS4Cert.Band1
import HS4Cert.Band2
import HS4Cert.Band3
import HS4Cert.Band4
import HS4Cert.Band5
import HS4Cert.Band6
import HS4Cert.Band7
import D5.S3.Quantum.Entanglement.HiguchiSudbery.HiguchiSudberyEntropyMaximum
import Batteries.Tactic.OpenPrivate

/-! The Higuchi–Sudbery entropy bound of trureturing `HiguchiSudberyEntropyMaximum` (5f1bb01d), with the
certificate identity checked band by band.

`result` repeats the trureturing proof of `HiguchiSudberyEntropyMaximum.result`. The only change is the
certificate identity `ref_eval (ref_vars z) ref_lhs = ref_eval (ref_vars z) ref_rhs`: instead of
`prime_certificate_identity` (prime-encoded chunk, group and join literals of up to 5008 terms, one kernel
decision each), `cert_identity` splits the monomial keys into bands and checks, in every band, a chain of
small decisions that adds the band part of each item of `RHS - LHS` and ends with the empty polynomial. -/

open D5.S3.Quantum.Entanglement.HiguchiSudbery
open Matrix Real Polynomial
open scoped BigOperators ComplexOrder MatrixOrder
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open private prime_eval prime_primeVars ref_eval ref_vars ref_lhs ref_rhs ref_eval_add ref_eval_scale ref_eval_mul
  ref_normPoly ref_rawBlock0 ref_rawBlock1 ref_rawBlock2 ref_rawBlock3 ref_rawBlock4 ref_rawBlock5 ref_rawBlock6 ref_rawBlock7 ref_rawBlock8 ref_rawBlock9 ref_rawBlock10 ref_rawBlock11 ref_rawBlock12 ref_rawBlock13 ref_rawBlock14 ref_rawBlock15 ref_rawBlock16
  from D5.S3.Quantum.Entanglement.HiguchiSudbery.SparseReflection
open private prime_eval_encode_vars from D5.S3.Quantum.Entanglement.HiguchiSudbery.PrimeReflection
open private e3_bound_of_certificate M4_unit M4_entropy
  from D5.S3.Quantum.Entanglement.HiguchiSudbery.HiguchiSudberyEntropyMaximum
open private totalMinorE3 spectrum_e3_eq_minors cutSpectrum hs4_of_spectral_e3
  from D5.S3.Quantum.Entanglement.HiguchiSudbery.HS4Assembly
open private squaredAmplitudeTotal from D5.S3.Quantum.Fibers.ProjectiveInteriorProbabilityFiber

namespace HS4Cert

theorem total_zero {R : Type*} [CommRing R] (x : ℕ → R) : (IT.map (itemVal x)).sum = 0 := by
  rw [← bandTotal_full,
    bandTotal_split x (lo := 0) (c := 409239314) (by norm_num) (by norm_num),
    bandTotal_split x (lo := 409239314) (c := 1025577605) (by norm_num) (by norm_num),
    bandTotal_split x (lo := 1025577605) (c := 2009453883) (by norm_num) (by norm_num),
    bandTotal_split x (lo := 2009453883) (c := 3596373143) (by norm_num) (by norm_num),
    bandTotal_split x (lo := 3596373143) (c := 6413525654) (by norm_num) (by norm_num),
    bandTotal_split x (lo := 6413525654) (c := 11785327429) (by norm_num) (by norm_num),
    bandTotal_split x (lo := 11785327429) (c := 22720510693) (by norm_num) (by norm_num),
    band_zero x band0_ok,
    band_zero x band1_ok,
    band_zero x band2_ok,
    band_zero x band3_ok,
    band_zero x band4_ok,
    band_zero x band5_ok,
    band_zero x band6_ok,
    band_zero x band7_ok]
  norm_num

theorem n2_eval (z : Fin 16 → ℂ) : prime_eval (prime_primeVars z) n2lit =
    ref_eval (ref_vars z) ref_normPoly * ref_eval (ref_vars z) ref_normPoly := by
  rw [← n2_ok, ev_msort, ev_bmulTo_full, prime_eval_encode_vars]; push_cast; ring

theorem C0_eval (z : Fin 16 → ℂ) :
    (C0.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock0 := by
  simp only [C0, ref_rawBlock0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C1_eval (z : Fin 16 → ℂ) :
    (C1.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock1 := by
  simp only [C1, ref_rawBlock1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C2_eval (z : Fin 16 → ℂ) :
    (C2.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock2 := by
  simp only [C2, ref_rawBlock2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C3_eval (z : Fin 16 → ℂ) :
    (C3.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock3 := by
  simp only [C3, ref_rawBlock3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C4_eval (z : Fin 16 → ℂ) :
    (C4.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock4 := by
  simp only [C4, ref_rawBlock4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C5_eval (z : Fin 16 → ℂ) :
    (C5.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock5 := by
  simp only [C5, ref_rawBlock5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C6_eval (z : Fin 16 → ℂ) :
    (C6.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock6 := by
  simp only [C6, ref_rawBlock6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C7_eval (z : Fin 16 → ℂ) :
    (C7.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock7 := by
  simp only [C7, ref_rawBlock7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C8_eval (z : Fin 16 → ℂ) :
    (C8.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock8 := by
  simp only [C8, ref_rawBlock8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C9_eval (z : Fin 16 → ℂ) :
    (C9.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock9 := by
  simp only [C9, ref_rawBlock9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C10_eval (z : Fin 16 → ℂ) :
    (C10.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock10 := by
  simp only [C10, ref_rawBlock10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C11_eval (z : Fin 16 → ℂ) :
    (C11.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock11 := by
  simp only [C11, ref_rawBlock11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C12_eval (z : Fin 16 → ℂ) :
    (C12.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock12 := by
  simp only [C12, ref_rawBlock12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C13_eval (z : Fin 16 → ℂ) :
    (C13.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock13 := by
  simp only [C13, ref_rawBlock13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C14_eval (z : Fin 16 → ℂ) :
    (C14.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock14 := by
  simp only [C14, ref_rawBlock14, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C15_eval (z : Fin 16 → ℂ) :
    (C15.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock15 := by
  simp only [C15, ref_rawBlock15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem C16_eval (z : Fin 16 → ℂ) :
    (C16.map (itemVal (prime_primeVars z))).sum = ref_eval (ref_vars z) ref_rawBlock16 := by
  simp only [C16, ref_rawBlock16, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem CL_eval (z : Fin 16 → ℂ) :
    (CL.map (itemVal (prime_primeVars z))).sum = -ref_eval (ref_vars z) ref_lhs := by
  simp only [CL, ref_lhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, itemVal, n2_eval,
    prime_eval_encode_vars, ref_eval_add, ref_eval_scale, ref_eval_mul]
  push_cast; ring

theorem cert_identity (z : Fin 16 → ℂ) : ref_eval (ref_vars z) ref_lhs = ref_eval (ref_vars z) ref_rhs := by
  have h := total_zero (prime_primeVars z)
  simp only [IT, List.map_append, List.sum_append, CL_eval, C0_eval, C1_eval, C2_eval, C3_eval, C4_eval, C5_eval, C6_eval, C7_eval, C8_eval, C9_eval, C10_eval, C11_eval, C12_eval, C13_eval, C14_eval, C15_eval, C16_eval] at h
  simp only [ref_rhs, ref_eval_add]
  linear_combination -h

theorem result : claim := by
  constructor
  · intro z hz
    change squaredAmplitudeTotal 15 z = 1 at hz
    have hminor : totalMinorE3 z ≤ (5/36) * squaredAmplitudeTotal 15 z ^ 3 :=
      e3_bound_of_certificate z (cert_identity z)
    have hspectral : (∑ c, (fun v => (Multiset.ofList [v 0, v 1, v 2, v 3]).esymm 3) (cutSpectrum z c)) ≤ 5/36 := by
      rw [spectrum_e3_eq_minors z hz]
      simpa only [hz, one_pow, mul_one] using hminor
    exact hs4_of_spectral_e3 z hz hspectral
  · exact ⟨M4_unit, M4_entropy⟩

end HS4Cert
