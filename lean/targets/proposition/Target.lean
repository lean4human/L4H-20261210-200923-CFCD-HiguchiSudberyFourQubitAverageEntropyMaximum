import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-- Flattenings for AB|CD, AC|BD, and AD|BC in computational basis order. -/
def hs4CutIndex (cut : Fin 3) : Matrix (Fin 4) (Fin 4) (Fin 16) :=
  ![!![0, 1, 2, 3; 4, 5, 6, 7; 8, 9, 10, 11; 12, 13, 14, 15],
    !![0, 1, 4, 5; 2, 3, 6, 7; 8, 9, 12, 13; 10, 11, 14, 15],
    !![0, 2, 4, 6; 1, 3, 5, 7; 8, 10, 12, 14; 9, 11, 13, 15]] cut

def hs4Flatten (z : Fin 16 → ℂ) (cut : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun r b => z (hs4CutIndex cut r b)

/-- Trace the rank-one density matrix over the complementary pair. -/
noncomputable def hs4Marginal (z : Fin 16 → ℂ) (cut : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun r s => ∑ b, hs4Flatten z cut r b * star (hs4Flatten z cut s b)

private theorem hs4MarginalHermitian (z : Fin 16 → ℂ) (cut : Fin 3) :
    (hs4Marginal z cut).IsHermitian := by
  have hGram : hs4Marginal z cut = hs4Flatten z cut * (hs4Flatten z cut)ᴴ := by
    ext r s
    simp [hs4Marginal, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hGram]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian

/-- Average of the three marginal von Neumann entropies in bits. -/
noncomputable def hs4AverageEntropy (z : Fin 16 → ℂ) : ℝ :=
  (∑ cut, ∑ i, Real.negMulLog ((hs4MarginalHermitian z cut).eigenvalues i)) /
    (3 * Real.log 2)

noncomputable def hs4Phase (d : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / d : ℝ) * Complex.I)

/-- The Higuchi–Sudbery vector in the basis indexed by 8a + 4b + 2c + d. -/
noncomputable def hs4M4 (i : Fin 16) : ℂ :=
  1 / (Real.sqrt 6 : ℂ) *
    (if i = 3 ∨ i = 12 then 1
     else if i = 5 ∨ i = 10 then hs4Phase 3
     else if i = 6 ∨ i = 9 then (hs4Phase 3)^2
     else 0)

def wishpool_target_prop : Prop :=
  (∀ (z : Fin 16 → ℂ), (∑ i, Complex.normSq (z i)) = 1 →
    hs4AverageEntropy z ≤ 1 + (1/2) * Real.logb 2 3) ∧
  (∃ _ : (∑ i, Complex.normSq (hs4M4 i)) = 1,
    hs4AverageEntropy hs4M4 = 1 + (1/2) * Real.logb 2 3)
