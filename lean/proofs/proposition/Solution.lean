-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Entanglement.HiguchiSudbery.HiguchiSudberyEntropyMaximum

open scoped BigOperators
open D5.S3.Quantum.Entanglement.HiguchiSudbery

private theorem hs4Average_eq (z : Fin 16 → ℂ)
    (hz : (∑ i, Complex.normSq (z i)) = 1) :
    hs4AverageEntropy z = averageEntropy z hz := by
  unfold hs4AverageEntropy averageEntropy
  apply congrArg (fun total : ℝ => total / (3 * Real.log 2))
  apply Finset.sum_congr rfl
  intro cut _
  rw [D5.S3.Quantum.Information.InputInformationBalance.entropy_eq_sum] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  have upstream := D5.S3.Quantum.Entanglement.HiguchiSudbery.result
  unfold D5.S3.Quantum.Entanglement.HiguchiSudbery.claim at upstream
  obtain ⟨upper, attains⟩ := upstream
  unfold wishpool_target_prop
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (hs4Average_eq z hz).trans_le (upper z hz)
  · obtain ⟨hUnit, hValue⟩ := attains
    have hNorm : (∑ i, Complex.normSq (hs4M4 i)) = 1 := hUnit
    exact ⟨hNorm, (hs4Average_eq hs4M4 hNorm).trans hValue⟩
