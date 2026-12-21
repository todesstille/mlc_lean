module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem left_value {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) : LeftPoint P criticalValue ∧ project P criticalValue = criticalValue := by
  -- BEGIN PROOF
  refine ⟨⟨P.value, ?_, ?_⟩, ?_⟩
  · rw [P.normalize, Complex.one_re]
    norm_num
  · rw [P.normalize, Complex.one_re]
    norm_num
  · rw [project, P.normalize, mul_one, kappa, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  -- END PROOF

end LeanLibrary.PetalProjection
