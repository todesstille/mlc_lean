module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem origin_data {h φ : ℂ → ℂ} (r : Represents h φ) : h 0 = 0 ∧ deriv h 0 = 1 := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ domainV := by simp [domainV]
  have hval : h (φ 0) = model 0 := r.equation hz
  have hder := (analytic_model r hz).2
  exact ⟨by simpa only [r.normal.map_zero, model, zero_mul] using hval,
    by simpa only [r.normal.map_zero, r.normal.deriv_zero, mul_zero, add_zero, one_mul, mul_one]
      using hder⟩
  -- END PROOF

end LeanLibrary.NearParabolicFamily
