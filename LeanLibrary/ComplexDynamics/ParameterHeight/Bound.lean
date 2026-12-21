module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Defs

public section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

theorem parameter_scaled_bound {c : ℂ} (hr : 0 < basinRadius c ∧ basinRadius c ≤ 1)
    (he : basinRadius c ^ 2 = Real.exp (-parameterHeight c))
    (hl : 2 ≤ ‖c‖ → Real.log (‖c‖/2) ≤ parameterHeight c) :
    ‖scaledParameter c‖ ≤ 2 := by
  -- BEGIN PROOF
  rw [scaledParameter, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  rcases le_total ‖c‖ 2 with hc | hc
  · exact (mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ hr.1.le hr.2)).trans hc
  · have hh := Real.exp_le_exp.mpr (hl hc)
    rw [Real.exp_log (by linarith : 0 < ‖c‖ / 2)] at hh
    rw [he, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  -- END PROOF

end LeanLibrary.ParameterHeight
