module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Defs

public section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

theorem escape_step {c z : ℂ} (ha : 2 ≤ ‖z‖) (hc : 2 * ‖c‖ ≤ ‖z‖^2) :
    ‖z‖^2/2 ≤ ‖quadraticMap c z‖ ∧ ‖z‖ ≤ ‖quadraticMap c z‖ := by
  -- BEGIN PROOF
  have ht := norm_sub_le (quadraticMap c z) c
  rw [quadraticMap_def, add_sub_cancel_right, norm_pow] at ht
  change ‖z‖^2 ≤ ‖quadraticMap c z‖ + ‖c‖ at ht
  have hsq : ‖z‖^2 / 2 ≤ ‖quadraticMap c z‖ := by linarith
  refine ⟨hsq, le_trans ?_ hsq⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (norm_nonneg z)]
  -- END PROOF

end LeanLibrary.ParameterHeight
