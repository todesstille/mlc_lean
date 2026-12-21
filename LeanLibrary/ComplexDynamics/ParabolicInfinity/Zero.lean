module

public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Defs

public section

namespace LeanLibrary.ParabolicInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem transit_nonzero {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hz : z ≠ 0) :
    coeff h ≠ 0 ∧ transit h z ≠ 0 := by
  -- BEGIN PROOF
  have hb : 1 ≤ ‖coeff h‖ := (coefficient_bounds hh).1
  have hn : coeff h ≠ 0 := norm_pos_iff.mp (by linarith)
  exact ⟨hn, neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hn hz))⟩
  -- END PROOF

end LeanLibrary.ParabolicInfinity
