module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem positive_direction {z : ℂ} (hn : z ≠ 0) (hr : 19/2 ≤ (z⁻¹).re) :
    19/2 * ‖z‖^2 ≤ z.re := by
  -- BEGIN PROOF
  rw [Complex.inv_re, ← Complex.sq_norm] at hr
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hn) 2)).mp hr
  -- END PROOF

end LeanLibrary.CriticalPetal
