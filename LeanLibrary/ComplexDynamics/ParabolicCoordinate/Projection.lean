module

public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Defs

public section

namespace LeanLibrary.ParabolicCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics

theorem small_transit {h : ℂ → ℂ} (hh : h ∈ baseClass) {w : ℂ} (hw : outerRadius < w.re) :
    w ≠ 0 ∧ transit h w ≠ 0 ∧ ‖transit h w‖ ≤ radius ∧ ‖transit h w‖ ≤ w.re⁻¹ := by
  -- BEGIN PROOF
  have hr : 0 < outerRadius := by norm_num [outerRadius]
  have hp := hr.trans hw
  have hn := norm_pos_iff.mp (hp.trans_le (Complex.re_le_norm w))
  have hi := (transit_bound hh w).trans (inv_anti₀ hp (Complex.re_le_norm w))
  have hd : (outerRadius : ℝ)⁻¹ ≤ radius := by norm_num [outerRadius, radius]
  exact ⟨hn, (transit_nonzero hh hn).2, hi.trans ((inv_anti₀ hr hw.le).trans hd), hi⟩
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
