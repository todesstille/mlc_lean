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

theorem slope_close {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    ‖slopeMap h z - 1‖ ≤ 4 * ‖z‖ ∧ 1/2 ≤ ‖slopeMap h z‖ := by
  -- BEGIN PROOF
  have hc := slope_control hh
  have hb := (secant_bounds hc 0 (mem_closedBall_self hc.pos.le) z
    (mem_closedBall_zero_iff.mpr hz)).2
  rw [(slope_analytic (base_data hh)).2, sub_zero] at hb
  have ht := norm_sub_norm_le (1 : ℂ) (slopeMap h z)
  rw [norm_one, norm_sub_rev (1 : ℂ) (slopeMap h z)] at ht
  norm_num [radius] at hz
  exact ⟨hb, by linarith⟩
  -- END PROOF

end LeanLibrary.ParabolicInfinity
