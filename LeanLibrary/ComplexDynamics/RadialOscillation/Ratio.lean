module

public import LeanLibrary.ComplexDynamics.RadialOscillation.Defs

public section

namespace LeanLibrary.RadialOscillation

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts

theorem small_scale_ratio {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) :
    ∃ L : ℝ, 1 < L ∧ L ≤ 2 ∧ ∀ t ρ : ℝ, 0 < t → ρ < L*t →
      (2*R)/t * (ρ-t) < ε := by
  -- BEGIN PROOF
  let q := min 1 (ε / (2 * R))
  have hR : 0 < 2 * R := by positivity
  have hq : 0 < q := lt_min (by norm_num) (div_pos he hR)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hb : q * (2 * R) ≤ ε := (le_div_iff₀ hR).mp (min_le_right _ _)
  refine ⟨1 + q, by linarith, by linarith, ?_⟩
  intro t ρ ht hρ
  have hh : ρ - t < q * t := by linarith only [hρ]
  have hm := mul_lt_mul_of_pos_left hh hR
  have hbt := mul_le_mul_of_nonneg_right hb ht.le
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ ht).mpr (hm.trans_le (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hbt))
  -- END PROOF

end LeanLibrary.RadialOscillation
