module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem common_angles (h0 : turn 0 = 1) (hc : ContinuousAt turn 0)
    (ht : ∀ᶠ a in 𝓝 (0 : ℂ), ‖a‖ ≤ ‖turn a - 1‖ ∧ ‖turn a - 1‖ ≤ 10 * ‖a‖) :
    ∃ r : ℝ, SmallAngles r := by
  -- BEGIN PROOF
  have hw : window ∈ 𝓝 (1 : ℂ) := by
    unfold window
    exact ball_mem_nhds _ (by norm_num [radius])
  have hrange : ∀ᶠ a in 𝓝 (0 : ℂ), turn a ∈ window :=
    hc.tendsto.eventually (h0.symm ▸ hw)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hrange.and ht)
  let r := min R (1 / 100 : ℝ)
  have hsub : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  refine ⟨r, lt_min hR (by norm_num), min_le_right _ _, ?_, ?_, ?_⟩
  · exact fun _ ha => (hball (hsub ha)).1
  · exact fun _ ha => (hball (hsub ha)).2.1
  · exact fun _ ha => (hball (hsub ha)).2.2
  -- END PROOF

end LeanLibrary.LogarithmicRotation
