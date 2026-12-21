module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem second_size {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hl : l ∈ window) :
    ‖second h l - 1‖ ≤ 24 * ‖l-1‖ := by
  -- BEGIN PROOF
  have hs := source_data hh hl
  have hd := (deriv_separation (slope_control hh) (ball_subset_closedBall hs.range)).2
  have hl' := (window_bounds hl).2.2.1
  rw [second_identity hh hl, add_sub_cancel_left, norm_mul, norm_mul]
  calc
    ‖l‖ * ‖source h l‖ * ‖deriv (slopeMap h) (source h l)‖ ≤
        (2 * (3 * ‖l-1‖)) * 4 := by gcongr; exact hs.upper
    _ = 24 * ‖l-1‖ := by ring
  -- END PROOF

end LeanLibrary.SecondMultiplier
