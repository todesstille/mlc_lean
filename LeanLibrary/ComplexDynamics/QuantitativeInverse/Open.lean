module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem image_open {v : ℂ → ℂ} {r : ℝ} (h : Controlled v r)
    (hn : ∀ z ∈ closedBall (0 : ℂ) r, deriv v z ≠ 0) :
    IsOpen (v '' ball (0 : ℂ) r) := by
  -- BEGIN PROOF
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  have hz' := ball_subset_closedBall hz
  exact regular_image (isOpen_ball.mem_nhds hz) (h.analytic z hz') (hn z hz')
  -- END PROOF

end LeanLibrary.QuantitativeInverse
