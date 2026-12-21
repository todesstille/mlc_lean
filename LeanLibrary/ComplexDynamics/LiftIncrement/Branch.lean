module

public import LeanLibrary.ComplexDynamics.LiftIncrement.Defs

public section

namespace LeanLibrary.LiftIncrement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor

theorem branch_disk {q s : ℂ} (hs : s ∈ localDisk) (hq : ‖q-1‖ ≤ 32 * ‖s‖) :
    ‖q-1‖ < 1/2 ∧ q ∈ Complex.slitPlane ∧ q ≠ 0 := by
  -- BEGIN PROOF
  have hs' : ‖s‖ < radius/4 := mem_ball_zero_iff.mp hs
  norm_num [radius] at hs'
  have hb : ‖q-1‖ < 1/2 := by linarith
  have hre := Complex.re_le_norm (1-q)
  rw [norm_sub_rev (1 : ℂ) q, Complex.sub_re, Complex.one_re] at hre
  have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (show 0 < q.re by linarith))
  exact ⟨hb, hslit, Complex.slitPlane_ne_zero hslit⟩
  -- END PROOF

end LeanLibrary.LiftIncrement
