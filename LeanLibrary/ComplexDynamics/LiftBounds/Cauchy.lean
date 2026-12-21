module

public import LeanLibrary.ComplexDynamics.LiftBounds.Defs

public section

namespace LeanLibrary.LiftBounds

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
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance

theorem derivative_bound {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g localDisk)
    (hb : ∀ z ∈ localDisk, ‖g z‖ ≤ 1920) {w : ℂ} (hw : w ∈ inner) :
    ‖deriv g w‖ ≤ cauchyBound := by
  -- BEGIN PROOF
  have hr : 0 < radius / 16 := by norm_num [radius]
  have hin : closedBall w (radius / 16) ⊆ localDisk := by
    intro z hz
    have hw₀ : dist w (0 : ℂ) ≤ radius / 8 := mem_closedBall.mp hw
    have hzw := mem_closedBall.mp hz
    have htri := dist_triangle z w (0 : ℂ)
    exact mem_ball.mpr (by linarith)
  have hc := ha.differentiableOn.diffContOnCl_ball hin
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hr hc
    (C := 1920) (fun z hz => hb z (hin (sphere_subset_closedBall hz)))
  rw [iteratedDeriv_one] at hbound
  exact hbound.trans (by norm_num [radius, cauchyBound])
  -- END PROOF

end LeanLibrary.LiftBounds
