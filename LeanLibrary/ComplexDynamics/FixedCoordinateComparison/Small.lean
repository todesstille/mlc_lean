module

public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Defs

public section

namespace LeanLibrary.FixedCoordinateComparison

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
open LeanLibrary.LiftBounds
open LeanLibrary.QuadraticDisplacement
open LeanLibrary.PeriodDrift

theorem small_real {r : ℝ} (hr : SmallAngles r) {a : ℝ} (ha : 0 < a) (har : a < r) :
    Input Qzero a ∧ ‖(a : ℂ)‖ = a := by
  -- BEGIN PROOF
  have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hb : (a : ℂ) ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff, hn]
  exact ⟨from_angles hr (mem_insert _ _) hb (by exact_mod_cast ha.ne'), hn⟩
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison
