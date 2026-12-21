module

public import LeanLibrary.ComplexDynamics.PoleAvoidance.Defs

public section

namespace LeanLibrary.PoleAvoidance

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

theorem pole_avoided {a w : ℂ} {D : ℝ} (ha : a ≠ 0) (hd : 0 < D)
    (hw : ∀ n : ℤ, D ≤ ‖w - (n : ℂ)/a‖) : w ∈ regularSet a := by
  -- BEGIN PROOF
  apply (regular_iff ha (factor_eq ha)).mpr
  intro n hn
  have hh := hw n
  rw [hn, sub_self, norm_zero] at hh
  exact hd.not_ge hh
  -- END PROOF

end LeanLibrary.PoleAvoidance
