module

public import LeanLibrary.ComplexDynamics.RotationInverse.Defs

public section

namespace LeanLibrary.RotationInverse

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

theorem branch_unique {b g : ℂ → ℂ} {r : ℝ} (h : Branch b g r) :
    InjOn g (ball 0 (targetR r)) := by
  -- BEGIN PROOF
  intro x hx y hy he
  exact (h.right hx).symm.trans ((congrArg b he).trans (h.right hy))
  -- END PROOF

end LeanLibrary.RotationInverse
