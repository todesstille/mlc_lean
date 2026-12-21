module

public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Defs

public section

namespace LeanLibrary.QuadraticDisplacement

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

theorem quotient_inj {a c : ℂ} (hi : Input Qzero a)
    (hconst : ∀ z, cofactor Qzero (turn a) z = c) (hc : c ≠ 0)
    (hinj : ∀ {s x y : ℂ}, s ≠ 0 → 1 + x*c ≠ 0 → 1 + y*c ≠ 0 →
      1 - s*c/(1+x*c) = 1 - s*c/(1+y*c) → x = y) :
    InjOn (quotient Qzero a) localDisk := by
  -- BEGIN PROOF
  intro x hx y hy he
  exact hinj (fixed_location hi).1
    (by simpa only [hconst] using (denom hi hx).2)
    (by simpa only [hconst] using (denom hi hy).2)
    (by simpa only [quotient, hconst] using he)
  -- END PROOF

end LeanLibrary.QuadraticDisplacement
