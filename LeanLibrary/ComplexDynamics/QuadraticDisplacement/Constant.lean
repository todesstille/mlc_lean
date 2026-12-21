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

theorem linear_secant (u v : ℂ) :
    dslope (fun z : ℂ => 1 + (27/16)*z) u v = 27/16 := by
  -- BEGIN PROOF
  rcases eq_or_ne v u with rfl | hne
  · have hd : HasDerivAt (fun z : ℂ => (27/16)*z) (27/16) v := by
      simpa only [mul_one] using (hasDerivAt_id' v).const_mul (27/16 : ℂ)
    rw [dslope_same]
    exact (hd.const_add 1).deriv
  · rw [dslope_of_ne _ hne, slope_def_field, div_eq_iff (sub_ne_zero.mpr hne)]
    ring
  -- END PROOF

end LeanLibrary.QuadraticDisplacement
