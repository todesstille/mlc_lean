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

theorem distance_product {a w : ℂ} {n : ℤ}
    (he : Complex.log (factor a w) / kappa = -a * (w - (n : ℂ)/a))
    (hf : ‖factor a w - 1‖ < 1/2) :
    ‖a‖ * ‖w - (n : ℂ)/a‖ ≤ ‖factor a w - 1‖ := by
  -- BEGIN PROOF
  have hb := logarithm_bound hf kappa_size.1
  simpa only [he, norm_mul, norm_neg] using hb
  -- END PROOF

end LeanLibrary.PoleAvoidance
