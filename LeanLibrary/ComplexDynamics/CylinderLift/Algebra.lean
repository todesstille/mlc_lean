module

public import LeanLibrary.ComplexDynamics.CylinderLift.Defs

public section

namespace LeanLibrary.CylinderLift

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

theorem semiconjugacy_product {z s u q e : ℂ} (hz : z*(1-e) = s)
    (hu : 1+z*u ≠ 0) (hq : q ≠ 0) (he : q = 1 - s*u/(1+z*u)) :
    (1-e/q) * (z + z*(z-s)*u) = s := by
  -- BEGIN PROOF
  have hfirst : q * (1 + z * u) = 1 + (z - s) * u := by
    rw [he, sub_mul, one_mul, div_mul_cancel₀ _ hu]
    ring
  have hsecond : (q - e) * (1 + z * u) = 1 - e := by
    rw [sub_mul, hfirst]
    linear_combination u * hz
  have hpoly : z + z * (z - s) * u = z * (q * (1 + z * u)) := by
    rw [hfirst]
    ring
  calc
    _ = z * ((1 - e / q) * q) * (1 + z * u) := by rw [hpoly]; ring
    _ = z * ((q - e) * (1 + z * u)) := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hq, mul_assoc]
    _ = s := by rw [hsecond, hz]
  -- END PROOF

end LeanLibrary.CylinderLift
