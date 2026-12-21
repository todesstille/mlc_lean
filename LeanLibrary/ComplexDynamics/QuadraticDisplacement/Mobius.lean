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

theorem mobius_inj {s c x y : ℂ} (hs : s ≠ 0) (hc : c ≠ 0) (hx : 1 + x*c ≠ 0) (hy : 1 + y*c ≠ 0)
    (he : 1 - s*c/(1+x*c) = 1 - s*c/(1+y*c)) : x = y := by
  -- BEGIN PROOF
  have hdiv : s * c / (1 + x * c) = s * c / (1 + y * c) :=
    sub_right_injective (b := (1 : ℂ)) he
  have hprod := (div_eq_div_iff hx hy).mp hdiv
  have hden := mul_left_cancel₀ (mul_ne_zero hs hc) hprod
  have hxc : y * c = x * c := add_left_cancel hden
  exact (mul_right_cancel₀ hc hxc).symm
  -- END PROOF

end LeanLibrary.QuadraticDisplacement
