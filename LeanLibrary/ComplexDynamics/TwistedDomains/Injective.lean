module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Defs

public section

namespace LeanLibrary.TwistedDomains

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

theorem twist_injective {h : ℂ → ℂ} {l : ℂ} {r b : ℝ} (hl : l ≠ 0) (hi : InjOn h (ball 0 r))
    (hm : MapsTo (fun z : ℂ => l*z) (ball 0 b) (ball 0 r)) :
    InjOn (twist h l) (ball 0 b) := by
  -- BEGIN PROOF
  intro z hz w hw he
  exact mul_left_cancel₀ hl (hi (hm hz) (hm hw) he)
  -- END PROOF

end LeanLibrary.TwistedDomains
