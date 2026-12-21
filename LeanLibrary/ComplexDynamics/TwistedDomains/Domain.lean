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

theorem twist_domain {h φ : ℂ → ℂ} {l : ℂ} {b : ℝ} (r : Represents h φ)
    (hm : MapsTo (fun z : ℂ => l*z) (ball 0 b) (ball 0 (2/9))) :
    ball 0 b ⊆ twistedDomain φ l := by
  -- BEGIN PROOF
  intro z hz
  exact (chart_control r (ball_subset_ball (by norm_num : (2 : ℝ) / 9 ≤ 1 / 2) (hm hz))).1
  -- END PROOF

end LeanLibrary.TwistedDomains
