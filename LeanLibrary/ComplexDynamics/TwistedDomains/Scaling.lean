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

theorem scale_ball {l : ℂ} {B r : ℝ} (hb : 0 < B) (hl : ‖l‖ ≤ B) :
    MapsTo (fun z : ℂ => l*z) (ball 0 (r/B)) (ball 0 r) := by
  -- BEGIN PROOF
  intro z hz
  have hlt := (lt_div_iff₀ hb).mp (mem_ball_zero_iff.mp hz)
  apply mem_ball_zero_iff.mpr
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hl (norm_nonneg z)).trans_lt (by rwa [mul_comm])
  -- END PROOF

end LeanLibrary.TwistedDomains
