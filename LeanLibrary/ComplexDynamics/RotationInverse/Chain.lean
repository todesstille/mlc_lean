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

theorem inverse_product {b g : ℂ → ℂ} {r : ℝ}
    (hi : RightInvOn g b (ball 0 (targetR r))) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (targetR r))
    (hb : AnalyticAt ℂ b (g z)) (hg : AnalyticAt ℂ g z) :
    deriv b (g z) * deriv g z = 1 := by
  -- BEGIN PROOF
  have hn : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) (targetR r) := isOpen_ball.mem_nhds hz
  have he : b ∘ g =ᶠ[𝓝 z] id := hn.mono (fun _ hw => hi hw)
  have hc := hb.differentiableAt.hasDerivAt.comp z hg.differentiableAt.hasDerivAt
  exact (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id' z)
  -- END PROOF

end LeanLibrary.RotationInverse
