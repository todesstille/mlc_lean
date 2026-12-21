module

public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Defs

public section

namespace LeanLibrary.HighSeriesLimit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability

theorem high_unique {c : ℂ} {f g : ℂ → ℂ} (h : HighSeries c f) (k : HighSeries c g) : EqOn f g unitBall := by
  -- BEGIN PROOF
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, z ∈ seedDisk := ball_mem_nhds _ (by norm_num)
  exact h.analytic.eqOn_of_preconnected_of_eventuallyEq k.analytic
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one)
    (hnear.mono (seed_uniqueness h k))
  -- END PROOF

end LeanLibrary.HighSeriesLimit
