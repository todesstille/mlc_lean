module

public import LeanLibrary.ComplexDynamics.BranchImages.Defs

public section

namespace LeanLibrary.BranchImages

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
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap

theorem derivative_constant {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (h : ProperToDisk U f) (hz : z ∈ U)
    (hd : ∀ᶠ w in 𝓝 z, deriv f w = 0) : ∀ᶠ w in 𝓝 z, f w = f z := by
  -- BEGIN PROOF
  have hn : U ∩ {w | deriv f w = 0} ∈ 𝓝 z := inter_mem (h.domain.mem_nhds hz) hd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have ha := h.analytic.differentiableOn.mono (hball.trans inter_subset_left)
  have he : (ball z r).EqOn (deriv f) 0 := fun _ hw => (hball hw).2
  have hb : ∀ᶠ w in 𝓝 z, w ∈ ball z r := ball_mem_nhds z hr
  exact hb.mono fun _ hw => isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball z r).isPreconnected ha he hw (mem_ball_self hr)
  -- END PROOF

end LeanLibrary.BranchImages
