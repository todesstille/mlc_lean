module

public import LeanLibrary.ComplexDynamics.MilnorUniformization.Defs

public section

namespace LeanLibrary.MilnorUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency

theorem isolated_critical {F : ℂ → ℂ} (ha : AnalyticAt ℂ F 1)
    (hs : deriv F 1 = 0 → deriv (deriv F) 1 ≠ 0) :
    ∀ᶠ l in 𝓝 (1 : ℂ), l ≠ 1 → deriv F l ≠ 0 := by
  -- BEGIN PROOF
  have hpunctured : ∀ᶠ l in 𝓝[≠] (1 : ℂ), deriv F l ≠ 0 := by
    refine ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun hzero ↦ ?_)
    have he : deriv F =ᶠ[𝓝 (1 : ℂ)] (fun _ ↦ 0) := hzero
    exact hs he.eq_of_nhds (by simpa only [deriv_const] using he.deriv_eq)
  exact eventually_nhdsWithin_iff.mp hpunctured
  -- END PROOF

end LeanLibrary.MilnorUniformization
