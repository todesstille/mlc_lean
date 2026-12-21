module

public import LeanLibrary.ComplexDynamics.InteriorPeriods.Defs

public section

namespace LeanLibrary.InteriorPeriods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem continue_return {p : ℕ} {U : Set ℂ} {g : ℂ → ℂ} {a : ℂ} (hu : IsPreconnected U)
    (ha : a ∈ U) (hg : AnalyticOnNhd ℂ g U)
    (hf : AnalyticOnNhd ℂ (fun c => (quadraticMap c)^[p] (g c)) U)
    (he : ∀ᶠ c in 𝓝 a, minimalPeriod (quadraticMap c) (g c) = p) :
    ReturnsOn p g U := by
  -- BEGIN PROOF
  have heq : (fun c => (quadraticMap c)^[p] (g c)) =ᶠ[𝓝 a] g := by
    filter_upwards [he] with c hc
    change (quadraticMap c)^[p] (g c) = g c
    rw [← hc]
    exact Function.iterate_minimalPeriod
  exact fun _ hc => hf.eqOn_of_preconnected_of_eventuallyEq hg hu ha heq hc
  -- END PROOF

end LeanLibrary.InteriorPeriods
