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

theorem regular_neighborhood {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F closedDisk)
    (hr : ∀ l ∈ closedDisk, l ≠ 1 → deriv F l ≠ 0)
    (hs : deriv F 1 = 0 → deriv (deriv F) 1 ≠ 0)
    (hi : ∀ᶠ l in 𝓝 (1 : ℂ), l ≠ 1 → deriv F l ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ closedDisk ⊆ U ∧ AnalyticOnNhd ℂ F U ∧ RegularNear F U := by
  -- BEGIN PROOF
  let S := {l : ℂ | AnalyticAt ℂ F l ∧ (l ≠ 1 → deriv F l ≠ 0)}
  have hsub : closedDisk ⊆ interior S := by
    intro l hl
    apply mem_interior_iff_mem_nhds.mpr
    have hne : ∀ᶠ u in 𝓝 l, u ≠ 1 → deriv F u ≠ 0 := by
      by_cases hl' : l = 1
      · exact hl'.symm ▸ hi
      · exact (((ha l hl).deriv.continuousAt).eventually_ne (hr l hl hl')).mono fun _ hu _ => hu
    exact (ha l hl).eventually_analyticAt.and hne
  exact ⟨interior S, isOpen_interior, hsub, fun _ hl => (interior_subset hl).1,
    fun _ hl => (interior_subset hl).2, hs⟩
  -- END PROOF

end LeanLibrary.MilnorUniformization
