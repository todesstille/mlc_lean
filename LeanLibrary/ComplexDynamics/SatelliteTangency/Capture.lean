module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Defs

public section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem capture_unfolding {p : ℕ} {c z l : ℂ} {F m : ℂ → ℂ} (hf : Branch p c z l F)
    (h0 : m 0 = l) (hu : Unfolds p c z m) :
    ∀ᶠ t in 𝓝 (0 : ℂ), F (m t) = c + t := by
  -- BEGIN PROOF
  let A : Set (ℂ × ℂ) := {w | w.1 ≠ c →
    minimalPeriod (quadraticMap w.1) w.2 = p → F (value p w) = w.1}
  have hA : A ∈ 𝓝 (c, z) := hf.captures
  rw [nhds_prod_eq] at hA
  obtain ⟨U, hU, V, hV, hrect⟩ := Filter.mem_prod_iff.mp hA
  have hcont : Continuous (fun t : ℂ => c + t) := continuous_const.add continuous_id
  have htend : Tendsto (fun t : ℂ => c + t) (𝓝 0) (𝓝 c) := by
    simpa only [add_zero] using hcont.tendsto 0
  have hU' : ∀ᶠ t : ℂ in 𝓝 0, c + t ∈ U :=
    htend.eventually (show ∀ᶠ v in 𝓝 c, v ∈ U from hU)
  filter_upwards [hU', eventually_nhdsWithin_iff.mp (hu V hV)]
    with t htU htV
  by_cases ht : t = 0
  · rw [ht, h0, hf.base, add_zero]
  · obtain ⟨y, hy, hperiod, hvalue⟩ := htV ht
    have hne : c + t ≠ c := fun he => ht (add_left_cancel (he.trans (add_zero c).symm))
    have hcap : (c + t, y) ∈ A := hrect ⟨htU, hy⟩
    rw [← hvalue]
    exact hcap hne hperiod
  -- END PROOF

end LeanLibrary.SatelliteTangency
