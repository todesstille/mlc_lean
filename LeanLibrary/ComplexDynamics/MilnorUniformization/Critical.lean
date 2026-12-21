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

theorem no_parent_of_critical {p : ℕ} {b : ℂ} {F : ℂ → ℂ}
    (hp : 0 < p) (h : Extends p b F) (hc : deriv F 1 = 0) :
    ¬ IsSatellite p (region p b) := by
  -- BEGIN PROOF
  rintro ⟨q, S, hlt, ⟨a, ha, rfl⟩, ⟨c, hca, hcb⟩⟩
  have hq : 0 < q := by
    obtain ⟨w, hw⟩ := ha
    exact hw.pos
  obtain ⟨G, hG⟩ := extension hq ha
  have htouch : Touch q p a b c := ⟨hca, hcb⟩
  have heq := (ordered_contact hq hlt hG h htouch).1
  have hedge := (distinct_edges htouch (fun hh => hlt.ne hh.1)).1
  rw [← heq] at hedge
  obtain ⟨z, hlanding, hcases⟩ := root_alternative h
  rcases hcases with ⟨hperiod, _, _⟩ | ⟨_, hne⟩
  · exact hlt.ne (primitive_exclusion hp hperiod hlanding.mult hq hG hedge)
  · exact hne hc
  -- END PROOF

end LeanLibrary.MilnorUniformization
