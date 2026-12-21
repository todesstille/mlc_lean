module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem primitive_exclusion {p q : ℕ} {b c z : ℂ} {G : ℂ → ℂ} (hp : 0 < p)
    (he : minimalPeriod (quadraticMap c) z = p) (hv : value p (c,z) = 1)
    (hq : 0 < q) (g : Extends q b G) (hc : c ∈ frontier (region q b)) :
    q = p := by
  -- BEGIN PROOF
  have hf : (quadraticMap c)^[p] z = z := by rw [← he, iterate_minimalPeriod]
  have hneutral : NeutralReturn p c z := ⟨hp, hf, by rw [hv, norm_one]⟩
  obtain ⟨l, _, hLabel⟩ := relative_label hq g hc hneutral
  rw [he, hv] at hLabel
  rcases hLabel with ⟨hqp, _⟩ | ⟨_, k, hk, _, hroot⟩
  · exact hqp
  · exact (hk.ne' (IsPrimitiveRoot.one_left_iff.mp hroot)).elim
  -- END PROOF

end LeanLibrary.SatelliteAttachment
