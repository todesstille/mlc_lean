module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem satellite_exclusion {p q k : ℕ} {a c z : ℂ} {F : ℂ → ℂ}
    (hp : 0 < p) (hk : 1 < k) (he : minimalPeriod (quadraticMap c) z = p)
    (hr : IsPrimitiveRoot (value p (c,z)) k) (hu : ‖value p (c,z)‖ = 1)
    (hq : 0 < q) (h : Extends q a F) (hc : c ∈ frontier (region q a)) :
    (q = p ∧ F (value p (c,z)) = c) ∨ (q = p*k ∧ F 1 = c) := by
  -- BEGIN PROOF
  have hfix : (quadraticMap c)^[p] z = z := by
    rw [← he]
    exact Function.iterate_minimalPeriod
  obtain ⟨l, hl, hlabel⟩ := relative_label hq h hc (show NeutralReturn p c z from ⟨hp, hfix, hu⟩)
  rw [he] at hlabel
  rcases hlabel with ⟨hqp, hval⟩ | ⟨hl1, j, _, hqj, hj⟩
  · exact Or.inl ⟨hqp, hval ▸ hl⟩
  · have hjk : j = k := hj.unique hr
    exact Or.inr ⟨hjk ▸ hqj, hl1 ▸ hl⟩
  -- END PROOF

end LeanLibrary.SatelliteAttachment
