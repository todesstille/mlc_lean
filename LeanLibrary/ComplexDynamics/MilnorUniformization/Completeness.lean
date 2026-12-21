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

theorem all_contacts {p q : ℕ} {a b c : ℂ} {F G : ℂ → ℂ}
    (hp : 0 < p) (hlt : p < q) (h : Extends p a F) (g : Extends q b G)
    (hb : b ∈ locus q) (ht : Touch p q a b c) :
    ∃ (k : ℕ) (l : ℂ), 1 < k ∧ q = p*k ∧ IsPrimitiveRoot l k ∧
      Attached p k a l (region q b) ∧ F l = c ∧ G 1 = c ∧
      TangentArcs p q a b c k (arc F l) (arc G 1) := by
  -- BEGIN PROOF
  obtain ⟨hG, l, k, hF, hk, hq, hr, _⟩ := ordered_contact hp hlt h g ht
  subst q
  exact ⟨k, l, hk, rfl, hr, ⟨hr, hk, F, h, b, G, hb, rfl, g, hG.trans hF.symm⟩,
    hF, hG, hF ▸ satellite_tangent hp hk h g hr (hG.trans hF.symm)⟩
  -- END PROOF

end LeanLibrary.MilnorUniformization
