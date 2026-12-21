module

public import LeanLibrary.ComplexDynamics.MilnorUniformization.Period
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Isolated
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Open
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Simple
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Drop
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Parent
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Critical
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Realization
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Completeness
public import LeanLibrary.ComplexDynamics.MilnorUniformization.NoOverlap
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Canonical

public section
noncomputable section

namespace LeanLibrary.MilnorUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency

variable {p q : ℕ} {H K : Set ℂ} {a b c : ℂ} {F G : ℂ → ℂ}

theorem chart_of_extension (hp : 0 < p) (h : Extends p b F) :
    DiskChart p (region p b) F := by
  have hs := root_simple h
  have hi := isolated_critical (h.analytic 1 (by simp [closedDisk])) hs
  refine ⟨h.inside,disk_homeomorphism hp h,circle_homeomorphism hp h,
    regular_neighborhood h.analytic (fun _ hl hn => (regular_except_one h hl hn).1) hs hi,
    ⟨?_,?_⟩,exact_iff hp h⟩
  · intro hn
    obtain ⟨z,hz⟩ := regular_drop h hn
    exact satellite_from_drop h hz
  · exact fun hg hc => no_parent_of_critical hp h hc hg

/-- Uniformization of one closed component, with its canonical multiplier
coordinate and the critical point dichotomy (Milnor, Theorem 6.5). -/
theorem uniformization_closed (h : IsComponent p H) : ∃ F, DiskChart p H F := by
  have hp := positive h
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨f,hf⟩ := extension hp hb
  exact ⟨f,chart_of_extension hp hf⟩

/-- The contact clause of Theorem 6.5, ordered by period. Equal periods
are covered by closure_disjoint. The tangents are nonzero and opposite. -/
theorem contact_of_intersection (h : IsComponent p H) (g : IsComponent q K)
    (hlt : p < q) (hc : c ∈ closure H ∩ closure K) :
    closure H ∩ closure K = {c} ∧
    ∃ (a b : ℂ) (F G : ℂ → ℂ) (k : ℕ) (l : ℂ), H = region p a ∧ K = region q b ∧
      DiskChart p H F ∧ DiskChart q K G ∧ 1 < k ∧ q = p*k ∧ IsPrimitiveRoot l k ∧
      Attached p k a l K ∧ F l = c ∧ G 1 = c ∧
      TangentArcs p q a b c k (arc F l) (arc G 1) := by
  have hp := positive h
  have hq := positive g
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  obtain ⟨f,hf⟩ := extension hp ha
  obtain ⟨u,hu⟩ := extension hq hb
  have ht : Touch p q a b c := hc
  obtain ⟨k,l,hk,he,hr,hat,hx,hy,htan⟩ := all_contacts hp hlt hf hu hb ht
  exact ⟨by rw [intersection_singleton hp hlt hf hu ht, hy],a,b,f,u,k,l,rfl,rfl,
    chart_of_extension hp hf,chart_of_extension hq hu,hk,he,hr,hat,hx,hy,htan⟩

end LeanLibrary.MilnorUniformization
