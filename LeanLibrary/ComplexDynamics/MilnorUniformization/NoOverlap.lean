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

theorem closure_disjoint {p : ℕ} {H K : Set ℂ} (h : IsComponent p H) (k : IsComponent p K) (hn : H ≠ K) :
    Disjoint (closure H) (closure K) := by
  -- BEGIN PROOF
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := k
  obtain ⟨z, hz⟩ := ha
  obtain ⟨F, hF⟩ := extension hz.pos ⟨z, hz⟩
  obtain ⟨G, hG⟩ := extension hz.pos hb
  exact Set.disjoint_left.mpr fun _ hx hy => hn (same_component hz.pos hF hG ⟨hx, hy⟩)
  -- END PROOF

end LeanLibrary.MilnorUniformization
