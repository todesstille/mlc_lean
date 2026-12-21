module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem unique_boundary_set {p : ℕ} {c : ℂ} {S T : Set ℂ} (hp : 0 < p)
    (h : AtBoundary p c S) (k : AtBoundary p c T) : S = T := by
  -- BEGIN PROOF
  obtain ⟨a, ha, rfl, hfa⟩ := h
  obtain ⟨b, hb, rfl, hfb⟩ := k
  obtain ⟨F, hF⟩ := extension hp ha
  obtain ⟨G, hG⟩ := extension hp hb
  exact same_component hp hF hG ⟨hfa.1, hfb.1⟩
  -- END PROOF

end LeanLibrary.SatelliteAttachment
