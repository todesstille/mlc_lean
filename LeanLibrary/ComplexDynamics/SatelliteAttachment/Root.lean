module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem rooted_boundary {p : ℕ} {c : ℂ} {S : Set ℂ} (h : Rooted p c S) : AtBoundary p c S := by
  -- BEGIN PROOF
  obtain ⟨b, G, hb, rfl, hg, hc⟩ := h
  refine ⟨b, hb, rfl, ?_⟩
  rw [← hg.circle]
  exact ⟨1, by simp [mem_sphere, dist_zero_right], hc⟩
  -- END PROOF

end LeanLibrary.SatelliteAttachment
