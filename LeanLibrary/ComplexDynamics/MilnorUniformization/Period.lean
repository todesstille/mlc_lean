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

theorem positive {p : ℕ} {H : Set ℂ} (h : IsComponent p H) : 0 < p := by
  -- BEGIN PROOF
  obtain ⟨b, ⟨z, hz⟩, _⟩ := h
  exact hz.pos
  -- END PROOF

end LeanLibrary.MilnorUniformization
