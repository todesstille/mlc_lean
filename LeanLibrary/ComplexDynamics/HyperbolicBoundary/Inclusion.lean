module

public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Defs

public section

namespace LeanLibrary.HyperbolicBoundary

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods

theorem contacts_boundary {p : ℕ} {H : Set ℂ} (h : IsComponent p H) :
    contacts p H ⊆ frontier H ∩ frontier mandelbrotSet := by
  -- BEGIN PROOF
  obtain ⟨a, _, rfl⟩ := h
  intro c hc
  obtain ⟨hca, q, hpq, K, hK, hcK⟩ := hc
  obtain ⟨b, _, rfl⟩ := hK
  have ht : Touch p q a b c := ⟨hca, hcK⟩
  exact ⟨(distinct_edges ht (fun h => hpq.ne h.1)).1, contact_on_frontier hpq.ne ht⟩
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
