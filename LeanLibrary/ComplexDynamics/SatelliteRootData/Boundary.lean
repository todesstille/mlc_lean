module

public import LeanLibrary.ComplexDynamics.SatelliteRootData.Defs

public section

namespace LeanLibrary.SatelliteRootData

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections

theorem child_frontier {n : ℕ} {H : Set ℂ} {r : ℂ} (h : IsHypComponent n H)
    (hr : r ∈ closure H) (ho : r ∈ frontier mandelbrotSet) :
    IsComponent n H ∧ r ∈ frontier H := by
  -- BEGIN PROOF
  have hc := (component_iff (locus_eq n)).mp h
  refine ⟨hc, hr, ?_⟩
  intro hi
  obtain ⟨b, _, rfl⟩ := hc
  exact ho.2 (locus_interior n (connectedComponentIn_subset (locus n) b (interior_subset hi)))
  -- END PROOF

end LeanLibrary.SatelliteRootData
