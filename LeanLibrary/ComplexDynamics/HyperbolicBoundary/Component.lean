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

theorem component_inside {p : ℕ} {a : ℂ} (ha : a ∈ locus p)
    (hb : frontier (region p a) ⊆ frontier mandelbrotSet) :
    region p a = connectedComponentIn (interior mandelbrotSet) a := by
  -- BEGIN PROOF
  have hs : locus p ⊆ interior mandelbrotSet := locus_interior p
  have hopen : IsOpen (region p a) := (locus_open p).connectedComponentIn
  refine subset_antisymm (connectedComponentIn_mono a hs) ?_
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨a, mem_connectedComponentIn (hs ha), mem_connectedComponentIn ha⟩ ?_
  intro x hx
  by_contra hn
  have hfront : x ∈ frontier (region p a) := ⟨hx.1, fun hi ↦ hn (interior_subset hi)⟩
  exact (hb hfront).2 (connectedComponentIn_subset (interior mandelbrotSet) a hx.2)
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
