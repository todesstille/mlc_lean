module

public import LeanLibrary.ComplexDynamics.CutNesting.Defs

public section

namespace LeanLibrary.CutNesting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets

theorem cut_geometry {g : ℂ → ℂ} {c x u v : ℂ} (h : Cut c g x u v) :
    IsConnected (closure (raySector g x u v)) ∧ x ∈ closure (raySector g x u v) ∧
    frontier (raySector g x u v) = (offPair g u v x)ᶜ ∧
    closure (raySector g x u v) = (raySector g x v u)ᶜ := by
  -- BEGIN PROOF
  obtain ⟨d, hd⟩ := cut_width h
  obtain ⟨hc, hf⟩ := sector_domain h.pair hd
  refine ⟨hc.closure, frontier_subset_closure ?_, hf, sector_closed_side h.pair hd⟩
  rw [hf, trace_pair h.pair]
  exact mem_insert _ _
  -- END PROOF

end LeanLibrary.CutNesting
