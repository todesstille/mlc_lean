module

public import LeanLibrary.ComplexDynamics.RoomProjection.Defs

public section

namespace LeanLibrary.RoomProjection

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
open LeanLibrary.CutNesting

theorem outside_room {c : ℂ} {U V : Set ℂ} (hu : Room c U) (hv : Room c V) (hd : Disjoint U V) :
    ∀ z ∈ V, z ∉ closure U := by
  -- BEGIN PROOF
  have hsub : U ⊆ Vᶜ := fun _ hU hV => Set.disjoint_left.mp hd hU hV
  intro z hz hcl
  exact closure_minimal hsub hv.opened.isClosed_compl hcl hz
  -- END PROOF

end LeanLibrary.RoomProjection
