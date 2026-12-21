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

theorem faces_to_gate {g : ℂ → ℂ} {c x b : ℂ} {U V : Set ℂ} (h : Faces c g U V x)
    (hb : b ∈ V) : Gate c g U b x := by
  -- BEGIN PROOF
  obtain ⟨hx, u, v, hc, hU, hV⟩ := h
  exact ⟨hx, u, v, hc, hU, hV hb⟩
  -- END PROOF

end LeanLibrary.RoomProjection
