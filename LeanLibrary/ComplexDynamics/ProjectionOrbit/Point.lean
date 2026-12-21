module

public import LeanLibrary.ComplexDynamics.ProjectionOrbit.Defs

public section

namespace LeanLibrary.ProjectionOrbit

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
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide
open LeanLibrary.TransportProjection

theorem exit_boundary {ι : Type} {c x : ℂ} {g : ℂ → ℂ} {p : ι → ι → ℂ} {U : ι → Set ℂ}
    {i : ι} (hp : Projects c g U p) (hx : x ∈ exitsAt p i) :
    x ∈ frontier (U i) ∧ ∃ u v, Cut c g x u v := by
  -- BEGIN PROOF
  obtain ⟨j, hij, rfl⟩ := hx
  obtain ⟨hb, u, v, hc, _, _⟩ := hp i j hij
  exact ⟨hb, u, v, hc⟩
  -- END PROOF

end LeanLibrary.ProjectionOrbit
