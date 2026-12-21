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

theorem critical_exit {ι : Type} {c : ℂ} {g : ℂ → ℂ} {p : ι → ι → ℂ} {U : ι → Set ℂ}
    {σ : ι → ι} {o i : ι} {n : ℕ} (h : RoomCycle c U σ o n) (hp : Projects c g U p) (hn : i ≠ o) :
    Gate c g (U i) 0 (p i o) := by
  -- BEGIN PROOF
  exact faces_to_gate (hp i o hn) h.first
  -- END PROOF

end LeanLibrary.ProjectionOrbit
