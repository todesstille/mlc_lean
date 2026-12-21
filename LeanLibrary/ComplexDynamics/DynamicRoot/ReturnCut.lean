module

public import LeanLibrary.ComplexDynamics.DynamicRoot.Defs

public section

namespace LeanLibrary.DynamicRoot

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
open LeanLibrary.ProjectionOrbit

theorem exiting_point {ι : Type} {c : ℂ} {g : ℂ → ℂ} {p : ι → ι → ℂ} {U : ι → Set ℂ}
    {σ : ι → ι} {o : ι} {n : ℕ} (h : RoomCycle c U σ o n) (hp : Projects c g U p)
    (hne : σ o ≠ o) : p (σ o) o ∈ exitsAt p (σ o) ∧ Gate c g (U (σ o)) 0 (p (σ o) o) := by
  -- BEGIN PROOF
  exact ⟨⟨o, hne, rfl⟩, critical_exit h hp hne⟩
  -- END PROOF

end LeanLibrary.DynamicRoot
