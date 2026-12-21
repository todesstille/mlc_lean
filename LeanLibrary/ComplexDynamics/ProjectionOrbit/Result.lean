module

public import LeanLibrary.ComplexDynamics.ProjectionOrbit.Point
public import LeanLibrary.ComplexDynamics.ProjectionOrbit.Identification
public import LeanLibrary.ComplexDynamics.ProjectionOrbit.Gate
public import LeanLibrary.ComplexDynamics.ProjectionOrbit.Through
public import LeanLibrary.ComplexDynamics.ProjectionOrbit.Backward
public import LeanLibrary.ComplexDynamics.ProjectionOrbit.One

public section
noncomputable section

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

variable {ι : Type} {c : ℂ} {g : ℂ → ℂ} {p : ι → ι → ℂ} {U : ι → Set ℂ}
    {σ : ι → ι} {o i : ι} {n : ℕ}

theorem exits_forward (h : RoomCycle c U σ o n) (hp : Projects c g U p) (i : ι) :
    MapsTo (quadraticMap c) (exitsAt p i) (exitsAt p (σ i)) := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨k,hk,hf⟩ := image_exit h hp hj (critical_exit h hp)
  exact exit_of_face h.toRoomFamily hp hk hf

theorem leaf_before (h : RoomCycle c U σ o n) (hp : Projects c g U p) (hi : i ≠ o)
    (hl : IsLeafAt p (σ i)) : IsLeafAt p i := by
  apply leaf_backward (exits_forward h hp i) _ hl
  exact (univalent_room (critical_exit h hp hi)).mono
    (fun _ hx => frontier_subset_closure (exit_boundary hp hx).1)

end LeanLibrary.ProjectionOrbit
