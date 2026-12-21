module

public import LeanLibrary.ComplexDynamics.FiniteRoomTree.Minimum
public import LeanLibrary.ComplexDynamics.FiniteRoomTree.Smaller
public import LeanLibrary.ComplexDynamics.FiniteRoomTree.Leaf
public import LeanLibrary.ComplexDynamics.FiniteRoomTree.Projection
public import LeanLibrary.ComplexDynamics.FiniteRoomTree.Fork

public section
noncomputable section

namespace LeanLibrary.FiniteRoomTree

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

theorem projected_leaf {ι : Type} [Fintype ι] [Nontrivial ι] {p : ι → ι → ℂ}
    (h : ForkRule p) : ∃ j, IsLeafAt p j := by
  obtain ⟨i,j,hij,hm⟩ := minimal_branch p
  exact ⟨j,leaf_of_min hij hm (fun _ hjk hne => branch_smaller h hij hjk hne)⟩

theorem room_leaf {ι : Type} [Fintype ι] [Nontrivial ι] {U : ι → Set ℂ}
    {c : ℂ} {g : ℂ → ℂ} (h : RayModel c g) (f : RoomFamily c U) :
    ∃ p, Projects c g U p ∧ ∃ j, IsLeafAt p j := by
  obtain ⟨p,hp⟩ := choose_projections h f
  exact ⟨p,hp,projected_leaf (family_fork f hp)⟩

end LeanLibrary.FiniteRoomTree
