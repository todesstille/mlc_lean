module

public import LeanLibrary.ComplexDynamics.RoomProjection.Result

@[expose] public section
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

def ForkRule {ι : Type} (p : ι → ι → ℂ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → p i j ≠ p i k → p j i = p j k

open Classical in
def branchSet {ι : Type} [Fintype ι] (p : ι → ι → ℂ) (i j : ι) : Finset ι :=
  Finset.univ.filter (fun k => i ≠ k ∧ p i j = p i k)

def IsLeafAt {ι : Type} (p : ι → ι → ℂ) (j : ι) : Prop :=
  ∀ i k, j ≠ i → j ≠ k → p j i = p j k

structure RoomFamily {ι : Type} (c : ℂ) (U : ι → Set ℂ) : Prop where
  room : ∀ i, Room c (U i)
  separate : ∀ i j, i ≠ j → Disjoint (U i) (U j)

def Projects {ι : Type} (c : ℂ) (g : ℂ → ℂ) (U : ι → Set ℂ) (p : ι → ι → ℂ) : Prop :=
  ∀ i j, i ≠ j → Faces c g (U i) (U j) (p i j)

end LeanLibrary.FiniteRoomTree
