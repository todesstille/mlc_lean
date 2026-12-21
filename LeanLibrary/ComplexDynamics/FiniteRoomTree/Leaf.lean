module

public import LeanLibrary.ComplexDynamics.FiniteRoomTree.Defs

public section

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

theorem leaf_of_min {ι : Type} [Fintype ι] {p : ι → ι → ℂ} {i j : ι} (hij : i ≠ j)
    (hm : ∀ l m, l ≠ m → (branchSet p i j).card ≤ (branchSet p l m).card)
    (hd : ∀ k, j ≠ k → p j i ≠ p j k → (branchSet p j k).card < (branchSet p i j).card) :
    IsLeafAt p j := by
  -- BEGIN PROOF
  have he (k : ι) (hk : j ≠ k) : p j i = p j k := by
    by_contra hn
    exact (not_lt_of_ge (hm j k hk)) (hd k hk hn)
  intro l k hl hk
  exact (he l hl).symm.trans (he k hk)
  -- END PROOF

end LeanLibrary.FiniteRoomTree
