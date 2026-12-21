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

theorem branch_smaller {ι : Type} [Fintype ι] {p : ι → ι → ℂ} {i j k : ι}
    (h : ForkRule p) (hij : i ≠ j) (hjk : j ≠ k) (hne : p j i ≠ p j k) :
    (branchSet p j k).card < (branchSet p i j).card := by
  -- BEGIN PROOF
  have hmem (a b l : ι) : l ∈ branchSet p a b ↔ a ≠ l ∧ p a b = p a l := by
    classical
    simp [branchSet]
  have hsub : branchSet p j k ⊆ branchSet p i j := by
    intro l hl
    obtain ⟨hjl, he⟩ := (hmem j k l).mp hl
    have hil : i ≠ l := by
      intro hEq
      subst l
      exact hne he.symm
    refine (hmem i j l).mpr ⟨hil, ?_⟩
    by_contra hn
    exact hne ((h i j l hij hil hjl hn).trans he.symm)
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨j, (hmem i j j).mpr ⟨hij, rfl⟩, fun hj => ((hmem j k j).mp hj).1 rfl⟩)
  -- END PROOF

end LeanLibrary.FiniteRoomTree
