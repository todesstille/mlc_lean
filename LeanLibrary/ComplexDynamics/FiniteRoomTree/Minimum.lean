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

theorem minimal_branch {ι : Type} [Fintype ι] [Nontrivial ι] (p : ι → ι → ℂ) :
    ∃ i j, i ≠ j ∧ ∀ l m, l ≠ m → (branchSet p i j).card ≤ (branchSet p l m).card := by
  -- BEGIN PROOF
  classical
  let pairs := (Finset.univ : Finset (ι × ι)).filter (fun a => a.1 ≠ a.2)
  have mem_pairs (a : ι × ι) : a ∈ pairs ↔ a.1 ≠ a.2 := by
    simp [pairs]
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨a, ha, hmin⟩ :=
    pairs.exists_min_image (fun b => (branchSet p b.1 b.2).card)
      ⟨(i, j), (mem_pairs (i, j)).mpr hij⟩
  exact ⟨a.1, a.2, (mem_pairs a).mp ha,
    fun l m hlm => hmin (l, m) ((mem_pairs (l, m)).mpr hlm)⟩
  -- END PROOF

end LeanLibrary.FiniteRoomTree
