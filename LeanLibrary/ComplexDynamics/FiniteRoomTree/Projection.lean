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

theorem choose_projections {ι : Type} {c : ℂ} {g : ℂ → ℂ} {U : ι → Set ℂ}
    (h : RayModel c g) (f : RoomFamily c U) : ∃ p, Projects c g U p := by
  -- BEGIN PROOF
  classical
  have he (i j : ι) : ∃ x, i ≠ j → Faces c g (U i) (U j) x := by
    by_cases hne : i ≠ j
    · obtain ⟨x, hx⟩ := projection_exists h (f.room i) (f.room j) (f.separate i j hne)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (hne h').elim⟩
  choose p hp using he
  exact ⟨p, hp⟩
  -- END PROOF

end LeanLibrary.FiniteRoomTree
