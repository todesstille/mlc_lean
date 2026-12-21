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

theorem family_fork {ι : Type} {p : ι → ι → ℂ} {U : ι → Set ℂ} {c : ℂ} {g : ℂ → ℂ}
    (f : RoomFamily c U) (hp : Projects c g U p) : ForkRule p := by
  -- BEGIN PROOF
  intro i j k hij hik hjk hn
  exact projection_tree (f.room i) (f.room j) (f.room k)
    (hp i j hij) (hp i k hik) hn (hp j i hij.symm) (hp j k hjk)
  -- END PROOF

end LeanLibrary.FiniteRoomTree
