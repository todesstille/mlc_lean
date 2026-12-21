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

theorem critical_phase {ι : Type} {σ : ι → ι} {o : ι} {n : ℕ} (hn : 1 < n) (hp : σ^[n] o = o)
    (hd : ∀ k : ℕ, 0 < k → k < n → σ^[k] o ≠ o) :
    σ o ≠ o ∧ σ^[n-1] (σ o) = o := by
  -- BEGIN PROOF
  refine ⟨?_, ?_⟩
  · simpa only [Function.iterate_one] using hd 1 Nat.zero_lt_one hn
  · have hs : (n - 1).succ = n := Nat.sub_add_cancel (Nat.le_of_lt hn)
    rw [← Function.iterate_succ_apply, hs]
    exact hp
  -- END PROOF

end LeanLibrary.DynamicRoot
