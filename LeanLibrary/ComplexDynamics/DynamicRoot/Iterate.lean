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

theorem indexed_iterate {ι : Type} {σ : ι → ι} {F : ℂ → ℂ} {S : ι → Set ℂ}
    (hf : ∀ i, MapsTo F (S i) (S (σ i))) (i : ι) (k : ℕ) :
    MapsTo (F^[k]) (S i) (S (σ^[k] i)) := by
  -- BEGIN PROOF
  intro z hz
  induction k with
  | zero => simpa only [Function.iterate_zero, id_eq] using hz
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact hf _ ih
  -- END PROOF

end LeanLibrary.DynamicRoot
