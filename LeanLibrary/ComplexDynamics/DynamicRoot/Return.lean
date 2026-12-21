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

theorem return_exit {ι : Type} {σ : ι → ι} {F : ℂ → ℂ} {S : ι → Set ℂ} {i : ι} {n : ℕ}
    (he : σ^[n] i = i) (hs : (S i).Subsingleton)
    (hm : MapsTo (F^[n]) (S i) (S (σ^[n] i))) {x : ℂ} (hx : x ∈ S i) :
    F^[n] x = x := by
  -- BEGIN PROOF
  have hy := hm hx
  rw [he] at hy
  exact hs hy hx
  -- END PROOF

end LeanLibrary.DynamicRoot
