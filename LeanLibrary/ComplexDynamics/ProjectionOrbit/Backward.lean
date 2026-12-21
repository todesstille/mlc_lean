module

public import LeanLibrary.ComplexDynamics.ProjectionOrbit.Defs

public section

namespace LeanLibrary.ProjectionOrbit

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

theorem leaf_backward {ι : Type} {p : ι → ι → ℂ} {c : ℂ} {i j : ι}
    (hm : MapsTo (quadraticMap c) (exitsAt p i) (exitsAt p j))
    (hi : InjOn (quadraticMap c) (exitsAt p i)) (hl : IsLeafAt p j) : IsLeafAt p i := by
  -- BEGIN PROOF
  intro k l hk hl'
  have hk' : p i k ∈ exitsAt p i := ⟨k, hk, rfl⟩
  have hl'' : p i l ∈ exitsAt p i := ⟨l, hl', rfl⟩
  obtain ⟨r, hr, he₁⟩ := hm hk'
  obtain ⟨s, hs, he₂⟩ := hm hl''
  exact hi hk' hl'' (he₁.trans ((hl r s hr hs).trans he₂.symm))
  -- END PROOF

end LeanLibrary.ProjectionOrbit
