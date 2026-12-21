module

public import LeanLibrary.ComplexDynamics.FiniteAngularArc.Defs

public section

namespace LeanLibrary.FiniteAngularArc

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
open LeanLibrary.DynamicRoot
open LeanLibrary.ExteriorSector LeanLibrary.SectorCoordinates LeanLibrary.OutsideGap
open LeanLibrary.RayAccumulation LeanLibrary.RayExceptions LeanLibrary.MonotoneExpansion LeanLibrary.OrderedReturn
open LeanLibrary.CircularDistance
open LeanLibrary.ShortAngularOrder
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.AccessInterval
open LeanLibrary.RoomAngles
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections
open LeanLibrary.RoomReturnOrder
open LeanLibrary.InvariantHalf
open LeanLibrary.TrappedReturn
open LeanLibrary.CriticalSymmetry
open LeanLibrary.BoundaryHalves
open LeanLibrary.BoundaryArcGap

theorem arc_from_interval {g : ℂ → ℂ} {U F : Set ℂ} {u v : ℂ} {S : Set ℝ} {a b r : ℝ}
    (hs : IsConnected S) (hi : S ⊆ Ioo a b) (hm : r ∈ closure S) (hd : Disjoint (direction '' S) F)
    (hr : direction r = u) (ht : ∀ t ∈ Ioo a b, withinHalf (position u (direction t)) (position u v))
    (hf : halfInterval (roomAngles g U) u v ⊆ F) : angularGapAt g U u := by
  -- BEGIN PROOF
  have hc : Continuous direction := by
    unfold direction
    fun_prop
  refine ⟨direction '' S, hs.image direction hc.continuousOn, ?_, ?_, Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    exact (circle_properties.2 _).mpr (direction_norm t)
  · rw [← hr]
    exact hc.continuousWithinAt.mem_closure_image hm
  · rintro _ ⟨t, htS, rfl⟩ htU
    exact Set.disjoint_left.mp hd (mem_image_of_mem direction htS)
      (hf ⟨htU, ht t (hi htS)⟩)
  -- END PROOF

end LeanLibrary.FiniteAngularArc
