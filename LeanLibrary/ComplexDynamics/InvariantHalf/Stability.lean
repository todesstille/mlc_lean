module

public import LeanLibrary.ComplexDynamics.InvariantHalf.Defs

public section

namespace LeanLibrary.InvariantHalf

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

theorem interval_forward {S : Set ℂ} {n : ℕ} {u v : ℂ} (hr : OrderReturn S u n)
    (hm : MapsTo (squareIter n) S S) (hu : ‖u‖ = 1) (hn : ∀ z ∈ S, ‖z‖ = 1)
    (hv : v ∈ S) (he : squareIter n v = v) :
    MapsTo (squareIter n) (halfInterval S u v) (halfInterval S u v) := by
  -- BEGIN PROOF
  rintro w ⟨hw, hh⟩
  refine ⟨hm hw, ?_⟩
  by_cases hp : position u w = position u v
  · have hwv := position_injective hu (hn w hw) (hn v hv) hp
    change withinHalf (position u (squareIter n w)) (position u v)
    simpa only [hwv, he] using hh
  · rcases hh with ⟨hle, hhalf⟩ | ⟨hhalf, hle⟩
    · have hlt := lt_of_le_of_ne hle hp
      have hf := hr w hw v hv (Or.inl ⟨hlt.trans hhalf, hhalf⟩) hlt
      rw [he] at hf
      exact Or.inl ⟨hf.le, hhalf⟩
    · have hlt := lt_of_le_of_ne hle (Ne.symm hp)
      have hf := hr v hv w hw (Or.inr ⟨hhalf, hhalf.trans hlt⟩) hlt
      rw [he] at hf
      exact Or.inr ⟨hhalf, hf.le⟩
  -- END PROOF

end LeanLibrary.InvariantHalf
