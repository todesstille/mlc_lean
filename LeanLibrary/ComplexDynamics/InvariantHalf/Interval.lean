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

theorem within_one_half {S : Set ℂ} {u v : ℂ} :
    ∀ a ∈ halfInterval S u v, ∀ b ∈ halfInterval S u v, oneHalf (position u a) (position u b) := by
  -- BEGIN PROOF
  intro a ha b hb
  rcases ha.2 with ⟨ha', h⟩ | ⟨h, ha'⟩
  · rcases hb.2 with ⟨hb', _⟩ | ⟨hb', _⟩
    · exact Or.inl ⟨ha'.trans_lt h, hb'.trans_lt h⟩
    · exact (not_lt_of_ge h.le hb').elim
  · rcases hb.2 with ⟨_, hb'⟩ | ⟨_, hb'⟩
    · exact (not_lt_of_ge hb'.le h).elim
    · exact Or.inr ⟨h.trans_le ha', h.trans_le hb'⟩
  -- END PROOF

end LeanLibrary.InvariantHalf
