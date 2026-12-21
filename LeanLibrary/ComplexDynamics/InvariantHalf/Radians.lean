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

theorem ordered_radians {u : ℂ} {n : ℕ} {S A : Set ℂ} (h : OrderReturn S u n) (hi : A ⊆ S)
    (hh : ∀ a ∈ A, ∀ b ∈ A, oneHalf (position u a) (position u b)) :
    ∀ a ∈ A, ∀ b ∈ A, 2*Real.pi*position u a < 2*Real.pi*position u b →
      2*Real.pi*position u (squareIter n a) < 2*Real.pi*position u (squareIter n b) := by
  -- BEGIN PROOF
  intro a ha b hb hab
  have hp : 0 < 2 * Real.pi := by positivity
  exact (mul_lt_mul_iff_right₀ hp).mpr
    (h a (hi ha) b (hi hb) (hh a ha b hb) ((mul_lt_mul_iff_right₀ hp).mp hab))
  -- END PROOF

end LeanLibrary.InvariantHalf
