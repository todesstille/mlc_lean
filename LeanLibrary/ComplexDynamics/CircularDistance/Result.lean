module

public import LeanLibrary.ComplexDynamics.CircularDistance.Select
public import LeanLibrary.ComplexDynamics.CircularDistance.Unique
public import LeanLibrary.ComplexDynamics.CircularDistance.Forward
public import LeanLibrary.ComplexDynamics.CircularDistance.Square
public import LeanLibrary.ComplexDynamics.CircularDistance.Angle
public import LeanLibrary.ComplexDynamics.CircularDistance.Injective

public section
noncomputable section

namespace LeanLibrary.CircularDistance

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
open LeanLibrary.ExternalEscape

variable {u v w : ℂ} {a b d : ℝ}

theorem position_of_ratio (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : d ∈ Ico 0 1) (he : direction d = v/u) : position u v = d :=
  position_unique (position_spec hu hv).1 hd ((position_spec hu hv).2.trans he.symm)

theorem position_lifts (hl : |a-b| < 1) :
    position (direction a) (direction b) = if a ≤ b then b-a else b-a+1 :=
  lift_position hl (fun _ hd he => position_of_ratio (direction_norm _) (direction_norm _) hd he)

theorem position_injective (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (he : position u v = position u w) : v = w :=
  position_recovers hu (position_spec hu hv).2 (position_spec hu hw).2 he

theorem position_power (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    angularStep (2^n) (2*Real.pi*position u v)
      (2*Real.pi*position (squareIter n u) (squareIter n v)) :=
  position_step hu hv (position_spec hu hv).2
    (position_spec (power_direction_norm hu n) (power_direction_norm hv n)).2

end LeanLibrary.CircularDistance
