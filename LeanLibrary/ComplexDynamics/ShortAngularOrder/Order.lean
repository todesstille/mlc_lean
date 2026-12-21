module

public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Defs

public section

namespace LeanLibrary.ShortAngularOrder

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

theorem linear_arc_order {a b d : ℝ} (hab : |a-b| < 1/2) (had : |a-d| < 1/2)
    (hbd : |b-d| < 1/2) (hl : linearArc a b < linearArc a d) :
    linearArc (2*a) (2*b) < linearArc (2*a) (2*d) := by
  -- BEGIN PROOF
  obtain ⟨hab₁, hab₂⟩ := abs_lt.mp hab
  obtain ⟨had₁, had₂⟩ := abs_lt.mp had
  obtain ⟨hbd₁, hbd₂⟩ := abs_lt.mp hbd
  simp only [linearArc] at hl ⊢
  split_ifs at hl ⊢ <;> linarith
  -- END PROOF

end LeanLibrary.ShortAngularOrder
