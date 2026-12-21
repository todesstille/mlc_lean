module

public import LeanLibrary.ComplexDynamics.CriticalSymmetry.Interior
public import LeanLibrary.ComplexDynamics.CriticalSymmetry.Maximal
public import LeanLibrary.ComplexDynamics.CriticalSymmetry.Reflection
public import LeanLibrary.ComplexDynamics.CriticalSymmetry.Open
public import LeanLibrary.ComplexDynamics.CriticalSymmetry.Boundary
public import LeanLibrary.ComplexDynamics.CriticalSymmetry.Closure

public section
noncomputable section

namespace LeanLibrary.CriticalSymmetry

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

variable {c : ℂ} {U V : Set ℂ}

theorem room_maximal (hr : Room c U) (hv : IsPreconnected V)
    (hi : V ⊆ interior (filled c)) (hm : (V ∩ U).Nonempty) : V ⊆ U :=
  maximal_open hr.opened hv hm ((room_interior hr).2.mono_left hi)

theorem critical_symmetry (h : Room c U) (hz : (0:ℂ) ∈ U) :
    MapsTo (fun z : ℂ => -z) (frontier U) (frontier U) := by
  apply frontier_reflected h.opened
  have hi := interior_reflected (filled_reflected c)
  have he : (fun z : ℂ => -z) '' U ⊆ U := by
    refine room_maximal h (h.connected.isPreconnected.image _ continuous_neg.continuousOn) ?_ ?_
    · rintro _ ⟨z,hz',rfl⟩
      exact hi ((room_interior h).1 hz')
    · exact ⟨0,⟨0,hz,neg_zero⟩,hz⟩
  exact fun z hm => he ⟨z,hm,rfl⟩

end LeanLibrary.CriticalSymmetry
