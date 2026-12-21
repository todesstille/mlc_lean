module

public import LeanLibrary.ComplexDynamics.RoomAngles.Lift
public import LeanLibrary.ComplexDynamics.RoomAngles.Small
public import LeanLibrary.ComplexDynamics.RoomAngles.Narrow
public import LeanLibrary.ComplexDynamics.RoomAngles.Unit
public import LeanLibrary.ComplexDynamics.RoomAngles.Subset
public import LeanLibrary.ComplexDynamics.RoomAngles.Step

public section
noncomputable section

namespace LeanLibrary.RoomAngles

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

variable {g : ℂ → ℂ} {c x : ℂ} {U : Set ℂ}

theorem room_short (hr : Room c U) (h : Gate c g U 0 x) : ShortSet (roomAngles g U) := by
  obtain ⟨a,b,ha,hb,hc,hi⟩ := narrow_cover h
  exact short_subset (access_interval hc.pair.left hc.pair.right hc.pair.nonzero ha hb)
    (room_coverage hr hc hi (fun _ _ => access_in_sector hc.pair ha))

theorem cycle_short {ι : Type} {S : ι → Set ℂ} {σ : ι → ι} {o i : ι} {n : ℕ}
    (h : RoomCycle c S σ o n) (hm : RayModel c g) (hi : i ≠ o) : ShortSet (roomAngles g (S i)) := by
  obtain ⟨y,hf⟩ := projection_exists hm (h.room i) (h.room o) (h.separate i o hi)
  exact room_short (h.room i) (faces_to_gate hf h.first)

end LeanLibrary.RoomAngles
