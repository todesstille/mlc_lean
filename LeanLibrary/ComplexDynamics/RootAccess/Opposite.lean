module

public import LeanLibrary.ComplexDynamics.RootAccess.Defs

public section

namespace LeanLibrary.RootAccess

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
open LeanLibrary.FiniteAngularArc
open LeanLibrary.PrimitiveAccessPair LeanLibrary.ParabolicAccessPeriod LeanLibrary.ParabolicRoots
open LeanLibrary.CanonicalRays

theorem no_fixed_opposites {n : ℕ} {c x y : ℂ} (hn : 0 < n)
    (hx : (quadraticMap c)^[n] x = x) (hy : (quadraticMap c)^[n] y = y)
    (hd : x ≠ y) : -x ≠ y := by
  -- BEGIN PROOF
  intro he
  have hq : quadraticMap c x = quadraticMap c y := by
    rw [← he]
    simp [quadraticMap_def]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply hd
  calc
    x = (quadraticMap c)^[k + 1] x := hx.symm
    _ = (quadraticMap c)^[k + 1] y := by
      simp only [Function.iterate_succ_apply, hq]
    _ = y := hy
  -- END PROOF

end LeanLibrary.RootAccess
