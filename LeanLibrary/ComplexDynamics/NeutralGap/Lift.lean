module

public import LeanLibrary.ComplexDynamics.NeutralGap.Defs

public section

namespace LeanLibrary.NeutralGap

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier
open LeanLibrary.BackwardHeight
open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.CompactRayArc
open LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ExternalSeries
open LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalEscape LeanLibrary.ClosedRay
open LeanLibrary.PersistentSegment
open LeanLibrary.ParabolicRayMotion
open LeanLibrary.CharacteristicGap LeanLibrary.GapParameters LeanLibrary.GapComponent
open LeanLibrary.CommonParameterTip LeanLibrary.RepellingOrbitTips LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.ParameterRays LeanLibrary.RationalLanding LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.ParabolicWake
open LeanLibrary.FullPrimaryPortrait LeanLibrary.PrimaryRayPeriod LeanLibrary.PrimitiveAccessPair
open LeanLibrary.PrimitiveDynamicAccess LeanLibrary.RoomSeparation LeanLibrary.RootAccess
open LeanLibrary.OrientedSectors LeanLibrary.MinimumArc LeanLibrary.PeriodicDirections
open LeanLibrary.RoomReturnOrder LeanLibrary.SectorDoubling LeanLibrary.PeriodicPointAccess
open LeanLibrary.NeutralChords
open LeanLibrary.RayOrder LeanLibrary.WindowFrontier LeanLibrary.GapParameters
open LeanLibrary.SectorCuts LeanLibrary.ClosedRay LeanLibrary.BoundaryHalves
open LeanLibrary.CriticalSide

theorem second_lift {c x y v : ℂ} {a b : ℝ} (hn : x ≠ y)
    (hl : direction a ∈ allAccess (seriesAt c) x) (hr : direction b ∈ allAccess (seriesAt c) x)
    (hv : v ∈ allAccess (seriesAt c) y) :
    ∃ s ∈ Ioo a (a+1), direction s = v ∧ s ≠ b := by
  -- BEGIN PROOF
  have hne (w : ℂ) (hw : w ∈ allAccess (seriesAt c) x) : w ≠ v := by
    intro he
    rw [he] at hw
    exact hn (landing_unique hw.2 hv.2)
  exact lift_off_ends hv.1 (hne _ hl) (hne _ hr)
  -- END PROOF

end LeanLibrary.NeutralGap
