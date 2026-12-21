module

public import LeanLibrary.ComplexDynamics.ParabolicWake.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.NeutralChords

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

def neutralLengths (c : ℂ) (n : ℕ) : Set ℝ :=
  {d | ∃ x, UnitTime c x n ∧ d ∈ angularLengths (allAccess (seriesAt c) x)}

structure LeastChord (c x : ℂ) (n : ℕ) (a b : ℝ) : Prop where
  time : UnitTime c x n
  arc : MinimumArc (allAccess (seriesAt c) x) a b
  least : ∀ d ∈ neutralLengths c n, b-a ≤ d

end LeanLibrary.NeutralChords
