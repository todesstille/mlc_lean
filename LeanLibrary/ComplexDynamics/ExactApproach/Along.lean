module

public import LeanLibrary.ComplexDynamics.ExactApproach.Defs

public section

namespace LeanLibrary.ExactApproach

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
open LeanLibrary.NeutralGap
open LeanLibrary.PeriodicSpacing LeanLibrary.PeriodicParameterPair
open LeanLibrary.CharacteristicPair
open LeanLibrary.WakePeriods

theorem path_identification {m q : ℕ} {a b : ℝ} {c x : ℂ} {P Z : ℂ → ℂ}
    (h : CharacteristicGap c (seriesAt c) x a b m) (hw : WakeData a b m c)
    (hp : RepellingApproach (m+1) q c x P Z) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ openWake a b c ∧ wakeMark a (P t) = Z t := by
  -- BEGIN PROOF
  have hl := radial_landing hp h.landing.parameter (period_of_return h.leftReturn)
    h.landing.left.landing
  filter_upwards [gap_parameters h hp, hl] with t ht htL
  have hm := interior_subset ht.1
  have hWake := (marked_wake_iff hw hm).mpr ht.2
  exact ⟨hWake, mark_identified hw hWake hm htL⟩
  -- END PROOF

end LeanLibrary.ExactApproach
