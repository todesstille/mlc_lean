module

public import LeanLibrary.ComplexDynamics.CharacteristicPair.Defs

public section

namespace LeanLibrary.CharacteristicPair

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

theorem chord_returns {m : ℕ} {a b : ℝ} {c x : ℂ}
    (h : LeastChord c x (m+1) a b) (hc : Parabolic (m+1) c) :
    direction (angleAfter (m+1) a) = direction a ∧
    direction (angleAfter (m+1) b) = direction b ∧
    ∀ i, 0 < i → i ≤ m → direction (angleAfter i a) ≠ direction a := by
  -- BEGIN PROOF
  have hp := (parabolic_all_angles hc h.time).2.2.2
  have ha := hp (direction a) h.arc.left
  have hb := hp (direction b) h.arc.right
  refine ⟨?_, ?_, period_first ha⟩
  · rw [angle_power]
    exact ha.1.2
  · rw [angle_power]
    exact hb.1.2
  -- END PROOF

end LeanLibrary.CharacteristicPair
