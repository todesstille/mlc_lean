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

theorem wake_access_pair {m : ℕ} {a b : ℝ} {c x : ℂ}
    (hc : Parabolic (m+1) c) (hn : 1 < m+1) (h : CharacteristicGap c (seriesAt c) x a b m)
    (hw : WakeData a b m c) :
    parameterAccess c = {direction a,direction b} := by
  -- BEGIN PROOF
  have ha : direction a ∈ parameterAccess c :=
    ⟨hw.left, m + 1, Nat.succ_pos m, period_of_return h.leftReturn⟩
  have hb : direction b ∈ parameterAccess c :=
    ⟨hw.right, m + 1, Nat.succ_pos m, period_of_return h.rightReturn⟩
  have hs : ({direction a, direction b} : Set ℂ) ⊆ parameterAccess c := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact ha
    · rw [Set.mem_singleton_iff.mp hu]
      exact hb
  have hf : (parameterAccess c).Finite := by
    rw [grid_all_periods hc]
    exact Finset.finite_toSet _
  exact (Set.eq_of_subset_of_ncard_le hs
    (by rw [(periodic_parameter_pair hc hn).1, Set.ncard_pair (arc_end_distinct h.lower h.upper)]) hf).symm
  -- END PROOF

end LeanLibrary.CharacteristicPair
