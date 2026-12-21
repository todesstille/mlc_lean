module

public import LeanLibrary.ComplexDynamics.ExactApproach.Radius
public import LeanLibrary.ComplexDynamics.ExactApproach.Primitive
public import LeanLibrary.ComplexDynamics.ExactApproach.Satellite
public import LeanLibrary.ComplexDynamics.ExactApproach.Unit
public import LeanLibrary.ComplexDynamics.ExactApproach.Along

public section
noncomputable section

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

theorem exact_approach {p q : ℕ} {c x : ℂ} (hp : 0 < p) (hq : 0 < q)
    (hm : minimalPeriod (quadraticMap c) x = p) (hr : IsPrimitiveRoot (value p (c,x)) q) :
    ExactApproach (p*q) q p c x := by
  have ht := return_order hp hq hm hr
  by_cases hh : q = 1
  · subst q
    rw [Nat.mul_one] at ht ⊢
    exact primitive_exact hp hm (unit_value hr) ht (fun _ _ h => radius_period h)
  exact satellite_exact hp (by omega) hm hr ht (fun _ _ h => radius_period h)

theorem exact_at_gap {m : ℕ} {c x : ℂ}
    (h : Parabolic (m+1) c) (hf : UnitTime c x (m+1)) :
    ∃ q, ExactApproach (m+1) q (minimalPeriod (quadraticMap c) x) c x := by
  obtain ⟨p,q,hp,hq,hn,hm,hr⟩ := formal_at_point h hf
  rw [hn,hm]
  exact ⟨q,exact_approach hp hq hm hr⟩

theorem mark_period_from_root {m : ℕ} {a b : ℝ} {c x : ℂ}
    (h : Parabolic (m+1) c) (hf : UnitTime c x (m+1))
    (hg : CharacteristicGap c (seriesAt c) x a b m) (hw : WakeData a b m c) :
    let p := minimalPeriod (quadraticMap c) x
    AnalyticOnNhd ℂ (wakeMark a) (openWake a b c) ∧
    AnalyticOnNhd ℂ (wakeMultiplier a p) (openWake a b c) ∧
    ∀ d ∈ openWake a b c, minimalPeriod (quadraticMap d) (wakeMark a d) = p ∧
      1 < ‖wakeMultiplier a p d‖ := by
  obtain ⟨_,P,Z,hp,he⟩ := exact_at_gap h hf
  obtain ⟨t,⟨ht,hz⟩,hm⟩ := ((path_identification hg hw hp).and he).exists
  rw [← hz] at hm
  exact marked_multiplier hw ht hm

end LeanLibrary.ExactApproach
