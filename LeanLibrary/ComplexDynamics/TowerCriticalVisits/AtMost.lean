module

public import LeanLibrary.ComplexDynamics.TowerCriticalVisits.Defs

public section

namespace LeanLibrary.TowerCriticalVisits

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests
open LeanLibrary.CriticalReturnTests
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore
open LeanLibrary.ParameterRays LeanLibrary.ClosedParameters LeanLibrary.DynamicalRays
open LeanLibrary.FiniteReturnFrontier
open LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn LeanLibrary.ReturnConnectivity LeanLibrary.ReturnMembership
open LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus
open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.ClosedComponents
open LeanLibrary.RationalLanding LeanLibrary.FourRayReturn LeanLibrary.ReturnMembership

theorem eventually_misses {P : ℕ → Prop} (hu : ∀ i j, P i → P j → i = j) :
    ∀ᶠ i in atTop, ¬ P i := by
  -- BEGIN PROOF
  by_cases h : ∃ i, P i
  · obtain ⟨i, hi⟩ := h
    exact (eventually_gt_atTop i).mono (fun j hj hp => hj.ne (hu i j hi hp))
  · exact Eventually.of_forall (fun j hj => h ⟨j, hj⟩)
  -- END PROOF

end LeanLibrary.TowerCriticalVisits
