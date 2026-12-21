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

theorem return_at_mark {a b : ℝ} {m : ℕ} {c r : ℂ}
    (h : WakeData a b m r) (hc : c ∈ mandelbrotSet) (hw : c ∈ openWake a b r) :
    ∃ y U, MarkedReturn c a b m (wakeMark a c) y U := by
  -- BEGIN PROOF
  obtain ⟨x, y, U, hk⟩ := realized_return h hc hw
  rw [mark_identified h hw hc hk.gap.landing.left.landing]
  exact ⟨y, U, hk⟩
  -- END PROOF

end LeanLibrary.TowerCriticalVisits
