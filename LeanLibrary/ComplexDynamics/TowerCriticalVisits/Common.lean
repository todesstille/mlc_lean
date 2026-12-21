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

theorem unique_visit_period {c x y : ℂ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hx : minimalPeriod (quadraticMap c) x = p) (hy : minimalPeriod (quadraticMap c) y = q)
    (ha : VisitsVertex c x) (hb : VisitsVertex c y) : p = q := by
  -- BEGIN PROOF
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  let f := quadraticMap c
  have hxy : f^[l] x = f^[k] y := by
    change f^[k] c = x at hk
    change f^[l] c = y at hl
    rw [← hk, ← hl, ← iterate_add_apply, ← iterate_add_apply, add_comm l k]
  have hpx : IsPeriodicPt f p x := hx ▸ isPeriodicPt_minimalPeriod f x
  have hqy : IsPeriodicPt f q y := hy ▸ isPeriodicPt_minimalPeriod f y
  calc
    p = minimalPeriod f (f^[l] x) := ((cyclic_period hp hpx l).trans hx).symm
    _ = minimalPeriod f (f^[k] y) := congrArg (minimalPeriod f) hxy
    _ = q := (cyclic_period hq hqy k).trans hy
  -- END PROOF

end LeanLibrary.TowerCriticalVisits
