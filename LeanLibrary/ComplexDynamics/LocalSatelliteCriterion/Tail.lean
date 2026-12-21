module

public import LeanLibrary.ComplexDynamics.LocalSatelliteCriterion.Defs

public section

namespace LeanLibrary.LocalSatelliteCriterion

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
open LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteSector

theorem zero_on_tail {K : ℕ → Set ℂ} {c y : ℂ} (hc : ∀ i, c ∈ K i)
    (hb : ∀ i, Bornology.IsBounded (K i)) (hy : ∀ᶠ i in atTop, y ∈ K i)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, diam (K i) < ε) : y = c := by
  -- BEGIN PROOF
  by_contra hn
  obtain ⟨i, hi, hy'⟩ := ((hs (dist y c) (dist_pos.mpr hn)).and_eventually hy).exists
  exact (not_lt_of_ge (dist_le_diam_of_mem (hb i) hy' (hc i))) hi
  -- END PROOF

end LeanLibrary.LocalSatelliteCriterion
