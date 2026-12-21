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

theorem label_at_limit {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    {c : ℂ} (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hc : c ∈ wakeLimit S) (i : ℕ) :
    (S i).f c = wakeMark (S i).a c ∧ minimalPeriod (quadraticMap c) ((S i).f c) = p i := by
  -- BEGIN PROOF
  have hw := (limit_inside h S i hc).2
  exact ⟨(S i).data.branch.label hw, (S i).data.branch.exactPeriod c (Or.inr hw)⟩
  -- END PROOF

end LeanLibrary.TowerCriticalVisits
