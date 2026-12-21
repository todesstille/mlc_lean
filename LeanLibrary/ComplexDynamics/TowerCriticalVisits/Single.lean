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

theorem level_core {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    {c : ℂ} (S : ∀ i, LevelSector p H θ r i) (i : ℕ)
    (hw : c ∈ sectorOpen S i) (ht : c ∈ levelLocus S i)
    (he : ∃ y U, MarkedReturn c (S i).a (S i).b (S i).m (wakeMark (S i).a c) y U)
    (hl : (S i).f c = wakeMark (S i).a c) (hn : ¬ VisitsVertex c ((S i).f c)) :
    cutCore mandelbrotSet c ⊆ levelComponent S c i := by
  -- BEGIN PROOF
  obtain ⟨y, U, hk⟩ := he
  rw [hl] at hn
  exact core_trapped (S i).data.wake hw hk ht hn
  -- END PROOF

end LeanLibrary.TowerCriticalVisits
