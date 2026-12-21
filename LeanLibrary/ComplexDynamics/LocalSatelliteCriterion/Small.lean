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

theorem cofinal_diameter {K X : ℕ → Set ℂ} {σ : ℕ → ℕ} (ht : Tendsto σ atTop atTop)
    (hi : ∀ i, K (σ i) ⊆ X i) (hb : ∀ i, Bornology.IsBounded (X i))
    (hd : Tendsto (fun i => diam (X i)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, diam (K i) < ε := by
  -- BEGIN PROOF
  intro ε hε
  change ¬ (∀ᶠ i in atTop, ¬ diam (K i) < ε)
  intro hlarge
  have hsmall : ∀ᶠ i in atTop, diam (X i) < ε := hd.eventually (Iio_mem_nhds hε)
  obtain ⟨i, hiK, hiX⟩ := ((ht.eventually hlarge).and hsmall).exists
  exact hiK ((diam_mono (hi i) (hb i)).trans_lt hiX)
  -- END PROOF

end LeanLibrary.LocalSatelliteCriterion
