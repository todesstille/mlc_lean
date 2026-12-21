module

public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Fixed
public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Start
public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Periods
public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Recursion
public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Uniqueness
public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Unpack

public section
noncomputable section

namespace LeanLibrary.RationalSatelliteChains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays
open LeanLibrary.SatelliteSector
open LeanLibrary.NestedWakes
open LeanLibrary.SatelliteTower
open LeanLibrary.DecreasingContinua
open LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.CardioidPortrait

theorem chain_from_main {θ : ℕ → ℚ} (hq : ∀ i, 1 < (θ i).den) :
    ∃! y, FromMain θ y := by
  have hh : IsHypComponent (chainPeriod θ 0) mainCardioid := cardioid_component fixed_locus
  have hp : ∀ i, chainPeriod θ (i+1) = chainPeriod θ i * (θ i).den := fun _ => rfl
  obtain ⟨H,r,h0,he⟩ := choose_steps hh hp
    (fun i _ h => rational_step (chain_positive θ i) (hq i) h)
  have hc : SatelliteChain (chainPeriod θ) H θ r :=
    ⟨chain_positive θ 0, by rw [h0]; exact hh,hq,hp,he⟩
  have hy : FromMain θ (H,r) := ⟨h0,hc⟩
  exact ⟨_,hy,fun _ hz => main_unique hz hy (chains_agree hz.2 hc)⟩

theorem marked_chain_from_main {θ : ℕ → ℚ} (hq : ∀ i, 1 < (θ i).den) :
    ∃ (H : ℕ → Set ℂ) (r : ℕ → ℂ) (S : ∀ i, LevelSector (chainPeriod θ) H θ r i),
      FromMain θ (H,r) ∧ IsCompact (wakeLimit S) ∧ IsConnected (wakeLimit S) ∧
        ∀ i, MarksOn S i (wakeLimit S) := by
  obtain ⟨⟨H,r⟩,hy,_⟩ := chain_from_main hq
  obtain ⟨S⟩ := tower_exists hy.2
  obtain ⟨hk,hh,hm,_⟩ := infinite_marks hy.2 S
  exact ⟨H,r,S,hy,hk,hh,hm⟩

end LeanLibrary.RationalSatelliteChains
