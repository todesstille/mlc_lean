module

public import LeanLibrary.ComplexDynamics.SatelliteTower.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.InfiniteSatelliteMarks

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

variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}

def wakeLimit (S : ∀ i, LevelSector p H θ r i) := ⋂ i, sectorBody S i

def levelMultiplier (S : ∀ i, LevelSector p H θ r i) (i : ℕ) (d : ℂ) :=
  deriv ((quadraticMap d)^[p i]) ((S i).f d)

structure MarksOn (S : ∀ i, LevelSector p H θ r i) (i : ℕ) (K : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ (S i).f K
  analyticMul : AnalyticOnNhd ℂ (levelMultiplier S i) K
  period : ∀ d ∈ K, minimalPeriod (quadraticMap d) ((S i).f d) = p i
  portrait : ∀ d ∈ K, CharacteristicGap d (seriesAt d) ((S i).f d) (S i).a (S i).b (S i).m
  expands : ∀ d ∈ K, 1 < ‖levelMultiplier S i d‖

end LeanLibrary.InfiniteSatelliteMarks
