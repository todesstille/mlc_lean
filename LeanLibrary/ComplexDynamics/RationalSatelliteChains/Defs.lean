module

public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Result

@[expose] public section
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

def chainPeriod (θ : ℕ → ℚ) : ℕ → ℕ
  | 0 => 1
  | i+1 => chainPeriod θ i * (θ i).den

def FromMain (θ : ℕ → ℚ) (y : (ℕ → Set ℂ) × (ℕ → ℂ)) :=
  y.1 0 = mainCardioid ∧ SatelliteChain (chainPeriod θ) y.1 θ y.2

end LeanLibrary.RationalSatelliteChains
