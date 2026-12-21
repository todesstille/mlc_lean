module

public import LeanLibrary.ComplexDynamics.SatelliteSector.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteTower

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

structure SatelliteChain (p : ℕ → ℕ) (H : ℕ → Set ℂ) (θ : ℕ → ℚ) (r : ℕ → ℂ) : Prop where
  start : 0 < p 0
  initial : IsHypComponent (p 0) (H 0)
  large : ∀ i, 1 < (θ i).den
  periods : ∀ i, p (i+1) = p i * (θ i).den
  attaches : ∀ i, Step (p i) (θ i).den (H i) (θ i) (H (i+1),r i)

structure LevelSector (p : ℕ → ℕ) (H : ℕ → Set ℂ) (θ : ℕ → ℚ) (r : ℕ → ℂ) (i : ℕ) where
  m : ℕ
  x : ℂ
  a : ℝ
  b : ℝ
  f : ℂ → ℂ
  length : p (i+1) = m+1
  data : SectorData (p i) m (H (i+1)) (θ i) (r i) x a b f

variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}

def sectorOpen (S : ∀ i, LevelSector p H θ r i) (i : ℕ) := openWake (S i).a (S i).b (r i)
def sectorBody (S : ∀ i, LevelSector p H θ r i) (i : ℕ) := closedWake (S i).a (S i).b (r i)

end LeanLibrary.SatelliteTower
