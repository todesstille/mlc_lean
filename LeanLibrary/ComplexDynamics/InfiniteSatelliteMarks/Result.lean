module

public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Decreasing
public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Compact
public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Limit
public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Interior
public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Marked
public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Distinct

public section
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

theorem finite_marks (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    {i j : ℕ} (hij : i < j) : MarksOn S i (sectorBody S j) :=
  marks_inside S i (deeper_body h S hij)

theorem infinite_marks (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i) :
    IsCompact (wakeLimit S) ∧ IsConnected (wakeLimit S) ∧
    (∀ i, MarksOn S i (wakeLimit S)) ∧
    ∀ d ∈ wakeLimit S, Injective (fun i => (S i).f d) := by
  have hc := fun i => (body_compact S i).1
  have hs := fun i => (body_compact S i).2
  have hm := fun i => marks_inside S i (limit_inside h S i)
  exact ⟨limit_compact S hc,decreasing_continua (body_antitone h S) hc hs,hm,
    fun _ hd => marks_distinct h S hm hd⟩

end LeanLibrary.InfiniteSatelliteMarks
