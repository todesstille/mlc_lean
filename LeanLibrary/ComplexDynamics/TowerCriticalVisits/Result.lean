module

public import LeanLibrary.ComplexDynamics.TowerCriticalVisits.Common
public import LeanLibrary.ComplexDynamics.TowerCriticalVisits.AtMost
public import LeanLibrary.ComplexDynamics.TowerCriticalVisits.All
public import LeanLibrary.ComplexDynamics.TowerCriticalVisits.Realize
public import LeanLibrary.ComplexDynamics.TowerCriticalVisits.Label
public import LeanLibrary.ComplexDynamics.TowerCriticalVisits.Single

public section
noncomputable section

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

variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ} {c : ℂ}

theorem eventual_avoidance (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hc : c ∈ wakeLimit S) : ∀ᶠ i in atTop, ¬ VisitsVertex c ((S i).f c) := by
  apply eventually_misses
  intro i j hi hj
  apply (all_strict h (all_positive h)).injective
  exact unique_visit_period (all_positive h i) (all_positive h j)
    (label_at_limit h S hc i).2 (label_at_limit h S hc j).2 hi hj

theorem eventual_core_inclusion (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (ht : ∀ i, c ∈ levelLocus S i) :
    ∀ᶠ i in atTop, cutCore mandelbrotSet c ⊆ levelComponent S c i := by
  have hc := all_in_wakes S ht
  filter_upwards [eventual_avoidance h S hc] with i hi
  obtain ⟨hm,hw⟩ := limit_inside h S i hc
  exact level_core S i hw (ht i) (return_at_mark (S i).data.wake hm hw)
    (label_at_limit h S hc i).1 hi

end LeanLibrary.TowerCriticalVisits
