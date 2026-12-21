module

public import LeanLibrary.ComplexDynamics.LocalSatelliteCriterion.Contained
public import LeanLibrary.ComplexDynamics.LocalSatelliteCriterion.Self
public import LeanLibrary.ComplexDynamics.LocalSatelliteCriterion.Tail
public import LeanLibrary.ComplexDynamics.LocalSatelliteCriterion.Small
public import LeanLibrary.ComplexDynamics.LocalSatelliteCriterion.Component

public section
noncomputable section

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

variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ} {c : ℂ}

theorem local_by_return_components (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (ht : ∀ i, c ∈ levelLocus S i)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, diam (levelComponent S c i) < ε) :
    ConnectedAtPoint mandelbrotSet c := by
  have hc := (limit_inside h S 0 (all_in_wakes S ht)).1
  apply core_connected_at isCompact_mandelbrotSet mandelbrot_connected.isPreconnected hc
  exact intersection_singleton (eventual_core_inclusion h S ht)
    (fun _ hy => zero_on_tail (component_self S ht) (component_bounded S c) hy hs)

theorem local_by_subsequence (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (ht : ∀ i, c ∈ levelLocus S i) {σ : ℕ → ℕ} (hg : Tendsto σ atTop atTop)
    {X : ℕ → Set ℂ} (hi : ∀ i, levelComponent S c (σ i) ⊆ X i)
    (hb : ∀ i, Bornology.IsBounded (X i))
    (hd : Tendsto (fun i => diam (X i)) atTop (𝓝 0)) :
    ConnectedAtPoint mandelbrotSet c :=
  local_by_return_components h S ht
    (cofinal_diameter (K := levelComponent S c) hg hi hb hd)

end LeanLibrary.LocalSatelliteCriterion
