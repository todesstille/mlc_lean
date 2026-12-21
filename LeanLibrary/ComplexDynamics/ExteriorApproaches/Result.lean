module

public import LeanLibrary.ComplexDynamics.ExteriorApproaches.Compact
public import LeanLibrary.ComplexDynamics.ExteriorApproaches.Connected
public import LeanLibrary.ComplexDynamics.ExteriorApproaches.Nested
public import LeanLibrary.ComplexDynamics.ExteriorApproaches.Lower
public import LeanLibrary.ComplexDynamics.ExteriorApproaches.Landing

public section
noncomputable section

namespace LeanLibrary.ExteriorApproaches

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps
open LeanLibrary.RadialProbe
open LeanLibrary.RadialAccess
open LeanLibrary.DecreasingContinua

variable {K : Set ℂ} {f : ℂ → ℂ} {y : ℂ} {A : ℕ → Set ℂ}

theorem approach_continuum (h : OuterMap K f) (ha : ShrinkingApproach K A y) :
    IsConnected (approachSet f A) :=
  decreasing_continua (approach_nested f ha.nested) (fun n => (approach_compact h ha n).1)
    (fun n => (approach_connected h ha n).closure)

theorem approach_lands (h : OuterMap K f) (ha : ShrinkingApproach K A y)
    {u : ℂ} (hu : u ∈ approachSet f A) :
    ‖u‖ = 1 ∧ RadialLimit (outerPoint K f) u y := by
  have hd := (approach_compact h ha 0).2 (mem_iInter.mp hu 0)
  have he : ‖u‖ = 1 := le_antisymm (by simpa [Metric.mem_closedBall] using hd) (approach_unit_lower h ha hu)
  exact ⟨he,radial_of_approach h he (approach_at_member h ha hu (approach_connected h ha))⟩

end LeanLibrary.ExteriorApproaches
