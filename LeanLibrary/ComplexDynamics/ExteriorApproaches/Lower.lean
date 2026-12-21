module

public import LeanLibrary.ComplexDynamics.ExteriorApproaches.Defs

public section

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

theorem approach_unit_lower {K : Set ℂ} {f : ℂ → ℂ} {y : ℂ} {A : ℕ → Set ℂ}
    (h : OuterMap K f) (ha : ShrinkingApproach K A y) {u : ℂ} (hu : u ∈ approachSet f A) :
    1 ≤ ‖u‖ := by
  -- BEGIN PROOF
  by_contra! hlt
  obtain ⟨r, hur, hr⟩ := exists_between hlt
  obtain ⟨U, ho, hKU, havoid⟩ := outer_avoid_disk h hr
  obtain ⟨n, hn⟩ := ha.small U (ho.mem_nhds (hKU ha.target))
  have hsub : outerCoord f '' A n ⊆ {z : ℂ | r ≤ ‖z‖} := by
    rintro z ⟨w, hw, rfl⟩
    exact (havoid w (hn hw) (ha.outside n hw)).le
  have hc : u ∈ closure (outerCoord f '' A n) := mem_iInter.mp hu n
  exact hur.not_ge (closure_minimal hsub (isClosed_le continuous_const continuous_norm) hc)
  -- END PROOF

end LeanLibrary.ExteriorApproaches
