module

public import LeanLibrary.ComplexDynamics.RadialSection.Defs

public section

namespace LeanLibrary.RadialSection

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
open LeanLibrary.ExteriorApproaches
open LeanLibrary.DenseLanding
open LeanLibrary.SafeCaps

theorem cap_crossing {W : Set ℂ} {u : ℂ} (hu : u ∈ W) (hz : (0 : ℂ) ∉ W) :
    ∃ r ∈ Icc (0:ℝ) 1, (r:ℂ)*u ∈ frontier W := by
  -- BEGIN PROOF
  let g : ℝ → ℂ := fun r => (r : ℂ) * u
  let S := g '' Icc (0 : ℝ) 1
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hc : IsPreconnected S := isPreconnected_Icc.image g hg.continuousOn
  have h₀ : (0 : ℂ) ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩
  have h₁ : u ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [g]⟩
  by_contra hn
  have hsub : S ⊆ interior W ∪ (closure W)ᶜ := by
    rintro z ⟨r, hr, rfl⟩
    by_cases hw : g r ∈ closure W
    · refine Or.inl ?_
      by_contra hi
      exact hn ⟨r, hr, hw, hi⟩
    · exact Or.inr hw
  have hdis : Disjoint (interior W) (closure W)ᶜ :=
    Set.disjoint_left.mpr fun _ hi he => he (interior_subset_closure hi)
  rcases hc.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hdis hsub with
    h | h
  · exact hz (interior_subset (h h₀))
  · exact h h₁ (subset_closure hu)
  -- END PROOF

end LeanLibrary.RadialSection
