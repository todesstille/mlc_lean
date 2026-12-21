module

public import LeanLibrary.ComplexDynamics.OutletSelectionLimit.Slices

public import Mathlib.Topology.Compactness.CountablyCompact

/-! OutletSelectionLimit — Normal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutletSelectionLimit
open LeanLibrary.OutgoingRigidity LeanLibrary.AbelSampling LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}
variable {s₀ σ : ℕ → ℕ} {M : ℕ → ℝ} {a₀ : ℕ → ℂ}

def Normal (F : ℕ → ℂ → ℂ) (C B : ℝ) :=
  ∀ j, ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) (sliceAt C j) ∧ ∀ z ∈ sliceAt C j, ‖F n z‖ ≤ B

def Univalent (F : ℕ → ℂ → ℂ) (C : ℝ) :=
  ∀ j, ∀ᶠ n in atTop, InjOn (F n) (sliceAt C j)

theorem Normal.subseq (d : Normal F C B) (hs : Tendsto σ atTop atTop) :
    Normal (F ∘ σ) C B := fun j => hs.eventually (d j)

theorem Univalent.subseq (d : Univalent F C) (hs : Tendsto σ atTop atTop) :
    Univalent (F ∘ σ) C := fun j => hs.eventually (d j)

theorem Normal.select (d : Normal F C B) :
    ∃ σ : ℕ → ℕ, ∃ g : ℂ → ℂ, Tendsto σ atTop atTop ∧ Limit (F ∘ σ) g C ∧
      (Univalent F C → dichotomy g (outlet C)) := by
  have hh (j : ℕ) := ((d j).and ((eventually_ge_atTop j).and
    (show ∀ᶠ n in atTop, Univalent F C → InjOn (F n) (sliceAt C j) by
      by_cases h : Univalent F C
      · exact (h j).mono (fun _ hn _ => hn)
      · exact Eventually.of_forall (fun _ hn => (h hn).elim)))).exists
  choose p hp using hh
  have ht : Tendsto p atTop atTop := tendsto_atTop_mono (fun n => (hp n).2.1) tendsto_id
  obtain ⟨s,g,hs,hg,hi⟩ := select_slices (F := F ∘ p)
    (fun n => (hp n).1.1) (fun n => (hp n).1.2)
  exact ⟨p ∘ s,g,ht.comp hs.tendsto_atTop,hg,
    fun h => hi (Eventually.of_forall fun n => (hp n).2.2 h)⟩

theorem limit_of_selections (hg : AnalyticOnNhd ℂ g (outlet C))
    (h : ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧
      ∃ f, Limit (F ∘ s ∘ t) f C ∧ EqOn g f (outlet C)) :
    Limit F g C := by
  refine ⟨hg,fun z hz => JointTransit.joint (f := F) (fun u hu => ?_)⟩
  by_contra hn
  obtain ⟨V,hV,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨s,hs,hx⟩ := extraction_of_frequently_atTop hf
  obtain ⟨t,ht,f,hh,he⟩ := h s hs
  rw [he hz] at hV
  have hl := (hh.joint z hz).eval (u := id) tendsto_id (hu.comp (hs.tendsto_atTop.comp ht))
  obtain ⟨n,hn⟩ := (hl.eventually hV).exists
  exact hx _ hn

end LeanLibrary.OutletSelectionLimit
