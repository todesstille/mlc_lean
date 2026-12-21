module

public import LeanLibrary.ComplexDynamics.AnalyticSelection.Germs

/-! Finite gluing with domains that need only be closed at the base point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AnalyticSelection

open TauCeti Complex Function Set Filter Metric Topology

variable {ι : Type*} [Finite ι] {z : ℂ} {f g : ℂ → ℂ}

/-- Local finite cover. Only the pieces through the center can occur sufficiently close to it. -/
structure Pieces (f : ℂ → ℂ) (z : ℂ) (D : ι → Set ℂ) (F : ι → ℂ → ℂ) : Prop where
  cover : ∀ᶠ x in 𝓝 z, ∃ i, x ∈ D i
  closed : ∀ i, z ∉ D i → ∀ᶠ x in 𝓝 z, x ∉ D i
  agree : ∀ i, EqOn f (F i) (D i)

variable {D : ι → Set ℂ} {F : ι → ℂ → ℂ}

theorem Pieces.local_cover (h : Pieces f z D F) :
    ∀ᶠ x in 𝓝 z, ∃ i, z ∈ D i ∧ x ∈ D i := by
  have hh : ∀ᶠ x in 𝓝 z, ∀ i, x ∈ D i → z ∈ D i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hz : z ∈ D i
    · exact Eventually.of_forall fun _ _ => hz
    exact (h.closed i hz).mono fun _ he hx => (he hx).elim
  filter_upwards [hh,h.cover] with x hx h'
  obtain ⟨i,hi⟩ := h'
  exact ⟨i,hx i hi,hi⟩

theorem Pieces.continuous (h : Pieces f z D F)
    (hc : ∀ i, z ∈ D i → ContinuousWithinAt (F i) (D i) z) : ContinuousAt f z := by
  intro V hV
  have hh : ∀ᶠ x in 𝓝 z, ∀ i, z ∈ D i → x ∈ D i → F i x ∈ V := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : z ∈ D i
    · rw [h.agree i hi] at hV
      exact (mem_nhdsWithin_iff_eventually.mp ((hc i hi).tendsto hV)).mono
        fun _ h _ hx => h hx
    exact Eventually.of_forall fun _ hz => (hi hz).elim
  change ∀ᶠ x in 𝓝 z, f x ∈ V
  filter_upwards [hh,h.local_cover] with x hx h'
  obtain ⟨i,hz,hi⟩ := h'
  rw [h.agree i hi];exact hx i hz hi

theorem Pieces.analytic (h : Pieces f z D F)
    (hc : ∀ᶠ x in 𝓝 z, ContinuousAt f x)
    (ha : ∀ i, z ∈ D i → AnalyticAt ℂ (F i) z) : AnalyticAt ℂ f z := by
  apply AnalyticSelection.analytic (fun i : {i // z ∈ D i} => F i.1) (fun i => ha i.1 i.2) hc
  filter_upwards [h.local_cover] with x hx
  obtain ⟨i,hz,hi⟩ := hx
  exact ⟨⟨i,hz⟩,h.agree i hi⟩

end LeanLibrary.AnalyticSelection
