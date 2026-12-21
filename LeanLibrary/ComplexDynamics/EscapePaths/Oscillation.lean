module

public import LeanLibrary.ComplexDynamics.EscapePaths.Disks

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

theorem DisksAt.control (h : DisksAt F D y) (he : 0 < ε) :
    ∃ δ > 0, ∀ S : Set ℂ, IsConnected S → S ⊆ D → MapsTo F S (ball y δ) →
      closure S ⊆ D ∧ ∀ x ∈ S, ∀ z ∈ S, ∀ c ∉ D, dist z x ≤ ε * dist x c := by
  let τ := min (1/64 : ℝ) (ε/64)
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ 1/64 := min_le_left _ _
  obtain ⟨δ,hδ,hh⟩ := h.inner ht (by linarith)
  refine ⟨δ,hδ,fun S hs hd hm => ?_⟩
  obtain ⟨g,R,d,hg,hS⟩ := hh S hs hd hm
  exact disk_shrink d hg ht' (by linarith [show τ ≤ ε/64 from min_le_right _ _]) hS

theorem Sheet.disks (s : Sheet F D) (h : DisksAt F D 1) (hy : y ≠ 0) : DisksAt F D y := by
  by_cases hh : y = 1
  · exact hh.symm ▸ h
  exact s.regular_disks ⟨hy,hh⟩

/-- An absolute diameter bound used on the levels after the first boundary mark. -/
theorem Sheet.small (s : Sheet F D) (h : DisksAt F D 1)
    (hy : y ≠ 0) (he : 0 < ε) (hp : p ∉ D) :
    ∃ δ > 0, ∀ S : Set ℂ, IsConnected S → S ⊆ D → MapsTo F S (ball y δ) →
      ∀ x ∈ S, ∀ z ∈ S, dist z x < ε := by
  obtain ⟨M,hM⟩ := s.bd.exists_norm_le
  obtain ⟨η,hη,hη'⟩ := exists_pos_mul_lt he (M + ‖p‖)
  obtain ⟨δ,hδ,hh⟩ := (s.disks h hy).control hη
  refine ⟨δ,hδ,fun S hs hd hm x hx z hz => ?_⟩
  have hh' : dist x p ≤ M + ‖p‖ :=
    (dist_le_norm_add_norm _ _).trans (add_le_add_left (hM x (hd hx)) _)
  exact ((hh S hs hd hm).2 x hx z hz p hp).trans_lt
    (by nlinarith [mul_le_mul_of_nonneg_left hh' hη.le])

/-- Once a tail has been lifted inside a fixed small disk, any cluster
point of that tail lies in the actual domain. -/
theorem DisksAt.tail {b : ℝ} {x : ℝ → ℂ} {l : Filter ℝ} [l.NeBot]
    (h : DisksAt F D y) (hl : l ≤ 𝓝[<] b) (hx : Tendsto x l (𝓝 a))
    (hd : ∀ᶠ t in 𝓝[<] b, x t ∈ D ∧ ContinuousAt x t)
    (ht : Tendsto (F ∘ x) (𝓝[<] b) (𝓝 y)) : a ∈ D := by
  obtain ⟨δ,hδ,hh⟩ := h.control zero_lt_one
  obtain ⟨c,hc,hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hd.and (ht.eventually (ball_mem_nhds _ hδ)))
  have hs : IsConnected (x '' Ioo c b) :=
    (isConnected_Ioo hc).image x (fun _ hz => (hI hz).1.2.continuousWithinAt)
  have hs' := (hh _ hs (image_subset_iff.mpr (fun _ hz => (hI hz).1.1))
    (by rintro _ ⟨t,ht,rfl⟩; exact (hI ht).2)).1
  exact hs' (isClosed_closure.mem_of_tendsto hx
    (((eventually_mem_set.mpr (Ioo_mem_nhdsLT hc)).filter_mono hl).mono
      fun t h => subset_closure (mem_image_of_mem _ h)))

end LeanLibrary.EscapePaths
