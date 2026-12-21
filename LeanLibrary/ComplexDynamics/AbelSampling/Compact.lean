module

public import LeanLibrary.ComplexDynamics.AbelSampling.Exhaustion

/-! Convergence on compact sets by sampling an expanding strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSampling

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {f g : ℂ → ℂ} {z w c : ℂ} {x r R B : ℝ} {n N : ℕ}

variable {G : ℕ → ℂ → ℂ} {s : ℕ → ℕ}

theorem moving_evaluation (hs : StrictMono s) (hg : AnalyticOnNhd ℂ g right)
    (hu : TendstoLocallyUniformlyOn (fun n => G (s n) ∘ cap (s n)) g atTop right)
    {p : ℕ → ℂ} (hp : Tendsto p atTop (𝓝 z)) (hz : z ∈ right) :
    Tendsto (fun n => G (s n) (p n)) atTop (𝓝 (g z)) := by
  obtain ⟨hl,he⟩ := cap_limit hs hp
  have hh := hu.tendsto_comp (hg.continuousOn z hz) hz
    (tendsto_nhdsWithin_iff.mpr ⟨hl,hl.eventually (right_open.eventually_mem hz)⟩)
  apply hh.congr'
  filter_upwards [he] with n hn
  simp only [comp_apply,hn]

theorem select (ha : ∀ n, AnalyticOnNhd ℂ (G n) (slab n))
    (hb : ∀ n, ∀ z ∈ slab n, ‖G n z‖ ≤ B)
    (hh : ∀ k : ℕ, Tendsto (fun n => G n (k+2)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ z ∈ right, ∀ p : ℕ → ℂ, Tendsto p atTop (𝓝 z) →
      Tendsto (fun n => G (s n) (p n)) atTop (𝓝 0) := by
  let U (n : ℕ) := G n ∘ cap n
  have hd (n : ℕ) : AnalyticOnNhd ℂ (U n) right := (ha n).comp (cap_analytic n) (cap_maps n)
  have hl : TauCeti.IsLocallyBoundedOn U right := TauCeti.isLocallyBoundedOn_def.mpr
    (fun K hK _ => ⟨B,fun n z hz => hb n _ (cap_maps n (hK hz))⟩)
  obtain ⟨s,g,hs,hg,hu⟩ := TauCeti.montel right_open (fun n => (hd n).differentiableOn) hl
  have hg' := hg.analyticOnNhd right_open
  have hB (z : ℂ) (hz : z ∈ right) : ‖g z‖ ≤ B :=
    le_of_tendsto (hu.tendsto_at hz).norm (Eventually.of_forall fun n =>
      hb (s n) _ (cap_maps (s n) hz))
  have hz (k : ℕ) : g (k+2) = 0 := by
    have hm : (k:ℂ)+2 ∈ right := by simp [right]; positivity
    exact tendsto_nhds_unique (moving_evaluation hs hg' hu tendsto_const_nhds hm)
      ((hh k).comp hs.tendsto_atTop)
  refine ⟨s,hs,fun z hm p hp => ?_⟩
  have ht := moving_evaluation hs hg' hu hp hm
  rwa [sample_zero hg' hB hz z hm] at ht

theorem sample_compact {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ right)
    (ha : ∀ n, AnalyticOnNhd ℂ (G n) (slab n))
    (hb : ∀ n, ∀ z ∈ slab n, ‖G n z‖ ≤ B)
    (hh : ∀ k : ℕ, Tendsto (fun n => G n (k+2)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ‖G n z‖ < ε := by
  by_contra hn
  obtain ⟨s,hs,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at h
  choose p hp hge using h
  obtain ⟨z,hz,r,hr,hp'⟩ := hk.tendsto_subseq (x := p) hp
  let l := s ∘ r
  have hl : StrictMono l := hs.comp hr
  have hm (n : ℕ) : slab n ⊆ slab (l n) := by
    intro w hw
    refine ⟨hw.1,lt_of_lt_of_le hw.2 ?_⟩
    gcongr
    exact hl.id_le n
  obtain ⟨t,ht,hu⟩ := select (G := G ∘ l)
    (fun n => (ha _).mono (hm n)) (fun n _ h => hb _ _ (hm n h))
    (fun k => (hh k).comp hl.tendsto_atTop)
  have ht' := (hu z (hi hz) _ (hp'.comp ht.tendsto_atTop)).norm
  rw [norm_zero] at ht'
  obtain ⟨n,hn⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
  exact (hge (r (t n))).not_gt hn

end LeanLibrary.AbelSampling
