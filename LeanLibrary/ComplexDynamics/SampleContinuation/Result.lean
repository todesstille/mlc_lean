module

public import LeanLibrary.ComplexDynamics.SampleContinuation.Approximate

/-! Propagation on a connected domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SampleContinuation

open Complex Function Set Filter Metric Topology
variable {F : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {S V : Set ℂ}
variable {p x z w : ℂ} {M r : ℝ}

/-- Local boundedness in the space variable must hold uniformly over S.
The tested points need not include the accumulation point. -/
theorem propagate (ho : IsOpen S) (hv : IsPreconnected V)
    (hb : ∀ z ∈ V, ∃ r > 0, ∃ M ≥ 0,
      (∀ p ∈ S, AnalyticOnNhd ℂ (F p) (closedBall z r)) ∧
      (∀ p ∈ S, ∀ u ∈ closedBall z r, ‖F p u‖ ≤ M))
    (hz : z ∈ V) (ht : ∃ᶠ u in 𝓝[≠] z, tested F S u) :
    ∀ x ∈ V, tested F S x := by
  let T := interior {w | tested F S w}
  have local_step (v) (h : v ∈ V) (hh : ∃ᶠ u in 𝓝[≠] v, tested F S u) : v ∈ T := by
    obtain ⟨r,hr,M,hM,hf,hb'⟩ := hb _ h
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (ball_mem_nhds _ (by positivity : 0 < r/16))
        fun _ hx => around ho hr hM hf hb' hh hx)
  have hc : V ⊆ T ∪ (closure T)ᶜ := by
    intro w hw
    by_cases h : w ∈ T
    · exact Or.inl h
    right
    intro he
    apply h
    apply local_step w hw
    apply frequently_nhdsWithin_iff.mpr
    exact (mem_closure_iff_frequently.mp he).mono fun u hu =>
      ⟨interior_subset hu,fun h' => h ((show u = w from h') ▸ hu)⟩
  have ha := IsPreconnected.subset_left_of_subset_union (show IsOpen T from isOpen_interior)
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
    hc ⟨z,hz,local_step _ hz ht⟩ hv
  exact fun _ hx => interior_subset (ha hx)

end LeanLibrary.SampleContinuation
