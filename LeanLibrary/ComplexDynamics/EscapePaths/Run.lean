module

public import LeanLibrary.ComplexDynamics.EscapePaths.Endpoint

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

variable {E : Type*} [TopologicalSpace E] [T2Space E] {P : E → ℂ} {f : ℝ → ℂ} {e : E}
variable {b c t : ℝ} {g h : ℝ → E}

/-- Partial lift on a left half-line. The path is constant before time zero. -/
structure Run (P : E → ℂ) (f : ℝ → ℂ) (e : E) (b : ℝ) (g : ℝ → E) : Prop where
  cont : ContinuousOn g (Iio b)
  over : ∀ t < b, P (g t) = f t
  start : ∀ t < b, t < 0 → g t = e

theorem Run.unique (q : IsLocalHomeomorph P) (u : Run P f e b g) (v : Run P f e c h)
    (ht : t < b) (ht' : t < c) : g t = h t := by
  let a := min b c
  obtain ⟨z,hz⟩ := exists_lt (min a 0)
  obtain ⟨hz',hz0⟩ := lt_min_iff.mp hz
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hz'
  exact (T2Space.isSeparatedMap P).eqOn_of_comp_eqOn q.isLocallyInjective
    (isPreconnected_Iio (a := a)) (u.cont.mono (Iio_subset_Iio (min_le_left _ _)))
    (v.cont.mono (Iio_subset_Iio (min_le_right _ _)))
    (fun z hz => (u.over _ (lt_min_iff.mp hz).1).trans (v.over _ (lt_min_iff.mp hz).2).symm)
    (show z ∈ Iio a from hz') ((u.start z hb hz0).trans (v.start z hc hz0).symm)
    (show t ∈ Iio a from lt_min ht ht')

omit [T2Space E] in
theorem Run.extend (q : IsLocalHomeomorph P) (hf : Continuous f)
    (r : Run P f e b g) (hb : 0 ≤ b) {w : E}
    (hw : P w = f b) (hg : Tendsto g (𝓝[<] b) (𝓝 w)) :
    ∃ c > b, ∃ h, Run P f e c h := by
  obtain ⟨d,hd,hP⟩ := q w
  have he : f b ∈ d.target := by rw [← hw,hP]; exact d.map_source hd
  have hh : ∀ᶠ t in 𝓝 b, t < b → g t ∈ d.source :=
    eventually_nhdsWithin_iff.mp (hg.eventually (d.open_source.mem_nhds hd))
  obtain ⟨δ,hδ,hm⟩ := Metric.eventually_nhds_iff_ball.mp
    (hh.and (hf.continuousAt.eventually (d.open_target.mem_nhds he)))
  let H (t : ℝ) := if t < b then g t else d.symm (f t)
  have hc (t : ℝ) (ht : t ∈ ball b δ) : H t = d.symm (f t) := by
    unfold H
    split_ifs with h
    · rw [← r.over t h,hP,d.left_inv ((hm _ ht).1 h)]
    · rfl
  have hs (t : ℝ) (ht : t < b+δ) (hn : ¬t < b) : t ∈ ball b δ := by
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hn))]
    linarith
  refine ⟨b+δ,by linarith,H,?_,?_,?_⟩
  · intro t ht
    apply ContinuousAt.continuousWithinAt
    by_cases h : t < b
    · exact (r.cont.continuousAt (isOpen_Iio.mem_nhds h)).congr
        ((isOpen_Iio.eventually_mem h).mono fun _ hz => (ite_eq_left hz).symm)
    have h' := hs t ht h
    exact ((d.continuousAt_symm (hm t h').2).comp hf.continuousAt).congr
      ((isOpen_ball.eventually_mem h').mono fun z hz => (hc z hz).symm)
  · intro t ht
    by_cases h : t < b
    · simpa [H,h] using r.over t h
    rw [hc _ (hs _ ht h),hP,d.right_inv (hm _ (hs _ ht h)).2]
  · intro t ht hn
    have h := hn.trans_le hb
    simpa [H,h] using r.start t h hn

end LeanLibrary.EscapePaths
