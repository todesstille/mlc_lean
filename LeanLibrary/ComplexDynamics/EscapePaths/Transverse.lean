module

public import LeanLibrary.ComplexDynamics.EscapePaths.Iterate

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {D : Set ℂ} {k i m : ℕ} {v c : ℂ} {r : ℝ}
variable {Z : ℕ → ℕ → ℂ → ℂ}

theorem Exit.linear (h : Exit F D k v) (s : Sheet F D) (hi : i < k) :
    deriv (mark F (i+1)) v =
      (v * deriv F (mark F i v)) * deriv (mark F i) v + F (mark F i v) := by
  have ha := ((s.hol _ (h.before i hi)).differentiableAt.hasDerivAt.comp v
    (s.analytic h.before hi.le).differentiableAt.hasDerivAt)
  have he := ((hasDerivAt_id' v).mul ha).deriv
  simp only [one_mul,comp_apply] at he
  exact he.trans (by ring)

theorem Exit.coeffs (h : Exit F D k v) (s : Sheet F D) (hr : 0 < r)
    (h0 : Z 0 = seed F k v) (hm : ∀ n, Motion F D k v r (Z n))
    (hp : ∀ n, Pull F k v r (Z n) (Z (n+1)))
    (hc : Coeff v m (fun u => mark F k v - mark F k u) c) :
    ∃ w : ℕ → ℕ → ℂ,
      (∀ n i, i < k → w n (i+1) =
        (v * deriv F (mark F i v)) * w (n+1) i + F (mark F i v) * w n 0) ∧
      (∀ i < k, ∃ M : ℝ, ∀ n, ‖w n i‖ ≤ M) ∧ (∀ n, w n k = c) := by
  let W (n i : ℕ) (u : ℂ) := Z n i u - mark F i u
  let w (n i : ℕ) := (𝓝[≠] v).limUnder (fun u => W n i u / (u-v)^m)
  have hl (n i : ℕ) (a : ℂ) (ha : Coeff v m (W n i) a) : w n i = a :=
    Tendsto.limUnder_eq ha
  have he (n : ℕ) : Coeff v m (W n k) c := by
    simpa only [W,(hm n).last] using hc
  have step (n i : ℕ) (hi : i < k)
      (hy : Coeff v m (W n (i+1)) (w n (i+1))) (hz : Coeff v m (W n 0) (w n 0)) :
      Coeff v m (W (n+1) i) (w (n+1) i) ∧ w n (i+1) =
        (v * deriv F (mark F i v)) * w (n+1) i + F (mark F i v) * w n 0 := by
    have hu := mem_ball_self (x := v) hr
    obtain ⟨b,hb,hb'⟩ := coeff_step (X := Z (n+1) i) (Z := Z n 0) (Y := Z n (i+1))
      (h.param s) (s.hol _ (h.before i hi)) (h.deriv_ne s hi)
      (s.analytic h.before hi.le).continuousAt
      ((hm (n+1)).hol _ hi.le _ hu).continuousAt
      ((hm n).hol _ (Nat.zero_le k) _ hu).continuousAt
      ((hm (n+1)).center _ hi.le) ((hm n).center _ (Nat.zero_le k))
      ((isOpen_ball.eventually_mem hu).mono (hp n i hi)) hy hz
    rw [hl (n+1) i b hb]
    exact ⟨hb,hb'⟩
  have allc (n i : ℕ) (hi : i ≤ k) : Coeff v m (W n i) (w n i) := by
    induction n generalizing i with
    | zero =>
      rcases hi.eq_or_lt with rfl | hi
      · rw [hl _ _ c (he 0)]; exact he 0
      · have ht : Coeff v m (W 0 i) 0 := by
          simp [Coeff,W,h0,seed,hi]
        rw [hl _ _ 0 ht]; exact ht
    | succ n ih =>
      rcases hi.eq_or_lt with rfl | hi
      · rw [hl _ _ c (he _)]; exact he _
      · exact (step n i hi (ih (i+1) hi) (ih 0 (Nat.zero_le k))).1
  refine ⟨w,fun n i hi => (step n i hi (allc n _ hi) (allc n _ (Nat.zero_le k))).2,
    ?_,fun n => hl n k c (he n)⟩
  intro i hi
  obtain ⟨M,hM⟩ := s.bd.exists_norm_le
  refine ⟨(M + M) / (r/2)^m,fun n => (allc n i hi.le).bound hr ?_ ?_⟩
  · intro u hu
    have hD (j : ℕ) (hj : j < k) : mark F j u ∈ D := by
      simpa only [h0,seed,hj,ite_true] using (hm 0).inside _ hj hu
    exact ((hm n).hol _ hi.le _ hu).sub (s.analytic hD hi.le)
  · intro u hu
    have hD : mark F i u ∈ D := by
      simpa only [h0,seed,hi,ite_true] using (hm 0).inside _ hi hu
    exact (norm_sub_le _ _).trans (add_le_add (hM _ ((hm n).inside _ hi hu)) (hM _ hD))

/-- Transversality for every first exit of finite multiplicity. -/
theorem Exit.simple_of_nonconstant (h : Exit F D k v) (s : Sheet F D)
    (hn : ¬ ∀ᶠ u in 𝓝 v, mark F k u = mark F k v) :
    deriv (mark F k) v ≠ 0 := by
  obtain ⟨m,c,hc,he⟩ := leading (analyticAt_const (v := mark F k v) |>.sub
    (s.analytic h.before le_rfl)) (fun H => hn (H.mono fun _ hz => (sub_eq_zero.mp hz).symm))
  obtain ⟨r,hr,Z,h0,hm,hp⟩ := h.motions s
  obtain ⟨w,hw,hb,hl⟩ := h.coeffs s hr h0 hm hp he
  exact endpoint_ne_zero (d := fun i => deriv (mark F i) v)
    (a := fun i => v * deriv F (mark F i v)) (b := fun i => F (mark F i v))
    (by change deriv id v = 1; simp) (fun _ => h.linear s) hw hb hl hc

end LeanLibrary.EscapePaths
