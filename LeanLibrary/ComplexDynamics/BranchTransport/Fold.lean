module

public import LeanLibrary.ComplexDynamics.AnalyticMotion.Result

/-! A squared local coordinate at an arbitrary simple critical point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BranchTransport

open LeanLibrary.AnalyticMotion
open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

structure Fold (f : ℂ → ℂ) (c : ℂ) (u v : ℂ → ℂ) : Prop where
  center : u c = 0
  analytic : AnalyticAt ℂ u c
  regular : deriv u c ≠ 0
  inverse : AnalyticAt ℂ v 0
  left : ∀ᶠ z in 𝓝 c, v (u z) = z
  right : ∀ᶠ z in 𝓝 (0:ℂ), u (v z) = z
  equation : ∀ᶠ z in 𝓝 c, f z - f c = (u z)^2

theorem factor_two (ha : AnalyticAt ℂ f c) (hd : deriv f c = 0)
    (ht : deriv (deriv f) c ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c ≠ 0 ∧ ∀ᶠ z in 𝓝 c, f z - f c = (z-c)^2 * g z := by
  let F (z : ℂ) := f z - f c
  have hh : AnalyticAt ℂ F c := ha.sub analyticAt_const
  have he : deriv F = deriv f := by ext1 z;exact deriv_sub_const _
  have ho : analyticOrderAt F c = ↑(2:ℕ) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hh).mpr
    constructor
    · intro k hk
      interval_cases k
      · simp [F]
      · rw [iteratedDeriv_one,he,hd]
    · rwa [iteratedDeriv_succ (n := 1),iteratedDeriv_one,he]
  exact hh.analyticOrderAt_eq_natCast.mp ho

theorem square_unit (ha : AnalyticAt ℂ g c) (hg : g c ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ h c ≠ 0 ∧ ∀ z, (h z)^2 = g z := by
  have h₀ : AnalyticAt ℂ (fun z => g z / g c) c := ha.div_const
  have h₁ := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ (show g c / g c ∈ slitPlane
    by rw [div_self hg];exact one_mem_slitPlane)
  let h (z : ℂ) := Complex.sqrt (g c) * Complex.sqrt (g z / g c)
  have he (z : ℂ) : h z ^ 2 = g z := by
    unfold h
    rw [mul_pow,sq_sqrt,sq_sqrt,mul_div_cancel₀ _ hg]
  exact ⟨h,analyticAt_const.mul (h₁.comp (f := fun z => g z / g c) h₀),
    fun hn => hg (by rw [← he c,hn];norm_num),he⟩

theorem fold_exists (ha : AnalyticAt ℂ f c) (hd : deriv f c = 0)
    (ht : deriv (deriv f) c ≠ 0) : ∃ u v, Fold f c u v := by
  obtain ⟨g,hg,hc,he⟩ := factor_two ha hd ht
  obtain ⟨h,hh,hn,hs⟩ := square_unit hg hc
  let u (z : ℂ) := (z-c)*h z
  have hu : AnalyticAt ℂ u c := (analyticAt_id.sub analyticAt_const).mul hh
  have hz : u c = 0 := by simp [u]
  have hr : deriv u c ≠ 0 := by
    have H := (((hasDerivAt_id' c).sub_const c).mul hh.differentiableAt.hasDerivAt).deriv
    change deriv u c = _ at H
    simpa [H] using hn
  let v := hu.hasStrictDerivAt.localInverse u (deriv u c) c hr
  have hv : AnalyticAt ℂ v (u c) := hu.analyticAt_localInverse hr
  have hi : ∀ᶠ y in 𝓝 (u c), u (v y) = y := hu.hasStrictDerivAt.eventually_right_inverse hr
  rw [hz] at hv hi
  refine ⟨u,v,hz,hu,hr,hv,hu.hasStrictDerivAt.eventually_left_inverse hr,hi,?_⟩
  filter_upwards [he] with z h'
  unfold u
  rw [h',mul_pow,hs]

end LeanLibrary.BranchTransport
