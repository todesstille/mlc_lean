module

public import LeanLibrary.ComplexDynamics.SchlichtCollapse.Result

/-! Part I §6. Pointed univalent lifts for arbitrary depths in a postcritical-free domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RegularPullbacks

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

theorem pointed_log (ho : IsOpen U) (hs : IsSimplyConnected U) (ha : AnalyticOnNhd ℂ Y U)
    (hn : ∀ z ∈ U, Y z ≠ 0) (hx : x ∈ U) (hw : Complex.exp w = Y x) :
    ∃ B, AnalyticOnNhd ℂ B U ∧ B x = w ∧ ∀ z ∈ U, Complex.exp (B z) = Y z := by
  obtain ⟨l,hc,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs ho ha.continuousOn
    (by rintro ⟨z,hz,hz'⟩; exact hn z hz hz')
  have hl := log_analytic ho hc (ha.differentiableOn.congr he)
  refine ⟨fun z => l z - l x + w,fun z hz => ((hl z hz).sub analyticAt_const).add
      analyticAt_const,by simp,fun z hz => ?_⟩
  rw [Complex.exp_add,Complex.exp_sub,hw,show Complex.exp (l x) = Y x from he hx,
    div_mul_cancel₀ _ (hn _ hx)]
  exact he hz

theorem pointed_root (ho : IsOpen U) (hs : IsSimplyConnected U) (ha : AnalyticOnNhd ℂ Y U)
    (hn : ∀ z ∈ U, Y z ≠ c) (hx : x ∈ U) (hw : quadraticMap c w = Y x) :
    ∃ B, AnalyticOnNhd ℂ B U ∧ B x = w ∧ ∀ z ∈ U, quadraticMap c (B z) = Y z := by
  have hw' : w^2 = Y x - c := eq_sub_of_add_eq hw
  have h₀ : w ≠ 0 := by
    intro he
    apply hn x hx
    apply sub_eq_zero.mp
    rw [← hw',he]
    norm_num
  have hg (z : ℂ) (hz : z ∈ U) : Y z-c ≠ 0 := sub_ne_zero.mpr (hn _ hz)
  have he : Complex.exp (Complex.log w + Complex.log w) = Y x - c := by
    rw [Complex.exp_add,Complex.exp_log h₀,← pow_two,hw']
  obtain ⟨l,hl,hl',he'⟩ := pointed_log ho hs
    (fun z hz => (ha z hz).sub (analyticAt_const (v:=c))) hg hx he
  refine ⟨fun z => Complex.exp (l z / 2),fun z hz =>
    ((hl z hz).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).cexp,?_,?_⟩
  · change Complex.exp (l x/2) = w
    rw [hl',show (Complex.log w + Complex.log w)/2 = Complex.log w by ring,Complex.exp_log h₀]
  · intro z hz
    change Complex.exp (l z / 2)^2 + c = _
    rw [pow_two,← Complex.exp_add,show l z/2 + l z/2 = l z by ring,he' z hz]
    exact sub_add_cancel _ _

end LeanLibrary.RegularPullbacks
