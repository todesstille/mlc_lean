module

public import LeanLibrary.ComplexDynamics.SeamTime.Average

/-! Uniform clearance and logarithm branches along the incoming seam. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeamTime

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {p v : ℂ} {F W : ℂ → ℂ}

theorem disk_size (hz : z ∈ strip) (hv : v ∈ closedBall ((R:ℂ)+z) (ρ*weight z))
    (hr : ρ ≤ 1/32) :
    |v.re-R| ≤ 2+(3+|z.im|)/32 ∧ |v.im-z.im| ≤ (3+|z.im|)/32 := by
  have he := mem_closedBall.mp hv
  rw [dist_eq_norm] at he
  have hb : ‖v-((R:ℂ)+z)‖ ≤ (3+|z.im|)/32 := by
    have hu := mul_le_mul_of_nonneg_right hr (weight_pos z).le
    unfold weight at hu he
    linarith [norm_le_abs_re_add_abs_im z,re_strip hz]
  have hl := abs_le.mp ((abs_re_le_norm _).trans hb)
  have ht := (abs_im_le_norm _).trans hb
  simp only [sub_re,add_re,ofReal_re,sub_im,add_im,ofReal_im,zero_add] at hl ht
  exact ⟨abs_le.mpr (by
    constructor <;> linarith [(abs_le.mp (re_strip hz)).1,(abs_le.mp (re_strip hz)).2]),ht⟩

theorem separation (hp : 16 ≤ |R-p.re|) (hi : |p.im| ≤ 2 * |R-p.re|) (hz : z ∈ strip)
    (hv : v ∈ closedBall ((R:ℂ)+z) (ρ*weight z)) (hr : ρ ≤ 1/32) :
    |R-p.re| ≤ 2*‖v-p‖ ∧ 1+|z.im| ≤ 6*‖v-p‖ ∧
      (p.re ≤ R → clear (v-p)) ∧ (R ≤ p.re → clear (p-v)) := by
  obtain ⟨hl,hu⟩ := disk_size hz hv hr
  have h₁ : |R-p.re| ≤ |v.re-p.re| + |v.re-R| := by
    simpa only [sub_sub_sub_cancel_left] using abs_sub (v.re-p.re) (v.re-R)
  have h₂ : |z.im| ≤ |v.im-p.im| + |p.im| + |v.im-z.im| := by
    linarith [abs_sub_abs_le_abs_sub v.im p.im,abs_sub_abs_le_abs_sub z.im v.im,
      abs_sub_comm v.im z.im]
  have he := abs_re_le_norm (v-p)
  have hd := abs_im_le_norm (v-p)
  rw [sub_re] at he
  rw [sub_im] at hd
  refine ⟨by linarith,by linarith,?_,?_⟩
  · intro hn
    rw [abs_of_nonneg (sub_nonneg.mpr hn)] at hi hp
    rw [clear,sub_re,sub_im]
    by_cases ht : 2 < |v.im-p.im|
    · exact .inr ht
    exact .inl (by linarith [(abs_le.mp hl).1])
  · intro hn
    rw [abs_of_nonpos (sub_nonpos.mpr hn)] at hi hp
    rw [clear,sub_re,sub_im,abs_sub_comm p.im]
    by_cases ht : 2 < |v.im-p.im|
    · exact .inr ht
    exact .inl (by linarith [(abs_le.mp hl).2])

structure Incoming (a : ℂ) (R ρ : ℝ) (F W : ℂ → ℂ) : Prop where
  chart : Fundamental F W R ρ
  slope : ρ ≤ 1/32
  angle : sector a
  size : 2*precision ≤ R
  gap : 2*R ≤ a⁻¹.re

theorem Incoming.positive (m : Incoming a R ρ F W) : 16 ≤ R := by
  have ht := m.size
  unfold precision at ht
  linarith

theorem Incoming.spaced (m : Incoming a R ρ F W) : Spaced a 0 R :=
  ⟨m.angle,le_rfl,by linarith [m.positive,le_abs_self R],
    by rw [abs_of_nonneg (by linarith [m.positive] : 0 ≤ R)]; linarith [m.gap,le_abs_self a⁻¹.re]⟩

theorem Incoming.safe (m : Incoming a R ρ F W) (hz : z ∈ strip) :
    Safe a (W z) ∧ 1+|z.im| ≤ 6*‖W z‖ ∧ 1+|z.im| ≤ 6*‖W z-a⁻¹‖ := by
  have ht := m.positive
  have hR : 0 ≤ R := by linarith
  have hg := m.gap
  have hp := m.angle.inverse
  rw [abs_of_nonneg (by linarith : 0 ≤ a⁻¹.re)] at hp
  have hv := m.chart.displacement z hz
  have hl := separation (p := 0) (R := R)
    (by simpa only [zero_re,sub_zero,abs_of_nonneg hR])
    (by simp [abs_nonneg]) hz hv m.slope
  simp only [zero_re,sub_zero,abs_of_nonneg hR] at hl
  have hr := separation (p := a⁻¹) (R := R)
    (by rw [abs_of_nonpos (by linarith : R-a⁻¹.re ≤ 0)]; linarith)
    (by rw [abs_of_nonpos (by linarith : R-a⁻¹.re ≤ 0)]; linarith) hz hv m.slope
  rw [abs_of_nonpos (by linarith : R-a⁻¹.re ≤ 0)] at hr
  refine ⟨⟨?_,by linarith [hl.1,m.size],by linarith [hr.1,m.size],hl.2.2.1 hR,
    hr.2.2.2 (by linarith)⟩,hl.2.1,hr.2.1⟩
  intro n hn _
  obtain ⟨h₁,h₂⟩ := m.spaced.pole n
  have he := (separation (by linarith [le_abs_self R] : 16 ≤ |R-((n:ℂ)/a).re|) h₂ hz hv m.slope).1
  have hu := abs_sub_abs_le_abs_sub ((n:ℂ)/a).re R
  rw [abs_sub_comm] at hu
  have hd : ‖a⁻¹‖ ≤ 32*‖W z-(n:ℂ)/a‖ := by
    linarith [norm_le_abs_re_add_abs_im a⁻¹,pole_large a hn,le_abs_self a⁻¹.re]
  have hm := mul_le_mul_of_nonneg_left hd (norm_nonneg a)
  rw [norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr m.angle.1)] at hm
  linarith

theorem Incoming.rate (m : Incoming a R ρ F W) (hz : z ∈ strip) :
    rate a (W z) ≤ 72*(‖a‖ + 1/(1+z.im^2)) := by
  obtain ⟨_,hl,hr⟩ := m.safe hz
  have he (v : ℂ) (hv : 1+|z.im| ≤ 6*‖v‖) : (‖v‖⁻¹)^2 ≤ 36*(1/(1+z.im^2)) := by
    have hu : 0 < ‖v‖ := by linarith [abs_nonneg z.im]
    field_simp
    nlinarith [sq_abs z.im,abs_nonneg z.im,
      pow_le_pow_left₀ (by positivity : 0 ≤ 1+|z.im|) hv 2]
  unfold LiftDrift.rate
  linarith [he _ hl,he _ hr,norm_nonneg a]

end LeanLibrary.SeamTime
