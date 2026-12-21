module

public import LeanLibrary.ComplexDynamics.OrbitComparison.Samples

/-! Arbitrarily small projected values far up or down a fixed-width substrip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrbitComparison

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z : ℂ → ℂ} {z w a t : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- The extra clearance depends on the horizontal budget, while the
imaginary coordinate has no upper bound. -/
theorem clearance {v : ℂ} {A : ℝ} (b : Range a R D) (c : Rough R n z v)
    (hn : (n:ℝ) ≤ a⁻¹.re) (hD : D ≤ A)
    (hw : 1024 * (A+R+n+1) ≤ a⁻¹.re) (hz : 8*(A+n+1) ≤ |z.im|) :
    v ∈ theta a A := by
  have hn' := Nat.cast_nonneg (α := ℝ) n
  have hb := b.large
  have hr := b.offset
  have ha : Range a (16*A) A := ⟨b.sector,b.size.trans hD,le_rfl,by linarith⟩
  apply interior_safe ha (c.free b hn)
  · have hh := c.vertical 0
    rw [zero_im,sub_zero,abs_zero] at hh
    linarith [abs_im_le_norm v]
  · have hh := c.vertical a⁻¹
    have hl := abs_im_le_norm (v-a⁻¹)
    have hu := abs_re_le_norm (v-a⁻¹)
    rw [sub_im] at hl
    rw [sub_re] at hu
    linarith [b.height,(abs_le.mp hu).1,(abs_le.mp c.x).2]

theorem projected_tail (p : Passage f a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hz : z ∈ wide N) (he : 0 < ε) (hs : ‖a‖ ≤ ε/240)
    (hw : 1024 * (max D (exclusion ε) + R + (index N z:ℝ) + 1) ≤ a⁻¹.re)
    (ht : 8*(max D (exclusion ε) + (index N z:ℝ) + 1) ≤ |z.im|) :
    ‖projected f a W N z‖ < ε := by
  have hi := limit_index hn (index_le N z)
  have hc := (p.chain (slice_strip (index_in hz)) hi).1
  have hu := rough p.control hc
  have hl : (index N z:ℝ) ≤ a⁻¹.re := by
    have h₁ := p.range.large
    have h₂ := p.range.offset
    linarith [le_max_left D (exclusion ε),Nat.cast_nonneg (α := ℝ) (index N z)]
  have hg := clearance p.range hu hl (le_max_left D (exclusion ε)) hw
    (by simpa only [sub_im,natCast_im,sub_zero])
  exact (projection_small p.control.input.nonzero he hs p.control.input.upper
    (theta_mono (le_max_right D (exclusion ε)) hg)).2

theorem index_bounded (hz : z ∈ wide N) (hu : z.re ≤ B) :
    (index N z : ℝ) ≤ B+1 := by
  have hh := (index_in hz).1
  rw [sub_re,natCast_re] at hh
  linarith

theorem shifted_tail (p : Passage f a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (m : Mark f a (projected f a W N) N J t)
    (hz : z ∈ target) (hb : z.re ≤ B) (hN : J + B ≤ N + (1:ℝ))
    (he : 0 < ε) (hs : ‖a‖ ≤ ε/240)
    (hw : 1024 * (max D (exclusion ε) + R + (J+B) + 2) ≤ a⁻¹.re)
    (ht : 8*(max D (exclusion ε) + (J+B) + 2) + (2*J+1) ≤ |z.im|) :
    ‖projected f a W N (t+z)‖ < ε := by
  change 1 ≤ z.re at hz
  have hm := inside m (show 0 ≤ z.re by linarith) (by linarith)
  have h := index_bounded hm (show (t+z).re ≤ J+B by rw [add_re];linarith [m.left])
  apply projected_tail p hn hm he hs (by linarith)
  rw [add_im]
  have hy := abs_sub_abs_le_abs_sub z.im (t.im+z.im)
  rw [show z.im-(t.im+z.im) = -t.im by ring,abs_neg] at hy
  linarith [abs_im_le_norm t,m.bounded]

theorem physical_tail (h : Parametrization f Z) (J : ℕ) (hz : z ∈ target)
    (he : 0 < ε) (ht : 3 / ε ≤ |z.im|) :
    ‖Z (1 + J + z)‖ < ε := by
  have hh := h.ends _ (shifted_right J
    (show z ∈ right from show 0 < z.re by change 1 ≤ z.re at hz; linarith))
  have hl := abs_im_le_norm (1 + (J:ℂ) + z)
  simp only [add_im,one_im,natCast_im,zero_add] at hl
  have ha := (div_le_iff₀ he).mp (ht.trans hl)
  by_contra! hle
  linarith [hh.2,mul_le_mul_of_nonneg_right hle (norm_nonneg (1 + (J:ℂ) + z))]

end LeanLibrary.OrbitComparison
