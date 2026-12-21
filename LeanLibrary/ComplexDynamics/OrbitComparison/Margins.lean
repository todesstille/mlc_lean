module

public import LeanLibrary.ComplexDynamics.OrbitComparison.Uniform

/-! Uniform smallness far from both ends of a long strip. -/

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

open LeanLibrary.LiftDrift LeanLibrary.LiftSeam LeanLibrary.AbelSeam

/-- The extra right margin may be chosen after fixing the starting chart. -/
theorem clear_right {A : ℝ} {u : ℕ → ℂ}
    (m : Control h a R ρ W) (c : Chain h a W z u n) (b : Range a R D)
    (ha : 512*A ≤ a⁻¹.re)
    (hn : (n:ℝ)+reserve R A ≤ a⁻¹.re) (hv : 1 ≤ ‖u n-a⁻¹‖) :
    2*A ≤ ‖u n-a⁻¹‖ := by
  by_contra! h
  have hn' : (n:ℝ) ≤ a⁻¹.re := by linarith [reserve_pos R A]
  have hx := abs_im_le_norm (u n-a⁻¹)
  have hy := (rough m c).vertical a⁻¹
  rw [sub_im] at hx
  have he : a⁻¹.re ≤ ‖a⁻¹‖ := (le_abs_self _).trans (abs_re_le_norm _)
  have ht : |z.im| * ‖a‖ ≤ 6 := by
    have hu : |z.im| ≤ 6*‖a⁻¹‖ := by linarith [b.height,b.large]
    have hl := mul_le_mul_of_nonneg_right hu (norm_nonneg a)
    rwa [mul_assoc,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr b.sector.1),mul_one] at hl
  have hu := near_period_time (coefficient_bound m.input) hv (by linarith [b.large])
  have ht' := m.absolute_time c hn' ht
  have hl := (abs_le.mp ((abs_re_le_norm _).trans hu)).1
  have hr := (abs_le.mp ((abs_re_le_norm _).trans ht')).2
  have hs := (abs_le.mp (abs_re_le_norm (u n-a⁻¹))).1
  simp only [sub_re,add_re,natCast_re] at hl hr hs
  have hb : 4*A + surcharge + totalBound + startBound R + 3 ≤ reserve R A := le_max_right _ _
  linarith [(abs_le.mp (re_strip c.mem)).2]

theorem clear_left {A : ℝ} {v : ℂ} (b : Range a R D)
    (c : Rough R n z v) (hn : 4*A ≤ (n:ℝ)) : 2*A ≤ ‖v‖ := by
  have ht := c.vertical 0
  simp only [zero_im,sub_zero,abs_zero] at ht
  linarith [(abs_le.mp c.x).1,b.offset,b.large,abs_im_le_norm v,le_abs_self v.re,
    abs_re_le_norm v,Nat.cast_nonneg (α := ℝ) n]

theorem projected_core {A : ℝ} (p : Passage f a D R ρ W) (hz : z ∈ wide N)
    (he : 0 < ε) (hs : ‖a‖ ≤ ε/240) (hD : D ≤ A) (heA : exclusion ε ≤ A)
    (ha : 512*A ≤ a⁻¹.re) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hn' : (N:ℝ)+reserve R A ≤ a⁻¹.re) (hi : 4*A ≤ (index N z:ℝ)) :
    ‖projected f a W N z‖ < ε := by
  have ht := limit_index hn (index_le N z)
  obtain ⟨c,_,_,hl⟩ := p.chain (slice_strip (index_in hz)) ht
  have r := rough p.control c
  have h := p.range
  have hb : Range a (16*A) A := ⟨h.sector,h.size.trans hD,le_rfl,by linarith⟩
  have hr := clear_right p.control c h ha (limit_index hn' (index_le N z)) (by linarith [h.large])
  have hg := interior_safe hb (r.free h (by linarith [reserve_pos R D])) (clear_left h r hi) hr
  exact (projection_small p.control.input.nonzero he hs p.control.input.upper
    (theta_mono heA hg)).2

theorem deep_index (m : Mark f a Y N J t) (hz : z ∈ target)
    (hu : (J:ℝ)+z.re ≤ N+1) : z.re-2 ≤ (index N (t+z) : ℝ) := by
  have hv := (index_in (inside m (show 0 ≤ z.re from
    zero_le_one.trans (show 1 ≤ z.re from hz)) hu)).2
  rw [sub_re,add_re,natCast_re] at hv
  linarith [m.inside.1]

theorem physical_core (h : Parametrization f Z) (J : ℕ) (hz : z ∈ target)
    (he : 0 < ε) (ht : 3 / ε ≤ z.re) :
    ‖Z (1 + J + z)‖ < ε := by
  have hh := h.ends _ (shifted_right J
    (show z ∈ right from show 0 < z.re by change 1 ≤ z.re at hz; linarith))
  have hl := (le_abs_self _).trans (abs_re_le_norm (1 + (J:ℂ) + z))
  simp only [add_re,one_re,natCast_re] at hl
  have ha := (div_le_iff₀ he).mp (ht.trans (show z.re ≤ ‖1 + (J:ℂ) + z‖ by
    linarith [Nat.cast_nonneg (α := ℝ) J]))
  by_contra! hle
  linarith [hh.2,mul_le_mul_of_nonneg_right hle (norm_nonneg (1 + (J:ℂ) + z))]

end LeanLibrary.OrbitComparison
