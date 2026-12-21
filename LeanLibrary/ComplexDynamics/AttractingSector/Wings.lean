module

public import LeanLibrary.ComplexDynamics.TiltedFatou.Result

/-! The exterior sector with vertex at the marked critical value. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AttractingSector

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.TiltedFatou
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

/-- Closed supporting half-plane with the edge passing through 27. -/
def wing (e : ℂ) := {z : ℂ | (27 * conj e).re ≤ (z * conj e).re}

def sector := wing upper ∪ wing (conj upper)

def inner := wing upper ∩ wing (conj upper)

theorem wing_closed (e : ℂ) : IsClosed (wing e) :=
  isClosed_le continuous_const (continuous_re.comp (continuous_id.mul continuous_const))

theorem sector_closed : IsClosed sector := (wing_closed _).union (wing_closed _)

theorem wing_convex (e : ℂ) : Convex ℝ (wing e) := projection_convex e _

theorem wing_deep (he : Direction e) : wing e ⊆ deep e := by
  intro z hz
  change (27 * conj e).re ≤ (z * conj e).re at hz
  change 23.38 ≤ (z * conj e).re
  have hh : (27 * conj e).re = 27 * e.re := by norm_num
  linarith [he.lo]

theorem wing_coord (hg : Tilted f g) (he : Direction e) :
    AnalyticOnNhd ℂ g (wing e) :=
  (hg.abel he).analyticOnNhd.mono ((wing_deep he).trans (deep_inside e))

theorem sector_coord (hg : Tilted f g) : AnalyticOnNhd ℂ g sector := by
  rintro z (h|h)
  · exact wing_coord hg upper_direction z h
  · exact wing_coord hg lower_direction z h

theorem vertex (e : ℂ) : (27:ℂ) ∈ wing e := by simp [wing]

theorem upper_iff : z ∈ wing upper ↔ 0 ≤ (z-27).re * upper.re + (z-27).im / 2 := by
  change (27 * conj upper).re ≤ (z * conj upper).re ↔ _
  rw [← sub_nonneg,← sub_re,← sub_mul,mul_re,conj_re,conj_im,upper_im]
  constructor <;> intro h <;> linarith

theorem lower_iff : z ∈ wing (conj upper) ↔ 0 ≤ (z-27).re * upper.re - (z-27).im / 2 := by
  change (27 * conj (conj upper)).re ≤ (z * conj (conj upper)).re ↔ _
  rw [← sub_nonneg,← sub_re,← sub_mul,starRingEnd_self_apply,mul_re,upper_im]
  constructor <;> intro h <;> linarith

theorem wedge_narrow {x y : ℝ} (h : 0 ≤ x * upper.re + y / 2)
    (k : x * upper.re - y / 2 < 0) : 0 < y ∧ |x| ≤ 0.58 * y := by
  have hy : 0 < y := by linarith
  have hu : 0 < upper.re := by linarith [upper_direction.lo]
  refine ⟨hy,abs_le.mpr ⟨?_,?_⟩⟩
  · apply le_of_mul_le_mul_right _ hu
    linarith [mul_le_mul_of_nonneg_right upper_direction.lo hy.le]
  · apply le_of_mul_le_mul_right _ hu
    linarith [mul_le_mul_of_nonneg_right upper_direction.lo hy.le]

theorem left_upper (hz : z ∈ wing upper) (hn : z ∉ wing (conj upper)) :
    0 < (z-27).im ∧ |(z-27).re| ≤ 0.58 * (z-27).im :=
  wedge_narrow (upper_iff.mp hz) (lt_of_not_ge (mt lower_iff.mpr hn))

theorem left_lower (hz : z ∈ wing (conj upper)) (hn : z ∉ wing upper) :
    0 < -(z-27).im ∧ |(z-27).re| ≤ 0.58 * (-(z-27).im) := by
  apply wedge_narrow
  · linarith [lower_iff.mp hz]
  · linarith [lt_of_not_ge (mt upper_iff.mpr hn)]

theorem norm_vertical {x : ℂ} {a : ℝ} (ha : 0 < a) (hv : |x.re| ≤ 0.58 * a)
    (hi : |x.im| = a) : ‖x‖ ≤ 1.16 * a := by
  have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hv
  rw [sq_abs] at hh
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),← normSq_eq_norm_sq,normSq_apply,
    ← sq x.im,← sq_abs x.im,hi]
  nlinarith

end LeanLibrary.AttractingSector
