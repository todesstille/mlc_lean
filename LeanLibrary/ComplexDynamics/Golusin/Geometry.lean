module

public import LeanLibrary.ComplexDynamics.Golusin.Chart

/-! Explicit disk and oriented half-plane forms of the estimate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

variable {e : ℂ} {d : ℝ}

/-- The inward unit normal is e. -/
def half (e : ℂ) (d : ℝ) := {w : ℂ | d < (w * conj e).re}

def step (e : ℂ) (d : ℝ) (z : ℂ) : ℂ :=
  (2 * ((z * conj e).re - d) : ℝ) * e

theorem half_step (he : ‖e‖ = 1) (hz : z ∈ half e d) : step e d z ≠ 0 := by
  have ht : 0 < (z * conj e).re - d := sub_pos.mpr hz
  exact mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) (norm_ne_zero_iff.mp (by simp [he]))

theorem half_metric (he : ‖e‖ = 1) (hz : z ∈ half e d) :
    ‖w - z‖ < ‖step e d z - (-1) * (w - z)‖ ↔ w ∈ half e d := by
  let u := (z * conj e).re - d
  have hu : 0 < u := sub_pos.mpr hz
  have h : ‖step e d z - (-1) * (w - z)‖^2 - ‖w - z‖^2 =
      4 * u * ((w * conj e).re - d) := by
    rw [neg_one_mul, sub_neg_eq_add, add_comm, ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_add]
    unfold step
    rw [normSq_mul, normSq_eq_norm_sq e, he, normSq_ofReal, map_mul, conj_ofReal,
      mul_comm (↑(2*u):ℂ) (conj e), ← mul_assoc (w-z), sub_mul]
    rw [mul_re _ (↑(2*u) : ℂ), ofReal_re, ofReal_im, sub_re]
    unfold u
    ring
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_pos, h,
    mul_pos_iff_of_pos_left (by positivity : 0 < 4 * u), sub_pos]
  rfl

theorem half_plane (hf : AnalyticOnNhd ℂ f (half e d)) (hi : InjOn f (half e d))
    (he : ‖e‖ = 1) (hz : z ∈ half e d) (hw : w ∈ half e d) (hn : w ≠ z) :
    ∃ L : ℂ, exp L = quotient f z w ∧
      ‖L‖ ≤ cost ((w - z) / (step e d z + (w - z))) 1 := by
  have hp := half_step he hz
  have hb : ‖(-1:ℂ)‖ ≤ 1 := by simp
  have hm : MapsTo (chart z (step e d z) (-1)) (ball 0 1) (half e d) :=
    fun _ ht => (half_metric he hz).mp (chart_maps hp hb ht)
  simpa only [neg_one_mul, sub_neg_eq_add] using
    chart_two_point hf hi hp hb hm hn ((half_metric he hz).mpr hw)

def scale (c : ℂ) (R : ℝ) (z : ℂ) : ℂ := ↑((R ^ 2 - ‖z - c‖ ^ 2) / R)

theorem disk_metric (hz : z ∈ ball c R) :
    ‖w - z‖ < ‖scale c R z - conj (z - c) / (R:ℂ) * (w - z)‖ ↔ w ∈ ball c R := by
  rw [mem_ball, dist_eq_norm] at hz
  have hr := (norm_nonneg _).trans_lt hz
  have h : 0 < R ^ 2 - ‖z-c‖ ^ 2 := sub_pos.mpr (by gcongr)
  have he : scale c R z - conj (z - c) / (R:ℂ) * (w - z) =
      (↑(R^2) - (w-c) * conj (z-c)) / (R:ℂ) := by
    rw [scale, ofReal_div, ofReal_sub, div_mul_eq_mul_div, ← sub_div, ← normSq_eq_norm_sq,
      ← mul_conj]
    ring
  rw [he, norm_div, norm_real, Real.norm_of_nonneg hr.le, lt_div_iff₀ hr,
    ← sq_lt_sq₀ (by positivity) (norm_nonneg _), ← sub_pos]
  have hid : ‖↑(R^2) - (w-c) * conj (z-c)‖^2 - (‖w - z‖ * R)^2 =
      (R^2 - ‖z-c‖^2) * (R^2 - ‖w-c‖^2) := by
    rw [norm_sub_rev (↑(R^2):ℂ), ← normSq_eq_norm_sq, normSq_sub, normSq_mul,
      normSq_conj, normSq_ofReal, conj_ofReal, mul_re _ (↑(R^2):ℂ), ofReal_re, ofReal_im,
      mul_pow, show w-z = (w-c) - (z-c) by abel, ← normSq_eq_norm_sq ((w-c)-(z-c)),
      normSq_sub (w-c) (z-c)]
    simp only [normSq_eq_norm_sq]
    ring
  rw [hid, mul_pos_iff_of_pos_left h, sub_pos, sq_lt_sq₀ (norm_nonneg _) hr.le,
    mem_ball, dist_eq_norm]

theorem disk (hf : AnalyticOnNhd ℂ f (ball c R)) (hi : InjOn f (ball c R))
    (hz : z ∈ ball c R) (hw : w ∈ ball c R) (hn : w ≠ z) :
    ∃ L : ℂ, exp L = quotient f z w ∧
      ‖L‖ ≤ cost ((w - z) / (scale c R z - conj (z - c) / (R:ℂ) * (w - z))) 1 := by
  have hz' := hz
  rw [mem_ball, dist_eq_norm] at hz'
  have hr := (norm_nonneg _).trans_lt hz'
  have hp : scale c R z ≠ 0 :=
    ofReal_ne_zero.mpr (div_ne_zero (sub_pos.mpr (by gcongr)).ne' hr.ne')
  have hb : ‖conj (z - c) / (R:ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_conj, norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]
    exact hz'.le
  have hm : MapsTo (chart z (scale c R z) (conj (z-c) / (R:ℂ))) (ball 0 1) (ball c R) :=
    fun _ ht => (disk_metric hz).mp (chart_maps hp hb ht)
  exact chart_two_point hf hi hp hb hm hn ((disk_metric hz).mpr hw)

end LeanLibrary.Golusin
