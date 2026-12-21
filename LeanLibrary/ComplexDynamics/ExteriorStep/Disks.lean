module

public import LeanLibrary.ComplexDynamics.ExteriorStep.Univalent

/-! Image disks with a shifted pole for the displacement at infinity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStep

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

variable {e : ℂ} {s : ℝ}

/-- Inversion of a half-plane bounds a pole by a disk tangent to zero. -/
theorem pole_disk (hu : ‖e‖ = 1) (hs : 0 ≤ s)
    (hz : 49 ≤ 2 * s * (z * conj e).re) : ‖49 / z - s * conj e‖ ≤ s := by
  by_cases hn : z = 0
  · norm_num [hn] at hz
  rw [← mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hn), ← norm_mul, sub_mul,
    div_mul_cancel₀ _ hn, mul_assoc, mul_comm (conj e), ← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hs (norm_nonneg _)), norm_sub_rev, ← normSq_eq_norm_sq]
  rw [normSq_sub,normSq_mul,normSq_mul,normSq_conj,normSq_ofReal,normSq_eq_norm_sq,
    normSq_eq_norm_sq,hu,show normSq (49:ℂ) = 49^2 by norm_num [normSq_eq_norm_sq],
    map_ofNat, mul_re _ 49, mul_re (s:ℂ)]
  norm_num only [ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  nlinarith

def center (e : ℂ) (s : ℝ) : ℂ := 9.82 + s * conj e

theorem step_error (h : Represents f φ) (hz : 12.5 ≤ ‖z‖) {a b : ℝ}
    (hs : 0 ≤ s) (hu : ‖e‖ = 1)
    (hp : 49 ≤ 2 * s * ((source φ z - 3.25) * conj e).re)
    (ha : ‖Q (source φ z) - source φ z - 10 - 49 / (source φ z - 3.25)‖ ≤ a)
    (hb : ‖z - source φ z - shift φ‖ ≤ b) :
    ‖F f z - z - center e s‖ ≤ a + s + b + 2.28 := by
  have he : F f z - z - center e s =
      (Q (source φ z) - source φ z - 10 - 49 / (source φ z - 3.25)) +
      (49 / (source φ z - 3.25) - s * conj e) -
      (z - source φ z - shift φ) - (shift φ - 0.18) := by
    rw [normal_form h hz,center]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ha (pole_disk hu hs hp))) hb)) (shift_bound h.normal))

theorem projected_pole (he : Direction e) (u : ℂ) :
    (u * conj e).re - 2.818 ≤ ((u - 3.25) * conj e).re := by
  rw [sub_mul,sub_re,show ((3.25:ℂ) * conj e).re = 3.25 * e.re by norm_num]
  linarith [he.hi]

theorem near_disk (h : Represents f φ) (he : Direction e)
    (hz : 12.5 ≤ (z * conj e).re) : ‖F f z - z - center e 3.46‖ ≤ 6.2 := by
  have hn := hz.trans (proj_norm e he.unit z)
  have hc := (half_near h.normal he.unit he.hi hz).le
  have hp := projected_pole he (source φ z)
  exact (step_error h hn (by norm_num : (0:ℝ) ≤ 3.46) he.unit (by linarith)
    (outer_model (hc.trans (proj_norm e he.unit _))).2 (source_near h.normal hn)).trans
      (by norm_num)

theorem far_disk (h : Represents f φ) (he : Direction e)
    (hz : 23.38 ≤ (z * conj e).re) : ‖F f z - z - center e 1.36‖ ≤ 3.732 := by
  have hn := hz.trans (proj_norm e he.unit z)
  have hc := (half_far h.normal he.unit he.hi hz).le
  have hp := projected_pole he (source φ z)
  exact (step_error h (by linarith) (by norm_num : (0:ℝ) ≤ 1.36) he.unit (by linarith)
    (inner_model (hc.trans (proj_norm e he.unit _))).2 (source_far h.normal hn)).trans
      (by norm_num)

end LeanLibrary.ExteriorStep
