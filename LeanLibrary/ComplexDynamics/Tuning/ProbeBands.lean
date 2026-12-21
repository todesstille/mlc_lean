module

public import LeanLibrary.ComplexDynamics.Tuning.RayLogWindow

/-! Separation of ray probes by angle and depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}


/-- Depth is comparable on the whole probe, with the lower bound
independent of the expansion factor. -/
theorem probe_lower (hu : ‖u‖ = 1) (hd : 2 ≤ D) (ht : 0 < t) (hw : w ∈ unitBall) :
    t/2 < depth (probeArg u D t w) := by
  let a := (radiusRatio D:ℂ) * w
  have ha : ‖a‖ < 1 := by
    have hh := (ratio_bounds hd).2.2
    unfold a
    rw [norm_mul,norm_real,Real.norm_of_nonneg (probe_ratio_pos hd).le]
    exact (mul_le_of_le_one_right (probe_ratio_pos hd).le (mem_ball_zero_iff.mp hw).le).trans_lt hh
  have hn := sub_ne_zero.mpr (show (1:ℂ) ≠ a by
    intro he; rw [← he,norm_one] at ha; exact ha.false)
  have he : 1/2 < (probeMap D w).re := by
    change 1/2 < ((1-a)⁻¹).re
    rw [Complex.inv_re,lt_div_iff₀ (normSq_pos.mpr hn),normSq_sub,normSq_one,one_mul,
      conj_re,sub_re,one_re,normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  rw [depth,probeArg,norm_mul,hu,one_mul,norm_exp,Real.log_exp,neg_mul,neg_re,neg_neg,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  linarith [mul_lt_mul_of_pos_left he ht]

theorem probe_chord (hu : ‖u‖ = 1) (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1)
    (hw : w ∈ unitBall) : dist (probeArg u D t w) u < 2*(t*(2*D)) := by
  have h : ‖-(t:ℂ)*probeMap D w‖ < t*(2*D) := by
    rw [norm_mul,norm_neg,norm_real,Real.norm_of_nonneg ht.le]
    exact mul_lt_mul_of_pos_left (probe_range hd hw).2 ht
  rw [dist_eq_norm,probeArg,← mul_sub_one,norm_mul,hu,one_mul]
  exact (Complex.norm_exp_sub_one_le (h.trans hs).le).trans_lt (by linarith)

def rayDepth (D t : ℝ) (i : ℕ) := t / D^i

theorem rayDepth_pos (hd : 2 ≤ D) (ht : 0 < t) (i : ℕ) : 0 < rayDepth D t i := by
  unfold rayDepth
  have : 0 < D := by linarith
  positivity

theorem rayDepth_step (hd : 2 ≤ D) (t : ℝ) (i : ℕ) :
    D * rayDepth D t (i+1) = rayDepth D t i := by
  have hn : D ≠ 0 := by linarith
  unfold rayDepth
  rw [pow_succ]
  field_simp

theorem rayDepth_le (hd : 2 ≤ D) (ht : 0 < t) {i j : ℕ} (h : i ≤ j) :
    rayDepth D t j ≤ rayDepth D t i := by
  exact div_le_div_of_nonneg_left ht.le (pow_pos (by linarith : 0 < D) i)
    (pow_le_pow_right₀ (by linarith : 1 ≤ D) h)

theorem rayDepth_small (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1)
    (i : ℕ) : rayDepth D t i * (2*D) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show rayDepth D t i ≤ t from
    by simpa [rayDepth] using rayDepth_le hd ht (Nat.zero_le i)) (by linarith)) hs

theorem rayDepth_limit (hd : 2 ≤ D) (ht : 0 < t) :
    Tendsto (rayDepth D t) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun i => rayDepth_pos hd ht i⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by linarith))

theorem probe_gap (hd : 2 ≤ D) (ht : 0 < t) (hij : i < j) (he : i % 4 = j % 4) :
    rayDepth D t j * (2*D) ≤ rayDepth D t i / 2 := by
  have hh : i+3 ≤ j := by omega
  have hp := rayDepth_le hd ht hh
  refine (mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 2*D)).trans ?_
  have hd' : 0 < D := by linarith
  rw [rayDepth,rayDepth,pow_add]
  field_simp
  nlinarith

theorem probe_index (hd : 2 ≤ D) (ht : 0 < t) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : i % 4 = j % 4) (hz : z ∈ unitBall) (hw : w ∈ unitBall)
    (hq : probeArg u D (rayDepth D t i) z = probeArg v D (rayDepth D t j) w) : i = j := by
  have hp := probe_lower hu hd (rayDepth_pos hd ht i) hz
  have hp' := (probe_depth hu hd (rayDepth_pos hd ht i) hz).2
  rw [hq] at hp hp'
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((probe_gap hd ht h he).not_gt
      (hp.trans (probe_depth hv hd (rayDepth_pos hd ht j) hw).2))
  · exact h
  · exact False.elim ((probe_gap hd ht h he.symm).not_gt
      ((probe_lower hv hd (rayDepth_pos hd ht j) hw).trans hp'))

end LeanLibrary.Tuning
