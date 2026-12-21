module

public import LeanLibrary.ComplexDynamics.FirstBadScale.Defs

public section

namespace LeanLibrary.FirstBadScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding

theorem clipped_pair {g : ℂ → ℂ} {ε T t s : ℝ} {u : ℂ} (h : FirstArc g ε T u t s)
    (he : 0 < ε) {w : ℂ} (hw : ‖w‖ = 1) {a b : ℝ} (ha : a ∈ Icc t s) (hb : b ∈ Icc t s) :
    dist (dynRay g w (min (2*a) s)) (dynRay g w (min (2*b) s)) ≤ ε := by
  -- BEGIN PROOF
  have ha' : 2 * t ≤ 2 * a := mul_le_mul_of_nonneg_left ha.1 (by norm_num)
  have hb' : 2 * t ≤ 2 * b := mul_le_mul_of_nonneg_left hb.1 (by norm_num)
  rcases le_total (2 * t) s with hs | hs
  · have hlowA := le_min ha' hs
    have hlowB := le_min hb' hs
    have hhighA := (min_le_right (2 * a) s).trans_lt h.bound
    have hhighB := (min_le_right (2 * b) s).trans_lt h.bound
    rcases le_total (min (2 * a) s) (min (2 * b) s) with hab | hba
    · exact h.good w hw _ _ hlowA hab hhighB
    · rw [dist_comm]
      exact h.good w hw _ _ hlowB hba hhighA
  · rw [min_eq_right (hs.trans ha'), min_eq_right (hs.trans hb'), dist_self]
    exact he.le
  -- END PROOF

end LeanLibrary.FirstBadScale
