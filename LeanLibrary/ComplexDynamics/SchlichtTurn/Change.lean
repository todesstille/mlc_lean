module

public import LeanLibrary.ComplexDynamics.SchlichtTurn.Log

/-! SchlichtTurn — Change. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtTurn

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds LeanLibrary.RegularPullbacks
variable {x y z a b : ℂ} {B H : ℂ → ℂ} {F : ℝ → ℂ} {X Y R r : ℝ}

theorem match_path {S : Set ℂ} (h : ContinuousOn H S)
    (he : ∀ z ∈ S, Complex.exp (H z) = z)
    (hf : ContinuousOn F (Icc X Y)) (hxy : X ≤ Y)
    (hs : ∀ t ∈ Icc X Y, Complex.exp (F t) ∈ S) :
    F Y-F X = H (Complex.exp (F Y)) - H (Complex.exp (F X)) := by
  let D := fun t => H (Complex.exp (F t))
  have hd : ContinuousOn D (Icc X Y) := h.comp hf.cexp hs
  have hb (t) (ht : t ∈ Icc X Y) : Complex.exp (D t) = Complex.exp (F t) :=
    he _ (hs t ht)
  have hc : ContinuousOn (fun t => D t - D X + F X) (Icc X Y) :=
    (hd.sub continuousOn_const).add continuousOn_const
  have hu : EqOn F (fun t => D t - D X + F X) (Icc X Y) := by
    refine Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hf hc ?_
      (left_mem_Icc.mpr hxy) (by simp)
    intro t ht
    apply Subtype.ext
    change Complex.exp (F t) = Complex.exp (D t-D X+F X)
    rw [Complex.exp_add,Complex.exp_sub,hb _ ht,hb _ (left_mem_Icc.mpr hxy),
      div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  exact sub_eq_iff_eq_add.mpr (hu (right_mem_Icc.mpr hxy))

theorem small_log_change {s : ℝ} (h : ContinuousOn H (closedBall x s))
    (he : ∀ z ∈ closedBall x s, Complex.exp (H z) = z) (hs : 0 ≤ s)
    (hy : y ∈ closedBall x s) : |(H y - H x).im| ≤ Real.pi := by
  have hx : x ∈ closedBall x s := mem_closedBall_self hs
  have hl : s < ‖x‖ := by
    by_contra! hh
    have hz : (0:ℂ) ∈ closedBall x s := by simpa [mem_closedBall] using hh
    exact Complex.exp_ne_zero _ (he _ hz)
  have hm := norm_pos_iff.mp (hs.trans_lt hl)
  have ht (z) (hz : z ∈ closedBall x s) : Complex.exp (H z-H x) ∈ slitPlane := by
    rw [Complex.exp_sub,he z hz,he x hx]
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,div_sub_one hm,norm_div,div_lt_one (norm_pos_iff.mpr hm),
      ← dist_eq_norm]
    exact lt_of_le_of_lt hz hl
  have hc := h.sub (continuousOn_const (c := H x))
  have hk := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn
    (convex_closedBall x s).isPreconnected hc (hc.cexp.clog ht)
    (fun z _ => Subtype.ext (Complex.exp_log (Complex.exp_ne_zero (H z-H x))).symm)
    hx (by simp)
  have hh : H y-H x = Complex.log (Complex.exp (H y-H x)) := hk hy
  rw [hh,Complex.log_im]
  exact Complex.abs_arg_le_pi _

end LeanLibrary.SchlichtTurn
