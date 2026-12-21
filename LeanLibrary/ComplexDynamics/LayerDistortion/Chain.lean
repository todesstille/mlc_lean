module

public import LeanLibrary.ComplexDynamics.ModelLayers.Result

/-! Interior area disks and distortion along a segment of bounded relative length. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LayerDistortion

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.SchlichtDiskBounds LeanLibrary.PeriodTiles
variable {x y z : ℂ} {f : ℂ → ℂ} {U W : Set ℂ} {r : ℝ} {k : ℕ}

/-- Interior round disks available to pay for each local oscillation. -/
def patch (f : ℂ → ℂ) (x : ℂ) (r : ℝ) := ball (f x) (r*‖deriv f x‖/4)

theorem covered (h : Disk f x r) : patch f x r ⊆ f '' ball x r :=
  fun _ hz => MovingMark.disk_cover ⟨h.pos,h.analytic,h.injective⟩
    (by rw [← dist_eq_norm];exact hz)

theorem area_patch (h : Disk f x r) :
    area (patch f x r) = (r*‖deriv f x‖/4)^2 * Real.pi := by
  have hr := h.pos
  have ht : 0 ≤ r*‖deriv f x‖/4 := by positivity
  simp [area,patch,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ht]

theorem patch_lower (h : Disk f x r) : (r*‖deriv f x‖)^2 ≤ 16*area (patch f x r) := by
  rw [area_patch h]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
    (sq_nonneg (r*‖deriv f x‖/4))]

/-- Every center in the same convex set admits a disk of the same
size. There is no global injectivity assumption. -/
theorem chain (hc : Convex ℝ U) (h : ∀ a ∈ U, Disk f a r)
    (hx : x ∈ U) (hy : y ∈ U) (hd : dist x y ≤ 2^k*(r/2)) :
    ‖deriv f y‖ ≤ 17^(2^k:ℕ) * ‖deriv f x‖ := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero,one_mul,pow_one] at hd ⊢
    rw [dist_comm] at hd
    exact (div_le_iff₀ (h x hx).center).mp ((h x hx).ratio hd).2.1
  | succ k ih =>
    let z := midpoint ℝ x y
    have hz : z ∈ U := hc.segment_subset hx hy (midpoint_mem_segment ..)
    rw [pow_succ] at hd
    have h₁ : dist x z ≤ 2^k*(r/2) := by
      unfold z;rw [dist_left_midpoint];norm_num;linarith
    have h₂ : dist z y ≤ 2^k*(r/2) := by
      unfold z;rw [dist_midpoint_right];norm_num;linarith
    refine (ih hz hy h₂).trans ?_
    rw [pow_succ,Nat.mul_two,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hx hz h₁) (by positivity)

theorem segment_bound (hc : Convex ℝ U) (h : ∀ a ∈ U, Disk f a r)
    (hx : x ∈ U) (hy : y ∈ U) (hd : dist x y ≤ 2^k*(r/2)) :
    dist (f y) (f x) ≤ 17^(2^k:ℕ) * ‖deriv f x‖ * dist x y := by
  have hs := hc.segment_subset hx hy
  have hh : segment ℝ x y ⊆ closedBall x (dist x y) :=
    (convex_closedBall ..).segment_subset (mem_closedBall_self dist_nonneg)
      (by rw [mem_closedBall,dist_comm])
  rw [dist_comm x y,dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => ((h z (hs hz)).analytic _ (mem_ball_self (h _ (hs hz)).pos)).differentiableAt)
    (fun z hz => chain hc h hx (hs hz) ((dist_comm ..).trans_le ((mem_closedBall.mp (hh hz)).trans hd)))
    (convex_segment x y) (left_mem_segment ..) (right_mem_segment ..)

end LeanLibrary.LayerDistortion
