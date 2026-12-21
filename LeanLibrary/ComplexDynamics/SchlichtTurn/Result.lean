module

public import LeanLibrary.ComplexDynamics.SchlichtTurn.Change

/-! SchlichtTurn — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtTurn

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds LeanLibrary.RegularPullbacks
variable {x y z a b : ℂ} {B H : ℂ → ℂ} {F : ℝ → ℂ} {X Y R r : ℝ}

theorem radius_control (h : Disk B 0 R) (hx : ‖x‖+r ≤ R) (hr : 0 < r)
    (hy : dist y x ≤ r/2)
    (hd : 16*dist (B y) (B x) < dist (B 0) (B x)) :
    closedBall x (dist y x) ⊆ near B R x := by
  have hs : ball x r ⊆ ball (0:ℂ) R := by
    intro w hw
    rw [mem_ball_zero_iff,← dist_zero_right]
    exact (dist_triangle w x 0).trans_lt ((add_lt_add_left (mem_ball.mp hw) _).trans_le
      (by rw [dist_zero_right];linarith))
  have hg : Disk B x r := ⟨hr,h.analytic.mono hs,h.injective.mono hs⟩
  intro z hz
  have hl := mem_closedBall.mp hz
  have ht := hl.trans hy
  refine ⟨hs (mem_ball.mpr (ht.trans_lt (half_lt_self hr))),?_⟩
  change dist (B z) (B x) < _
  linarith [(hg.radial hy).1,(hg.radial ht).2,
    mul_le_mul_of_nonneg_left hl (norm_nonneg (deriv B x))]

/-- A path covering a full turn cannot stay too close to its initial
image under a univalent map. It suffices that the two endpoints are
close relative to the available radius in the source disk. -/
theorem turn (h : Disk B 0 R) (hf : ContinuousOn F (Icc X Y)) (hxy : X ≤ Y)
    (hs : ∀ t ∈ Icc X Y, ‖Complex.exp (F t)‖ < R)
    (hx : ‖Complex.exp (F X)‖+r ≤ R) (hr : 0 < r)
    (hy : dist (Complex.exp (F Y)) (Complex.exp (F X)) ≤ r/2)
    (ht : Real.pi < |(F Y-F X).im|) {d : ℝ}
    (hb : ∀ t ∈ Icc X Y, dist (B (Complex.exp (F t))) (B (Complex.exp (F X))) ≤ d) :
    dist (B 0) (B (Complex.exp (F X))) ≤ 16*d := by
  by_contra! hh
  have hd := hb Y (right_mem_Icc.mpr hxy)
  have he := radius_control h hx hr hy (by linarith : 16*dist (B (Complex.exp (F Y)))
    (B (Complex.exp (F X))) < dist (B 0) (B (Complex.exp (F X))))
  obtain ⟨H,hH,hH'⟩ := log_near (x := Complex.exp (F X)) h
  have hc : ∀ t ∈ Icc X Y, Complex.exp (F t) ∈ near B R (Complex.exp (F X)) := by
    intro t h₁
    refine ⟨mem_ball_zero_iff.mpr (hs t h₁),mem_ball.mpr ?_⟩
    linarith [hb t h₁,dist_nonneg (x := B (Complex.exp (F Y))) (y := B (Complex.exp (F X)))]
  rw [match_path hH hH' hf hxy hc] at ht
  exact ht.not_ge (small_log_change (hH.mono he) (fun _ hz => hH' _ (he hz))
    dist_nonneg (mem_closedBall.mpr le_rfl))

end LeanLibrary.SchlichtTurn
