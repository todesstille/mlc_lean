module

public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Defs

public section

namespace LeanLibrary.ImmediateCriticalValue

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback

theorem lift_contraction {R M : ℝ} {A : Set ℂ} {P f : ℂ → ℂ}
    (ht : ThroughRegion R A P f) (hm : 0 < M) (hb : ∀ a ∈ A, ∀ b ∈ A, b ∈ closedBall a (2*M))
    {z y : ℂ} (hz : z ∈ halfDomain R) (hy : y ∈ halfDomain R)
    {k : ℕ} (hk : 4 < (k:ℝ)) (hi : ball (P z) ((k:ℝ)/2) ⊆ halfDomain R)
    (hd : dist (P y) (P z) < 2) : dist (f y) (f z) ≤ 8*M/(k:ℝ) := by
  -- BEGIN PROOF
  obtain ⟨H, hH, hA, he⟩ := ht
  have hk0 : 0 < (k : ℝ) := by linarith
  have hz' := hi (mem_ball_self (half_pos hk0))
  have hmap : MapsTo H (ball (P z) ((k : ℝ) / 2)) (closedBall (H (P z)) (2 * M)) :=
    fun w hw => hb (H (P z)) (hA hz') (H w) (hA (hi hw))
  have hy' : P y ∈ ball (P z) ((k : ℝ) / 2) := mem_ball.mpr (by linarith)
  rw [← he y hy, ← he z hz]
  calc
    dist (H (P y)) (H (P z)) ≤ (2 * M) / ((k : ℝ) / 2) * dist (P y) (P z) :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball (hH.mono hi) hmap hy'
    _ ≤ (2 * M) / ((k : ℝ) / 2) * 2 :=
      mul_le_mul_of_nonneg_left hd.le (by positivity)
    _ = 8 * M / (k : ℝ) := by
      field_simp [hk0.ne']
      <;> ring
  -- END PROOF

end LeanLibrary.ImmediateCriticalValue
