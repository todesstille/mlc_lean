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

theorem dist_forces_equal {M : ℝ} {a b : ℂ} (hm : 0 < M)
    (he : ∀ k : ℕ, 4 < (k:ℝ) → dist a b ≤ 8*M/(k:ℝ)) : a = b := by
  -- BEGIN PROOF
  by_contra hn
  have hd := dist_pos.mpr hn
  have hpos : 0 < 8 * M / dist a b := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (4 + 8 * M / dist a b)
  have hk4 : 4 < (k : ℝ) := by linarith
  have hk0 : 0 < (k : ℝ) := by linarith
  have hl : 8 * M < (k : ℝ) * dist a b := (div_lt_iff₀ hd).mp (by linarith)
  have hu := (le_div_iff₀ hk0).mp (he k hk4)
  rw [mul_comm (k : ℝ) (dist a b)] at hl
  exact hl.not_ge hu
  -- END PROOF

end LeanLibrary.ImmediateCriticalValue
