module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem residual_bound {z : ℂ} (hz : ‖z‖ ≤ 1/10) : ‖residual z‖ ≤ 23 := by
  -- BEGIN PROOF
  have h₂ := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg z) hz 3
  calc
    ‖residual z‖ ≤ (‖(20 : ℂ)‖ + ‖15*z‖) + ‖6*z^2‖ + ‖(3/4 : ℂ)*z^3‖ := by
      unfold residual
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ = 20 + 15*‖z‖ + 6*‖z‖^2 + 3/4*‖z‖^3 := by
      simp only [norm_mul, Complex.norm_pow, norm_div]
      norm_num
    _ ≤ 23 := by linarith only [hz, h₂, h₃]
  -- END PROOF

end LeanLibrary.CriticalPetal
