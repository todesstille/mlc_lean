module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem height_to_rate {w : ℂ} {n : ℕ} (ht : 27/2 + n ≤ height w) : ‖w‖ ≤ rate n := by
  -- BEGIN PROOF
  have hpos : 0 < (27/2 : ℝ) + n := by positivity
  have hb := (height_radius hpos ht).2
  rw [norm_div, norm_neg, Complex.norm_two] at hb
  calc
    ‖w‖ = 2 * (‖w‖ / 2) := by ring
    _ ≤ 2 * (1 / (27/2 + n)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = rate n := by
      unfold rate
      field_simp [hpos.ne', show (27 : ℝ) + 2*n ≠ 0 by positivity]
      ring
  -- END PROOF

end LeanLibrary.CriticalOrbit
