module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem polar_push {c a b b' w : ℂ}
    (ha : a ≠ 0) (hb : b' = b / (2 * a) - 1 / (2 * a^2))
    (hw : w ≠ 0) (hn : quadraticMap c w ≠ quadraticMap c a) :
    (2 * w)^2 * (polar (quadraticMap c a) b' (quadraticMap c w) -
      b' / (quadraticMap c w - c)) = polar a b w + polar a b (-w) := by
  -- BEGIN PROOF
  have hdiff : quadraticMap c w - quadraticMap c a = (w - a) * (w + a) := by
    rw [quadraticMap_def, quadraticMap_def]
    ring
  have hsq : quadraticMap c w - c = w ^ 2 := by
    rw [quadraticMap_def, add_sub_cancel_right]
  have hprod : (w - a) * (w + a) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hn
  have hminus : w - a ≠ 0 := (mul_ne_zero_iff.mp hprod).1
  have hplus : w + a ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  rw [hb, polar, polar, polar, hdiff, hsq, show -w - a = -(w + a) by ring]
  field_simp [ha, hw, hminus, hplus]
  ring
  -- END PROOF

end LeanLibrary.MultiplierRegularity
