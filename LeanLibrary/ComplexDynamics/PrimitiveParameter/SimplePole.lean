module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem simple_push {c a b b' w : ℂ}
    (hb : a ≠ 0 → b = 2 * a * b') (hw : w ≠ 0)
    (hn : quadraticMap c w ≠ quadraticMap c a) :
    (2*w)^2 * (b' / (quadraticMap c w - quadraticMap c a) -
      b' / (quadraticMap c w - c)) = b / (w - a) + b / (-w - a) := by
  -- BEGIN PROOF
  by_cases ha : a = 0
  · subst a
    simp [quadraticMap_def, div_neg]
  · have hfactor : quadraticMap c w - quadraticMap c a = (w - a) * (w + a) := by
      simp only [quadraticMap_def]
      ring
    have hwa : (w - a) * (w + a) ≠ 0 := hfactor ▸ sub_ne_zero.mpr hn
    obtain ⟨hsub, hadd⟩ := mul_ne_zero_iff.mp hwa
    rw [hfactor, show quadraticMap c w - c = w^2 by simp [quadraticMap_def],
      hb ha, show -w - a = -(w + a) by ring]
    field_simp [hw, hsub, hadd]
    ring
  -- END PROOF

end LeanLibrary.PrimitiveParameter
