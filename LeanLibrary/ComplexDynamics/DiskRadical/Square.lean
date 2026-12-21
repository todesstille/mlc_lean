module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem slope_square_root {g F : ℂ → ℂ} {z w : ℂ} (hz : F z ^ 2 = g z) (hw : F w ^ 2 = g w)
    (hn : F w + F z ≠ 0) :
    slope F z w = slope g z w / (F w + F z) := by
  -- BEGIN PROOF
  rcases eq_or_ne w z with rfl | hne
  · simp
  · rw [slope_def_field, slope_def_field, ← hz, ← hw]
    field_simp [hn, sub_ne_zero.mpr hne]
    ring
  -- END PROOF

end LeanLibrary.DiskRadical
