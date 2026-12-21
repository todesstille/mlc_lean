module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem shift_unique {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) {a y : ℂ} {m n : ℕ}
    (hm : Shift P a y m) (hn : Shift P a y n) : m = n := by
  -- BEGIN PROOF
  have he : (m : ℂ) = n := add_left_cancel (hm.1.symm.trans hn.1)
  exact_mod_cast he
  -- END PROOF

end LeanLibrary.PetalProjection
