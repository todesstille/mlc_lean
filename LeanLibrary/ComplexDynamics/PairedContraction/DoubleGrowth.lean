module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem growth_double {c : ℂ} {p : ℕ} {z d : ℕ → ℂ}
    (h : Cycle c p z d) (u : ℕ → ℂ) : Growth (cycleCut p z d) (form p z u) := by
  -- BEGIN PROOF
  exact form_bound (z := z) (u := u) (r := fun i => ‖d i‖) (p := p)
    (fun i hi _ _ ht ht' hw => polar_bound ht ht' (norm_pos_iff.mpr (h.regular i hi.le)) hw)
  -- END PROOF

end LeanLibrary.PairedContraction
