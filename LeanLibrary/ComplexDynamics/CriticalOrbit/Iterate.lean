module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem height_iterate {h : ℂ → ℂ} {w : ℂ} (hw : w ∈ petal)
    (hi : MapsTo h petal petal)
    (ha : ∀ u ∈ petal, height u + 1 ≤ height (h u)) (n : ℕ) :
    h^[n] w ∈ petal ∧ height w + n ≤ height (h^[n] w) := by
  -- BEGIN PROOF
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    exact ⟨hi ih.1, by linarith [ih.2, ha _ ih.1]⟩
  -- END PROOF

end LeanLibrary.CriticalOrbit
