module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem physical_segment {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {a y : ℂ} {m k : ℕ}
    (hm : Shift P a y m) (hc : Crossing P k y)
    (hj : ∀ {x : ℂ} {l n : ℕ}, Segment f V x l → Segment f V (f^[l] x) n → Segment f V x (l+n)) :
    Segment f V a (m+k) := by
  -- BEGIN PROOF
  refine hj (fun j hj' ↦ P.domain (hm.2.2 j hj')) ?_
  rw [hm.2.1]
  exact hc.path
  -- END PROOF

end LeanLibrary.ReturnStep
