module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem real_time {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {a y : ℂ} {m k : ℕ}
    (ha : LeftPoint P a) (hm : Shift P a y m)
    (ht : P.width ≤ (P.coord y).re + k) :
    P.width - 3/2 ≤ ((m+k : ℕ) : ℝ) := by
  -- BEGIN PROOF
  rw [hm.1, add_re, natCast_re] at ht
  push_cast
  linarith [ha.2.2]
  -- END PROOF

end LeanLibrary.ReturnStep
