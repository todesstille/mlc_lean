module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem return_endpoint {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {a y : ℂ} {m : ℕ} (hm : Shift P a y m) (k : ℕ) :
    f^[m+k] a = f^[k] y := by
  -- BEGIN PROOF
  rw [add_comm m k, iterate_add_apply, hm.2.1]
  -- END PROOF

end LeanLibrary.ReturnStep
