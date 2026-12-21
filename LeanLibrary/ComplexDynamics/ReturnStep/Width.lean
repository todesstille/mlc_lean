module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem period_lower {W q C : ℝ} {n : ℕ} (hw : q-C ≤ W) (hn : W - 3/2 ≤ n) :
    q - (C+3/2) ≤ n := by
  -- BEGIN PROOF
  linarith
  -- END PROOF

end LeanLibrary.ReturnStep
