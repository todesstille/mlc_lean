module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem left_nonzero {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {x : ℂ} (hl : LeftPoint P x) : x ≠ 0 := by
  -- BEGIN PROOF
  rintro rfl
  exact P.excludes hl.1
  -- END PROOF

end LeanLibrary.ReturnStep
