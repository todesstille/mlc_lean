module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Defs

public section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem shift_continuous {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {a y : ℂ} {m : ℕ} (hm : Shift P a y m)
    (ha : AnalyticAt ℂ (f^[m]) a) : Tendsto (f^[m]) (𝓝 a) (𝓝 y) := by
  -- BEGIN PROOF
  rw [← hm.2.1]
  exact ha.continuousAt
  -- END PROOF

end LeanLibrary.TransitionGerm
