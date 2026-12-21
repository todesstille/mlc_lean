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

theorem segment_analytic {f : ℂ → ℂ} {V : Set ℂ} {n : ℕ} {a : ℂ} (ha : AnalyticOnNhd ℂ f V) (hs : Segment f V a n) :
    AnalyticAt ℂ (f^[n]) a := by
  -- BEGIN PROOF
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    have hprev : Segment f V a n := fun j hj ↦ hs j (Nat.le_succ_of_le hj)
    exact (ha _ (hprev n le_rfl)).comp (ih hprev)
  -- END PROOF

end LeanLibrary.TransitionGerm
