module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Defs

public section

namespace LeanLibrary.PeriodicLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem last_transition {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {k n : ℕ}
    (hr : AnalyticRestriction P k R U) (h : Returns R U x (n+1)) :
    ∃ y, Crossing P k y ∧ project P y = R^[n] x ∧ CommutesAt P R k y ∧
      project P (f^[k] y) = x := by
  -- BEGIN PROOF
  obtain ⟨y, hc, hp, hg⟩ := edge_from_restriction hr (h.orbit n (Nat.lt_succ_self n))
  refine ⟨y, hc, hp, hg, ?_⟩
  rw [commutes_point hg, hp]
  exact (iterate_succ_apply' (f := R) n x).symm.trans h.closed
  -- END PROOF

end LeanLibrary.PeriodicLift
