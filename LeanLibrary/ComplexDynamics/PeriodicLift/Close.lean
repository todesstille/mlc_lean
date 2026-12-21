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

theorem close_passage {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {U : Set ℂ} {x y : ℂ} {k n : ℕ}
    (hr : AnalyticRestriction P k R U) (h : Returns R U x (n+1)) (hc : Crossing P k y)
    (hp : project P y = R^[n] x) (hg : CommutesAt P R k y)
    (hx : project P (f^[k] y) = x) :
    ∃ t, Passage P R (f^[k] y) (n+1) t ∧ f^[t] (f^[k] y) = f^[k] y := by
  -- BEGIN PROOF
  obtain ⟨t, ht⟩ := iterate_projection hr hc.finish hx
    (fun i hi ↦ h.orbit i (Nat.lt_succ_of_lt hi))
  exact extend_to hr.positive ht hx hc hp hg
  -- END PROOF

end LeanLibrary.PeriodicLift
