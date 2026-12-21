module

public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Defs

public section

namespace LeanLibrary.FiniteCriticalLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem build_schedule {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {U : Set ℂ} {a x : ℂ}
    (hz : Schedule P R a x 0 (fun _ => 0))
    (hs : ∀ n : ℕ, ∀ T : ℕ → ℕ, Schedule P R a x n T → R^[n] x ∈ U \ {0} →
      ∃ T' : ℕ → ℕ, Schedule P R a x (n+1) T')
    (n : ℕ) (hu : ∀ i < n, R^[i] x ∈ U \ {0}) : ∃ T, Schedule P R a x n T := by
  -- BEGIN PROOF
  induction n with
  | zero => exact ⟨fun _ ↦ 0, hz⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi))
    exact hs n T hT (hu n (Nat.lt_succ_self n))
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
