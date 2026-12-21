module

public import LeanLibrary.ComplexDynamics.IteratedProjection.Defs

public section

namespace LeanLibrary.IteratedProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm

theorem edge_from_restriction {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {U : Set ℂ} {k : ℕ} {x : ℂ}
    (hr : AnalyticRestriction P k R U) (hx : x ∈ U \ {0}) :
    ∃ y, Crossing P k y ∧ project P y = x ∧ CommutesAt P R k y := by
  -- BEGIN PROOF
  have hn : x ≠ 0 := by simpa only [mem_singleton_iff] using hx.2
  obtain ⟨y, hc, he, hj⟩ := hr.representatives x hx.1 hn
  refine ⟨y, hc, he, seam_germ hc ?_ hj⟩
  rw [he]
  exact hr.analytic x hx.1
  -- END PROOF

end LeanLibrary.IteratedProjection
