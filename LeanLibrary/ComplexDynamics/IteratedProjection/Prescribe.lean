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

theorem prescribed_step {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a y : ℂ} {k : ℕ}
    (hk : 0 < k) (ha : LeftPoint P a) (hc : Crossing P k y)
    (hp : project P y = project P a) (hg : CommutesAt P R k y) :
    ∃ d : ℕ, ValidStep P R a d ∧ CommutesAt P R d a ∧ f^[d] a = f^[k] y := by
  -- BEGIN PROOF
  obtain ⟨m, hm, _⟩ := reach P ha hc.start hc.right hp
  have he := (commutes_point hg).trans (congrArg R hp)
  exact ⟨m + k, shifted_step hk ha hm hc he, shifted_germ ha hm hc hg,
    return_endpoint hm k⟩
  -- END PROOF

end LeanLibrary.IteratedProjection
