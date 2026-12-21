module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem build_chain {c : ℂ} (h0 : Approx c (fun _ => 4))
    (hs : ∀ F : ℂ → ℂ, Approx c F → ∃ G : ℂ → ℂ, Approx c G ∧
      ∀ z ∈ unitBall, G z ^ 2 = radicand c F z) :
    ∃ F, RootChain c F := by
  -- BEGIN PROOF
  let A := {F : ℂ → ℂ // Approx c F}
  let T (f : A) : A := ⟨Classical.choose (hs f.1 f.2), (Classical.choose_spec (hs f.1 f.2)).1⟩
  let a : A := ⟨fun _ => 4, h0⟩
  let F (n : ℕ) := (T^[n] a).1
  refine ⟨F, rfl, fun n => (T^[n] a).2, ?_⟩
  intro n z hz
  change (T^[n+1] a).1 z ^ 2 = radicand c (T^[n] a).1 z
  rw [iterate_succ_apply']
  exact (Classical.choose_spec (hs (T^[n] a).1 (T^[n] a).2)).2 z hz
  -- END PROOF

end LeanLibrary.ExternalApproximants
