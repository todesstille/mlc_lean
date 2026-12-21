module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Defs

public section

namespace LeanLibrary.BasinApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk

theorem high_recursion {c : ℂ} (ha : HighApprox c (fun _ => 4))
    (hs : ∀ F, HighApprox c F → ∃ G, HighApprox c G ∧
      ∀ z ∈ unitBall, G z ^ 2 = scaledRadicand c F z) :
    ∃ F, HighChain c F := by
  -- BEGIN PROOF
  let A := {F : ℂ → ℂ // HighApprox c F}
  let T (f : A) : A := ⟨Classical.choose (hs f.1 f.2), (Classical.choose_spec (hs f.1 f.2)).1⟩
  let a : A := ⟨fun _ => 4, ha⟩
  let F (n : ℕ) := (T^[n] a).1
  refine ⟨F, rfl, fun n => (T^[n] a).2, ?_⟩
  intro n z hz
  change (T^[n + 1] a).1 z ^ 2 = scaledRadicand c (T^[n] a).1 z
  rw [iterate_succ_apply']
  exact (Classical.choose_spec (hs (T^[n] a).1 (T^[n] a).2)).2 z hz
  -- END PROOF

end LeanLibrary.BasinApproximants
