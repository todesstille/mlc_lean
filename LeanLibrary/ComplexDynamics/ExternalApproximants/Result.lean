module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Invariant
public import LeanLibrary.ComplexDynamics.ExternalApproximants.Critical
public import LeanLibrary.ComplexDynamics.ExternalApproximants.Initial
public import LeanLibrary.ComplexDynamics.ExternalApproximants.Analytic
public import LeanLibrary.ComplexDynamics.ExternalApproximants.Nonzero
public import LeanLibrary.ComplexDynamics.ExternalApproximants.Bound
public import LeanLibrary.ComplexDynamics.ExternalApproximants.Semiconjugacy
public import LeanLibrary.ComplexDynamics.ExternalApproximants.Escape
public import LeanLibrary.ComplexDynamics.ExternalApproximants.Chain
public import LeanLibrary.ComplexDynamics.ExternalApproximants.EscapeCriterion

public section
noncomputable section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

variable {c : ℂ} {F : ℂ → ℂ}

theorem next_approx (hc : c ∈ mandelbrotSet) (ha : Approx c F) :
    ∃ G : ℂ → ℂ, Approx c G ∧ ∀ z ∈ unitBall, G z ^ 2 = radicand c F z := by
  obtain ⟨hd,h0⟩ := radicand_analytic ha
  have hn := critical_inside hc (outside_invariant c 0)
  obtain ⟨G,hG,hg,he⟩ := normalized_radical hd (fun _ hz => radicand_ne ha hn hz) h0
  refine ⟨G,⟨hG,hg,?_,?_⟩,he⟩
  · exact fun _ hz => next_bound (norm_le_two_of_mem_mandelbrotSet hc) ha hz (he _ hz)
  · exact next_escape ha (outside_invariant c)
      (fun z hz => external_equation (show z ≠ 0 from hz.2) (he _ hz.1))

theorem chain_exists (hc : c ∈ mandelbrotSet) : ∃ F, RootChain c F :=
  build_chain (initial_approx hc) (fun _ ha => next_approx hc ha)

end LeanLibrary.ExternalApproximants
