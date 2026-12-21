module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Initial
public import LeanLibrary.ComplexDynamics.BasinApproximants.Analytic
public import LeanLibrary.ComplexDynamics.BasinApproximants.Equation
public import LeanLibrary.ComplexDynamics.BasinApproximants.Avoid
public import LeanLibrary.ComplexDynamics.BasinApproximants.Nonzero
public import LeanLibrary.ComplexDynamics.BasinApproximants.Bound
public import LeanLibrary.ComplexDynamics.BasinApproximants.Height
public import LeanLibrary.ComplexDynamics.BasinApproximants.Chain

public section
noncomputable section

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

variable {c : ℂ} {F : ℂ → ℂ}

theorem high_next (h : HighApprox c F) :
    ∃ G, HighApprox c G ∧ ∀ z ∈ unitBall, G z ^ 2 = scaledRadicand c F z := by
  obtain ⟨ha,h0⟩ := high_radicand h
  have hn := radical_safe h (fun G _ hz => high_equation (G := G) hz.2)
    (fun _ hz => critical_missed h hz)
  obtain ⟨G,hg,hs,he⟩ := normalized_radical ha hn h0
  refine ⟨G,⟨hg,hs,fun z hz => next_high_bound h hz (he z hz),?_⟩,he⟩
  exact fun z hz => next_high_height h hz (high_equation hz.2 (he z hz.1))

theorem high_chain (c : ℂ) : ∃ F, HighChain c F :=
  high_recursion (high_start c) (fun _ h => high_next h)

end LeanLibrary.BasinApproximants
