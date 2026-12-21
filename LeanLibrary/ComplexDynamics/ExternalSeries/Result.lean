module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Bound
public import LeanLibrary.ComplexDynamics.ExternalSeries.Montel
public import LeanLibrary.ComplexDynamics.ExternalSeries.Shift
public import LeanLibrary.ComplexDynamics.ExternalSeries.Equation
public import LeanLibrary.ComplexDynamics.ExternalSeries.Continue
public import LeanLibrary.ComplexDynamics.ExternalSeries.Start
public import LeanLibrary.ComplexDynamics.ExternalSeries.Normalize
public import LeanLibrary.ComplexDynamics.ExternalSeries.Uniform
public import LeanLibrary.ComplexDynamics.ExternalSeries.External

public section
noncomputable section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

variable {c : ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {s : ℕ → ℕ}

theorem series_limit (h : RootChain c F) (hs : LocalLimit F s g) : ExternalSeries c g := by
  have he := series_continue (c := c) hs.analytic (fun _ hz =>
    limit_identity h hs (seed_invariant hz).1 (next_converges h hs hz))
  exact ⟨hs.analytic, limit_normalized he (limit_real h hs),limit_bounded h hs, he⟩

theorem external_series (hc : c ∈ mandelbrotSet) : ∃ G, ExternalSeries c G := by
  obtain ⟨A,hA⟩ := chain_exists hc
  obtain ⟨φ,G,hG⟩ := chain_subsequence hA (chain_locally_bounded hA)
  exact ⟨G,series_limit hA hG⟩

end LeanLibrary.ExternalSeries
