module

public import LeanLibrary.ComplexDynamics.ParameterContinuity.Defs

public section

namespace LeanLibrary.ParameterContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate

theorem critical_subsequence {b : ℕ → ℂ} (he : ∀ᶠ n in atTop, b n ∈ escapingParameters) :
    ∃ z : ℂ, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun n => criticalCoord (b (s n))) atTop (𝓝 z) := by
  -- BEGIN PROOF
  have hm : ∀ᶠ n in atTop, criticalCoord (b n) ∈ closedBall (0 : ℂ) 1 := by
    filter_upwards [he] with n hn
    exact ball_subset_closedBall (critical_data hn).1.1
  obtain ⟨z, _, s, hs, ht⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq' hm.frequently
  exact ⟨z, s, hs, ht⟩
  -- END PROOF

end LeanLibrary.ParameterContinuity
