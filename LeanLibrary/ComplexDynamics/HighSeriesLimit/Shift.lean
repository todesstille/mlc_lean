module

public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Defs

public section

namespace LeanLibrary.HighSeriesLimit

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

theorem high_shift {c z : ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {g : ℂ → ℂ}
    (h : HighChain c F) (hl : SeriesLimit F s g) (hz : z ∈ seedDisk) :
    Tendsto (fun n => F (s n+1) z) atTop (𝓝 (g z)) := by
  -- BEGIN PROOF
  exact shifted_subsequence (u := fun n => F n z) hl.increasing
    (hl.limit.tendsto_at (seed_invariant hz).1) (fun n => high_neighbors h n z hz) geometric_zero
  -- END PROOF

end LeanLibrary.HighSeriesLimit
