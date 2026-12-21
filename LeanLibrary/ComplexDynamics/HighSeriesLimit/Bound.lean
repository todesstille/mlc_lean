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

theorem bounded_limit {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {g : ℂ → ℂ}
    (hb : ∀ n, ∀ z ∈ unitBall, ‖F n z‖ ≤ 4) (h : SeriesLimit F s g) :
    ∀ z ∈ unitBall, ‖g z‖ ≤ 4 := by
  -- BEGIN PROOF
  intro z hz
  exact le_of_tendsto' (h.limit.tendsto_at hz).norm fun n => hb (s n) z hz
  -- END PROOF

end LeanLibrary.HighSeriesLimit
