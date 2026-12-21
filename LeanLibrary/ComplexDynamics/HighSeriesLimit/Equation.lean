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

theorem high_identity {c z : ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {g : ℂ → ℂ}
    (h : HighChain c F) (hl : SeriesLimit F s g) (hz : z ∈ unitBall)
    (ht : Tendsto (fun n => F (s n+1) z) atTop (𝓝 (g z))) :
    g z ^ 2 = scaledRadicand c g z := by
  -- BEGIN PROOF
  have hr : Tendsto (fun n => scaledRadicand c (F (s n)) z) atTop
      (𝓝 (scaledRadicand c g z)) :=
    (hl.limit.tendsto_at (scaled_disk c hz)).sub tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq (ht.pow 2) hr
    (Eventually.of_forall fun n => h.step (s n) z hz)
  -- END PROOF

end LeanLibrary.HighSeriesLimit
