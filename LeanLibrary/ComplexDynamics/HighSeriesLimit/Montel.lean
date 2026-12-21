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

theorem bounded_subsequence {F : ℕ → ℂ → ℂ} (ha : ∀ n, AnalyticOnNhd ℂ (F n) unitBall)
    (hb : ∀ n, ∀ z ∈ unitBall, ‖F n z‖ ≤ 4) :
    ∃ s f, SeriesLimit F s f := by
  -- BEGIN PROOF
  have hl : TauCeti.IsLocallyBoundedOn F unitBall := TauCeti.isLocallyBoundedOn_def.mpr
    (fun K hK _ => ⟨4, fun n z hz => hb n z (hK hz)⟩)
  have ho : IsOpen unitBall := isOpen_ball
  obtain ⟨s, f, hs, hf, he⟩ := TauCeti.montel ho (fun n => (ha n).differentiableOn) hl
  exact ⟨s, f, hs, (Complex.analyticOnNhd_iff_differentiableOn ho).mpr hf, he⟩
  -- END PROOF

end LeanLibrary.HighSeriesLimit
