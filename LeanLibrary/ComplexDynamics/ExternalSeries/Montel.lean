module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem chain_subsequence {c : ℂ} {F : ℕ → ℂ → ℂ} (h : RootChain c F) (hb : TauCeti.IsLocallyBoundedOn F unitBall) :
    ∃ s g, LocalLimit F s g := by
  -- BEGIN PROOF
  have ho : IsOpen unitBall := isOpen_ball
  obtain ⟨s, g, hs, hg, hl⟩ := TauCeti.montel ho
    (fun n => (h.valid n).analytic.differentiableOn) hb
  exact ⟨s, g, hs, (Complex.analyticOnNhd_iff_differentiableOn ho).mpr hg,
    fun _ hz => hl.tendsto_at hz⟩
  -- END PROOF

end LeanLibrary.ExternalSeries
