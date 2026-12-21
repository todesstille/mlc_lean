module

public import LeanLibrary.ComplexDynamics.ExteriorStability.Defs

public section

namespace LeanLibrary.ExteriorStability

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness

theorem family_subsequence {b : ℕ → ℂ} {F : ℕ → ℂ → ℂ} (h : ∀ n, ExternalSeries (b n) (F n)) :
    ∃ s f, SeriesLimit F s f := by
  -- BEGIN PROOF
  have hb : TauCeti.IsLocallyBoundedOn F unitBall := TauCeti.isLocallyBoundedOn_def.mpr
    (fun K hK _ ↦ ⟨4, fun n z hz ↦ (h n).bound z (hK hz)⟩)
  have ho : IsOpen unitBall := isOpen_ball
  obtain ⟨s, f, hs, hf, hl⟩ :=
    TauCeti.montel ho (fun n ↦ (h n).analytic.differentiableOn) hb
  exact ⟨s, f, hs, (Complex.analyticOnNhd_iff_differentiableOn ho).mpr hf, hl⟩
  -- END PROOF

end LeanLibrary.ExteriorStability
