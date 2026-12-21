module

public import LeanLibrary.ComplexDynamics.ExternalUniformization.Defs

public section

namespace LeanLibrary.ExternalUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape

theorem preimage_step {c w z : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g)
    (hz : z ∈ puncturedBall) (hn : -z ∈ puncturedBall)
    (he : externalPoint g (z^2) = quadraticMap c w) : w ∈ externalPoint g '' puncturedBall := by
  -- BEGIN PROOF
  have hb := (boettcher_equation h hz).trans he
  rw [quadraticMap_def, quadraticMap_def] at hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel hb) with heq | heq
  · exact ⟨z, hz, heq⟩
  · exact ⟨-z, hn, by rw [external_neg (series_even h) hz, heq, neg_neg]⟩
  -- END PROOF

end LeanLibrary.ExternalUniformization
