module

public import LeanLibrary.ComplexDynamics.HighInjectivity.Defs

public section

namespace LeanLibrary.HighInjectivity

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

theorem local_high_even {c : ℂ} {g : ℂ → ℂ} (h : HighSeries c g) : ∀ᶠ z : ℂ in 𝓝 0, g (-z) = g z := by
  -- BEGIN PROOF
  have hs : realStart (g 0) := by
    rw [h.normalized]
    exact ⟨Complex.one_im, le_rfl⟩
  have hn : ∀ᶠ z : ℂ in 𝓝 0, z ∈ seedDisk := ball_mem_nhds _ (by norm_num)
  filter_upwards [hn] with z hz
  have hneg : -z ∈ seedDisk := by
    apply mem_ball_zero_iff.mpr
    rw [norm_neg]
    exact mem_ball_zero_iff.mp hz
  have he : g (-z)^2 = g z^2 := by
    simp only [h.equation _ (seed_invariant hz).1, h.equation _ (seed_invariant hneg).1,
      scaledRadicand, radiusStep, neg_sq]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right fun he' => ?_
  have h₁ := lower_high_real h.analytic h.bound hs hz
  have h₂ := lower_high_real h.analytic h.bound hs hneg
  rw [he', Complex.neg_re] at h₂
  linarith
  -- END PROOF

end LeanLibrary.HighInjectivity
