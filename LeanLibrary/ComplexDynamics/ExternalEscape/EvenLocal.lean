module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Defs

public section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

theorem local_even {c : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g) :
    ∀ᶠ z : ℂ in 𝓝 0, g (-z) = g z := by
  -- BEGIN PROOF
  have h0 : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  have hc := (h.analytic 0 h0).continuousAt
  have hn : ContinuousAt (fun z : ℂ => g (-z)) 0 :=
    hc.comp_of_eq continuous_neg.continuousAt (neg_zero : -(0 : ℂ) = 0)
  have he : ∀ᶠ z : ℂ in 𝓝 0, g (-z) + g z ≠ 0 :=
    (hn.add hc).eventually_ne (by
      change g (-(0 : ℂ)) + g 0 ≠ 0
      rw [neg_zero, h.normalized]
      norm_num)
  have hu : ∀ᶠ z : ℂ in 𝓝 0, z ∈ unitBall := isOpen_ball.mem_nhds h0
  filter_upwards [he, hu] with z hne hz
  have hz' : -z ∈ unitBall := mem_ball_zero_iff.mpr (by
    simpa only [norm_neg] using mem_ball_zero_iff.mp hz)
  have hsq : g (-z)^2 = g z^2 := by rw [h.equation (-z) hz', h.equation z hz, neg_sq]
  have hprod : (g (-z) - g z) * (g (-z) + g z) = 0 := by linear_combination hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)
  -- END PROOF

end LeanLibrary.ExternalEscape
