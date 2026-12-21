module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Defs

public section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

theorem inverse_derivative {c x : ℂ} {n : ℕ} {R : ℝ} {H : ℂ → ℂ} (h : DiskInverse c x n R H) :
    deriv ((quadraticMap c)^[n]) x * deriv H 0 = R := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  have hh := (h.analytic 0 hz).differentiableAt.hasDerivAt
  have hf := ((differentiable_quadraticMap c).iterate n (H 0)).hasDerivAt
  have hcomp := hf.comp 0 hh
  rw [h.value] at hcomp
  have ha : HasDerivAt (fun z : ℂ => (quadraticMap c)^[n] x + (R : ℂ) * z) (R : ℂ) 0 := by
    simpa only [mul_one] using
      (((hasDerivAt_id' (0 : ℂ)).const_mul (R : ℂ)).const_add ((quadraticMap c)^[n] x))
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ unitBall := ball_mem_nhds 0 zero_lt_one
  have he : (fun z => (quadraticMap c)^[n] (H z)) =ᶠ[𝓝 0]
      (fun z => (quadraticMap c)^[n] x + (R : ℂ) * z) :=
    hball.mono fun z hz => h.identity z hz
  exact hcomp.unique (ha.congr_of_eventuallyEq he)
  -- END PROOF

end LeanLibrary.PostcriticalDisk
