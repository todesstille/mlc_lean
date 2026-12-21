module

public import LeanLibrary.ComplexDynamics.RadialBranch.Defs

public section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

theorem enters_disk {f : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (h0 : f 0 = 1) (hd : HasDerivAt f (-(s:ℂ)) 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), f (t:ℂ) ∈ disk := by
  -- BEGIN PROOF
  have hd' : HasDerivAt f (-(s : ℂ)) ((0 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zero] using hd
  have hre : HasDerivAt (fun t : ℝ => (f (t : ℂ)).re) (-s) 0 := by
    simpa only [Complex.neg_re, Complex.ofReal_re] using hd'.real_of_complex
  have him : HasDerivAt (fun t : ℝ => (f (t : ℂ)).im) 0 0 := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.neg_im, Complex.ofReal_im, neg_zero]
      using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd'.comp_ofReal
  let F : ℝ → ℝ := fun t => (f (t : ℂ)).re ^ 2 + (f (t : ℂ)).im ^ 2
  have hF : HasDerivAt F (-(2 * s)) 0 := by
    simpa [F, h0, mul_neg] using! (hre.fun_pow 2).fun_add (him.fun_pow 2)
  have hF0 : F 0 = 1 := by simp [F, h0]
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), slope F 0 t < 0 :=
    (hF.hasDerivWithinAt (s := Ioi (0 : ℝ))).limsup_slope_le' (lt_irrefl _) (by linarith)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hlt, hp] with t ht ht0
  rw [slope_def_field, sub_zero, hF0] at ht
  have hv : F t < 1 := by
    have hh := (div_lt_iff₀ ht0).mp ht
    linarith
  have hsq : ‖f (t : ℂ)‖ ^ 2 = F t := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [F]
    ring
  rw [disk, Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, hsq]
  exact hv
  -- END PROOF

end LeanLibrary.RadialBranch
