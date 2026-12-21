module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Defs

public section

namespace LeanLibrary.BasinApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk

theorem high_radicand {c : ℂ} {F : ℂ → ℂ} (h : HighApprox c F) :
    AnalyticOnNhd ℂ (scaledRadicand c F) unitBall ∧ realStart (scaledRadicand c F 0) := by
  -- BEGIN PROOF
  refine ⟨?_, ?_⟩
  · intro z hz
    have hs : AnalyticAt ℂ (radiusStep c) z := by
      unfold radiusStep
      fun_prop
    have ht : AnalyticAt ℂ (fun w : ℂ => scaledParameter c * w^2) z := by fun_prop
    have hf := (h.analytic _ (scaled_disk c hz)).comp (f := radiusStep c) hs
    exact hf.fun_sub ht
  · simpa only [scaledRadicand, radiusStep, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, sub_zero] using h.start
  -- END PROOF

end LeanLibrary.BasinApproximants
