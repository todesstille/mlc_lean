module

public import LeanLibrary.ComplexDynamics.ScaledDisk.Result

@[expose] public section
noncomputable section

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

structure HighApprox (c : ℂ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F unitBall
  start : realStart (F 0)
  bounded : ∀ z ∈ unitBall, ‖F z‖ ≤ 4
  height : ∀ z ∈ puncturedBall, targetHeight c z ≤ potential c (highPoint c F z)

structure HighChain (c : ℂ) (F : ℕ → ℂ → ℂ) : Prop where
  initial : F 0 = fun _ => 4
  valid : ∀ n : ℕ, HighApprox c (F n)
  step : ∀ n : ℕ, ∀ z ∈ unitBall, F (n+1) z ^ 2 = scaledRadicand c (F n) z

end LeanLibrary.BasinApproximants
