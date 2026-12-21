module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.HighContraction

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

structure HighSeries (c : ℂ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g unitBall
  normalized : g 0 = 1
  bound : ∀ z ∈ unitBall, ‖g z‖ ≤ 4
  equation : ∀ z ∈ unitBall, g z ^ 2 = scaledRadicand c g z

end LeanLibrary.HighContraction
