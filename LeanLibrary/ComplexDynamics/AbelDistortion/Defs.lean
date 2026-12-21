module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Result
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

def rescale (ψ : ℂ → ℂ) (w : ℂ) (R : ℝ) (z : ℂ) :=
  (ψ (w + R*z) - ψ w) / (R * deriv ψ w)

structure AbelDisk (ψ : ℂ → ℂ) (w d : ℂ) (R : ℝ) : Prop where
  size : 3/2 ≤ R
  analytic : AnalyticOnNhd ℂ ψ (ball w R)
  injective : InjOn ψ (ball w R)
  step : ‖d-1‖ ≤ 1/4
  abel : ψ (w+d) = ψ w + 1

end LeanLibrary.AbelDistortion
