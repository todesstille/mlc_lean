module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Result
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

structure LocalLimit (F : ℕ → ℂ → ℂ) (s : ℕ → ℕ) (g : ℂ → ℂ) : Prop where
  subsequence : StrictMono s
  analytic : AnalyticOnNhd ℂ g unitBall
  converges : ∀ z ∈ unitBall, Tendsto (fun n => F (s n) z) atTop (𝓝 (g z))

structure ExternalSeries (c : ℂ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g unitBall
  normalized : g 0 = 1
  bound : ∀ z ∈ unitBall, ‖g z‖ ≤ 4
  equation : ∀ z ∈ unitBall, g z ^ 2 = g (z^2) - c*z^2

end LeanLibrary.ExternalSeries
