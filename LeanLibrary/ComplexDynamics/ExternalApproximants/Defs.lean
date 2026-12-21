module

public import LeanLibrary.ComplexDynamics.DiskRadical.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

def outside (c : ℂ) := (quadraticPoly c).escapingSet
def externalPoint (F : ℂ → ℂ) (z : ℂ) := F z / z
def radicand (c : ℂ) (F : ℂ → ℂ) (z : ℂ) := F (z^2) - c*z^2

structure Approx (c : ℂ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F unitBall
  start : realStart (F 0)
  bounded : ∀ z ∈ unitBall, ‖F z‖ ≤ 4
  escapes : MapsTo (externalPoint F) puncturedBall (outside c)

structure RootChain (c : ℂ) (F : ℕ → ℂ → ℂ) : Prop where
  start : F 0 = fun _ => 4
  valid : ∀ n : ℕ, Approx c (F n)
  step : ∀ n : ℕ, ∀ z ∈ unitBall, F (n+1) z ^ 2 = radicand c (F n) z

end LeanLibrary.ExternalApproximants
