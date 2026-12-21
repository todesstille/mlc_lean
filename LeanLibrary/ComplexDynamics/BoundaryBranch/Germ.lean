module

public import LeanLibrary.ComplexDynamics.BoundaryBranch.Defs

public section

namespace LeanLibrary.BoundaryBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity

theorem simple_period_germ {p : ℕ} {a : ℂ} {W : Set ℂ} {f g : ℂ → ℂ}
    (ho : IsOpen W) (ha : a ∈ W) (hf : AnalyticOnNhd ℂ f W)
    (hp : ∀ d ∈ W, IsPeriodicPt (quadraticMap d) p (f d))
    (hr : ∀ d ∈ W, 1 < ‖deriv ((quadraticMap d)^[p]) (f d)‖)
    (hg : AnalyticAt ℂ g a) (hq : ∀ᶠ d in 𝓝 a, IsPeriodicPt (quadraticMap d) p (g d))
    (he : f a = g a) : f =ᶠ[𝓝 a] g := by
  -- BEGIN PROOF
  have hpa : ∀ᶠ d in 𝓝 a, IsPeriodicPt (quadraticMap d) p (f d) := by
    filter_upwards [ho.mem_nhds ha] with d hd
    exact hp d hd
  exact agree_near_mark (hf a ha).continuousAt hg.continuousAt he hpa hq
    (repelling_ne_one (hr a ha))
  -- END PROOF

end LeanLibrary.BoundaryBranch
