module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem local_analytic {h Φ Ψ : ℂ → ℂ} {P : Set ℂ} {n : ℕ} {z : ℂ}
    (ha : IsAbelFatouCoordOn h Φ P) (hn : h^[n] z ∈ P)
    (hd : AnalyticAt ℂ (h^[n]) z)
    (he : Ψ =ᶠ[𝓝 z] (fun w => Φ (h^[n] w) - n)) : AnalyticAt ℂ Ψ z := by
  -- BEGIN PROOF
  have hc := (ha.analyticOnNhd _ hn).comp_of_eq hd rfl
  have hb : AnalyticAt ℂ (fun w => Φ (h^[n] w) - n) z := hc.fun_sub analyticAt_const
  exact hb.congr he.symm
  -- END PROOF

end LeanLibrary.AbelContinuation
