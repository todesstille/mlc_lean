module

public import LeanLibrary.ComplexDynamics.NeutralCycles.Defs

public section

namespace LeanLibrary.NeutralCycles

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter LeanLibrary.PairedContraction

theorem sum_analytic {P Q : Set ℂ} {H G : ℂ → ℂ} (b : ℂ)
    (h : AnalyticOnNhd ℂ H Pᶜ) (k : AnalyticOnNhd ℂ G Qᶜ) :
    AnalyticOnNhd ℂ (fun w => H w + b * G w) (P ∪ Q)ᶜ := by
  -- BEGIN PROOF
  intro w hw
  exact (h w (fun hp ↦ hw (Or.inl hp))).fun_add
    (analyticAt_const.fun_mul (k w (fun hq ↦ hw (Or.inr hq))))
  -- END PROOF

end LeanLibrary.NeutralCycles
