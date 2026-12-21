module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem uniform_limit {X : Type} {u : ℕ → X → ℂ} {S : Set X} (hr : Tendsto rate atTop (𝓝 0))
    (hu : ∀ n, ∀ x ∈ S, ‖u n x‖ ≤ rate n) :
    TendstoUniformlyOn u (fun _ => 0) atTop S := by
  -- BEGIN PROOF
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, rate n < ε := hr.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with n hn
  intro x hx
  simpa only [dist_zero_left] using (hu n x hx).trans_lt hn
  -- END PROOF

end LeanLibrary.CriticalOrbit
