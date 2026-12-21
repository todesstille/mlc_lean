module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem orbit_limit {h φ : ℂ → ℂ}
    (hs : ∀ n : ℕ, h^[n+1] (criticalPoint φ) = post h n)
    (hr : Tendsto rate atTop (𝓝 0)) (hb : ∀ n, ‖post h n‖ ≤ rate n) :
    Tendsto (fun n : ℕ => h^[n] (criticalPoint φ)) atTop (𝓝 0) := by
  -- BEGIN PROOF
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [hs] using (squeeze_zero_norm hb hr : Tendsto (post h) atTop (𝓝 0))
  -- END PROOF

end LeanLibrary.CriticalOrbit
