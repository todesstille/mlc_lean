module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  -- BEGIN PROOF
  have hden : Tendsto (fun n : ℕ => (27 : ℝ) + 2 * (n : ℝ)) atTop atTop :=
    atTop.tendsto_atTop_add_const_left _ (Tendsto.const_mul_atTop (by norm_num)
      tendsto_natCast_atTop_atTop)
  exact (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hden
  -- END PROOF

end LeanLibrary.CriticalOrbit
