module

public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Defs

public section

namespace LeanLibrary.ParameterRayCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore LeanLibrary.FiniteFrontierTests
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected

theorem small_diameters {K : ℕ → Set ℂ} {x : ℂ} (hx : ∀ i, x ∈ K i)
    (hb : ∀ i, Bornology.IsBounded (K i)) (hd : Tendsto (fun i => diam (K i)) atTop (𝓝 0)) :
    (⋂ i, K i) ⊆ {x} := by
  -- BEGIN PROOF
  intro y hy
  have hh : dist y x ≤ 0 := ge_of_tendsto hd (Eventually.of_forall fun i =>
    dist_le_diam_of_mem (hb i) (mem_iInter.mp hy i) (hx i))
  exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm hh dist_nonneg))
  -- END PROOF

end LeanLibrary.ParameterRayCuts
