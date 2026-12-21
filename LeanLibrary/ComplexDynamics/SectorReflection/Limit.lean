module

public import LeanLibrary.ComplexDynamics.SectorReflection.Defs

public section

namespace LeanLibrary.SectorReflection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate

theorem conj_punctured (z : ℂ) : Tendsto (fun w : ℂ => conj w) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
  -- BEGIN PROOF
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (Complex.continuous_conj.continuousAt (x := z)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (a := z) (s := ({z} : Set ℂ)ᶜ)] with w hw
    simp only [mem_compl_iff, mem_singleton_iff] at hw ⊢
    intro he
    exact hw (Complex.isometry_conj.injective he)
  -- END PROOF

end LeanLibrary.SectorReflection
