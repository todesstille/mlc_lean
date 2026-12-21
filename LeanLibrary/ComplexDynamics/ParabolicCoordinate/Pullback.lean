module

public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Defs

public section

namespace LeanLibrary.ParabolicCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics

theorem pull_abel {F h T Φ : ℂ → ℂ} {H : Set ℂ} (ha : IsAbelFatouCoordOn F Φ H)
    (ho : IsOpen (T ⁻¹' H)) (ht : AnalyticOnNhd ℂ T (T ⁻¹' H))
    (hi : Injective T) (he : ∀ z, F (T z) = T (h z)) :
    IsAbelFatouCoordOn h (Φ ∘ T) (T ⁻¹' H) := by
  -- BEGIN PROOF
  refine isAbelFatouCoordOn_iff.mpr ⟨ho, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (ha.analyticOnNhd (T z) hz).comp (ht z hz)
  · intro z hz w hw hzw
    exact hi (ha.injOn hz hw hzw)
  · intro z hz
    change T (h z) ∈ H
    rw [← he z]
    exact ha.mapsTo hz
  · intro z hz
    change Φ (T (h z)) = Φ (T z) + 1
    rw [← he z]
    exact ha.map_apply hz
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
