module

public import LeanLibrary.ComplexDynamics.RadialAccess.Defs

public section

namespace LeanLibrary.RadialAccess

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps
open LeanLibrary.RadialProbe

theorem radial_inside {E : ℂ → ℂ} {u y : ℂ} {U : Set ℂ} (h : RadialLimit E u y)
    (ho : IsOpen U) (hy : y ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → E (radialIn u t) ∈ U := by
  -- BEGIN PROOF
  have hpre : (fun t : ℝ => E (radialIn u t)) ⁻¹' U ∈ 𝓝[>] (0 : ℝ) :=
    h (ho.mem_nhds hy)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpre
  exact ⟨δ, hδ, fun t ht htd => hsub (show t ∈ Ioo 0 δ from ⟨ht, htd⟩)⟩
  -- END PROOF

end LeanLibrary.RadialAccess
