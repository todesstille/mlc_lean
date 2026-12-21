module

public import LeanLibrary.ComplexDynamics.ExteriorRiemannMap.Defs

public section

namespace LeanLibrary.ExteriorRiemannMap

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback

theorem normalize_negative {U : Set ℂ} {f : ℂ → ℂ}
    (ho : IsOpen U) (hu : SymmetricSet U) (hf : IsNormalizedRiemannMapOn f U 0) :
    IsNormalizedRiemannMapOn (fun z => -f (-z)) U 0 := by
  -- BEGIN PROOF
  have hn (z : ℂ) : HasDerivAt (fun w : ℂ => -w) (-1) z := (hasDerivAt_id' z).neg
  have hd : HasDerivAt (fun z => -f (-z)) (deriv f 0) 0 := by
    have h0 := (hf.differentiableOn 0 hf.base_mem).differentiableAt (ho.mem_nhds hf.base_mem)
    simpa only [Function.comp_def, mul_neg_one, neg_neg] using
      (h0.hasDerivAt.comp_of_eq 0 (hn 0) (neg_zero : -(0 : ℂ) = 0).symm).fun_neg
  have hball (z : ℂ) : -z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball_zero_iff, norm_neg]
  refine ⟨hf.base_mem, ?_, ⟨?_, ?_, ?_⟩, by simp only [neg_zero, hf.map_base], ?_⟩
  · intro z hz
    have hw := (hu z).mpr hz
    exact (((hf.differentiableOn (-z) hw).differentiableAt (ho.mem_nhds hw)).comp z
      (hn z).differentiableAt).neg.differentiableWithinAt
  · intro z hz
    exact (hball _).mpr (hf.bijOn.mapsTo ((hu z).mpr hz))
  · intro z hz w hw he
    have he' : f (-z) = f (-w) := neg_injective he
    exact neg_injective (hf.bijOn.injOn ((hu z).mpr hz) ((hu w).mpr hw) he')
  · intro w hw
    obtain ⟨z, hz, he⟩ := hf.bijOn.surjOn ((hball w).mpr hw)
    exact ⟨-z, (hu z).mpr hz, by simp only [neg_neg, he]⟩
  · rw [hd.deriv]
    exact hf.deriv_pos
  -- END PROOF

end LeanLibrary.ExteriorRiemannMap
