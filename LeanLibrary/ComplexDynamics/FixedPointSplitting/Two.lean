module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Defs

public section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem two_points {h : ℂ → ℂ} {l : ℂ} (h0 : twist h l 0 = 0)
    (hs : sigma h l ∈ localDisk) (he : twist h l (sigma h l) = sigma h l)
    (hu : ∀ z ∈ localDisk, z ≠ 0 → twist h l z = z → z = sigma h l) :
    {z ∈ localDisk | twist h l z = z} = ({0, sigma h l} : Set ℂ) := by
  -- BEGIN PROOF
  have hz0 : (0 : ℂ) ∈ localDisk := mem_ball_self (by norm_num [radius])
  ext z
  change (z ∈ localDisk ∧ twist h l z = z) ↔ z ∈ ({0, sigma h l} : Set ℂ)
  rw [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro ⟨hz, hf⟩
    by_cases h : z = 0
    · exact Or.inl h
    · exact Or.inr (hu z hz h hf)
  · rintro (rfl | rfl)
    · exact ⟨hz0, h0⟩
    · exact ⟨hs, he⟩
  -- END PROOF

end LeanLibrary.FixedPointSplitting
