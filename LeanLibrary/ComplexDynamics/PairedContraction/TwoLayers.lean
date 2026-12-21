module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem two_layers {D E S T : Set ℂ} (hd : IsCompact D) (he : IsCompact E) :
    volume.real ((D ∩ E) \ (S ∩ T)) ≤ volume.real (D \ S) + volume.real (E \ T) := by
  -- BEGIN PROOF
  have hsub : (D ∩ E) \ (S ∩ T) ⊆ (D \ S) ∪ (E \ T) := by
    intro w hw
    by_cases hS : w ∈ S
    · exact Or.inr ⟨hw.1.2, fun hT => hw.2 ⟨hS, hT⟩⟩
    · exact Or.inl ⟨hw.1.1, hS⟩
  have hfin : volume ((D \ S) ∪ (E \ T)) ≠ ⊤ :=
    measure_ne_top_of_subset (union_subset_union sdiff_subset sdiff_subset)
      (hd.union he).measure_ne_top
  exact (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)
  -- END PROOF

end LeanLibrary.PairedContraction
