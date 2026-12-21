module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem projection_proper {p : ℕ} (hc : Continuous (projection p))
    (hk : ∀ K : Set ℂ, IsCompact K → K ⊆ disk → IsCompact (locus p ∩ mu p ⁻¹' K))
    (he : ∀ K : Set disk, Subtype.val '' (projection p ⁻¹' K) =
      locus p ∩ mu p ⁻¹' (Subtype.val '' K)) :
    IsProperMap (projection p) := by
  -- BEGIN PROOF
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  apply Topology.IsInducing.subtypeVal.isCompact_iff.mpr
  rw [he K]
  refine hk _ (hK.image continuous_subtype_val) ?_
  rintro _ ⟨z, _, rfl⟩
  exact z.property
  -- END PROOF

end LeanLibrary.HyperbolicComponents
