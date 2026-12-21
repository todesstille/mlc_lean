module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem subtype_preimage {p : ℕ} (K : Set disk) :
    Subtype.val '' (projection p ⁻¹' K) =
      locus p ∩ mu p ⁻¹' (Subtype.val '' K) := by
  -- BEGIN PROOF
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, ⟨projection p x, hx, rfl⟩⟩
  · rintro ⟨hc, y, hy, hval⟩
    let x : locus p := ⟨c, hc⟩
    have he : y = projection p x := Subtype.ext hval
    have hx : projection p x ∈ K := he ▸ hy
    exact ⟨x, hx, rfl⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
