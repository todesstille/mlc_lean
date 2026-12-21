module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem unit_root {k : ℕ} {l : ℂ} (hk : 1 < k) (hr : IsPrimitiveRoot l k) :
    ‖l‖ = 1 ∧ l ≠ 1 := by
  -- BEGIN PROOF
  refine ⟨?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg l) zero_le_one (zero_lt_one.trans hk).ne').mp
    rw [← Complex.norm_pow, hr.pow_eq_one, norm_one, one_pow]
  · intro hl
    have hr₁ : IsPrimitiveRoot (1 : ℂ) k := hl ▸ hr
    exact hk.ne (IsPrimitiveRoot.one_left_iff.mp hr₁).symm
  -- END PROOF

end LeanLibrary.SatelliteAttachment
