module

public import LeanLibrary.ComplexDynamics.WeakGreenPairing.Duality

/-! WeakGreenPairing — Holomorphic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WeakGreenPairing

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open scoped ComplexConjugate RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {u g : ℂ → E} {Ω : Opens ℂ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open LeanLibrary.DiskTrace

open LeanLibrary.ConformalEnergy

theorem holomorphic (h : DifferentiableOn ℂ u Ω)
    (hu : MemLp u q (volume.restrict (Ω : Set ℂ)))
    {w : W1p volume Ω p} (hw : w ∈ w1p0Submodule volume Ω p) :
    (∫ z in (Ω : Set ℂ), W1p.gradient w z • u z) = 0 := by
  simpa using by_parts h.hasWeakConjWirtingerDerivOn_zero hu (MemLp.zero) hw

theorem same_real (h : DifferentiableOn ℂ u Ω)
    (hu : MemLp u q (volume.restrict (Ω : Set ℂ)))
    {v w : W1p volume Ω p} (hw : v-w ∈ w1p0Submodule volume Ω p) :
    (∫ z in (Ω : Set ℂ), W1p.gradient v z • u z) =
       ∫ z in (Ω : Set ℂ), W1p.gradient w z • u z := by
  let L : ℂ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ
  let A := (L.lpPairing (volume.restrict (Ω : Set ℂ)) p q).flip (hu.toLp u)
  have he (v : W1p volume Ω p) :
      A (W1p.gradient v) = ∫ z in (Ω : Set ℂ), W1p.gradient v z • u z := by
    rw [ContinuousLinearMap.flip_apply,ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with z hz
    rw [hz]
    rfl
  rw [← he,← he,← sub_eq_zero,← map_sub,← W1p.gradient_sub,he]
  exact holomorphic h hu hw

/-- Normalized weak antiholomorphic derivative of the real pair (v,w). -/
def dbar (v w : W1p volume Ω p) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (W1p.gradient v z + I * W1p.gradient w z)

omit [CompleteSpace E] [Fact (1 ≤ q)] in
theorem integrable (hu : MemLp u q (volume.restrict (Ω : Set ℂ)))
    (v : W1p volume Ω p) :
    IntegrableOn (fun z => W1p.gradient v z • u z) (Ω : Set ℂ) := by
  exact memLp_one_iff_integrable.mp ((Lp.memLp (W1p.gradient v)).smul hu)

omit [CompleteSpace E] [Fact (1 ≤ q)] in
theorem split (hu : MemLp u q (volume.restrict (Ω : Set ℂ))) (v w : W1p volume Ω p) :
    (∫ z in (Ω : Set ℂ), dbar v w z • u z) =
      (2 : ℂ)⁻¹ • ((∫ z in (Ω : Set ℂ), W1p.gradient v z • u z) +
        I • ∫ z in (Ω : Set ℂ), W1p.gradient w z • u z) := by
  have hi : IntegrableOn (fun z => I • (W1p.gradient w z • u z)) (Ω : Set ℂ) :=
    (integrable hu w).smul I
  simp_rw [dbar,mul_smul,add_smul,mul_smul]
  rw [integral_smul,integral_add (integrable hu v) hi,integral_smul]

theorem same_pair (h : DifferentiableOn ℂ u Ω)
    (hu : MemLp u q (volume.restrict (Ω : Set ℂ)))
    {v w a b : W1p volume Ω p}
    (hv : v-a ∈ w1p0Submodule volume Ω p) (hw : w-b ∈ w1p0Submodule volume Ω p) :
    (∫ z in (Ω : Set ℂ), dbar v w z • u z) = ∫ z in (Ω : Set ℂ), dbar a b z • u z := by
  rw [split hu,split hu,same_real h hu hv,same_real h hu hw]

end LeanLibrary.WeakGreenPairing
