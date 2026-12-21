module

public import LeanLibrary.ComplexDynamics.WeakGreenPairing.Holomorphic

/-! WeakGreenPairing — Result. -/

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

def pair (v w : W1p volume Ω p) (z : ℂ) : ℂ :=
  W1p.value v z + I * W1p.value w z

theorem weak_pair (v w : W1p volume Ω p) :
    HasWeakConjWirtingerDerivOn volume Ω (pair v w) (dbar v w) := by
  have line (a : ℂ) :=
    (((W1p.hasWeakFDerivOn v).hasWeakLineDerivOn a).clm_comp Complex.ofRealCLM).add
      ((((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn a).clm_comp Complex.ofRealCLM).const_smul I)
  have he := hasWeakConjWirtingerDerivOn_of_hasWeakLineDerivOn (line 1) (line I)
  apply he.congr_ae_deriv
  filter_upwards with z
  simp only [Pi.add_apply,Pi.smul_apply,Complex.ofRealCLM_apply,innerSL_apply_apply,smul_eq_mul,dbar]
  conv_rhs =>
    rw [← components (W1p.gradient v z),← components (W1p.gradient w z)]
  ring

theorem representative {v w : W1p volume Ω p} {F G : ℂ → ℂ}
    (h : HasWeakConjWirtingerDerivOn volume Ω F G)
    (he : pair v w =ᵐ[volume.restrict (Ω : Set ℂ)] F) :
    G =ᵐ[volume.restrict (Ω : Set ℂ)] dbar v w :=
  h.ae_eq ((weak_pair v w).congr_ae he)

/-- The normalized weak derivative may be replaced in the integral by
that of any extension with the same Sobolev boundary data. -/
theorem replace {v w a b : W1p volume Ω p} {F G : ℂ → ℂ}
    (h : HasWeakConjWirtingerDerivOn volume Ω F G)
    (he : pair v w =ᵐ[volume.restrict (Ω : Set ℂ)] F)
    (hu : DifferentiableOn ℂ u Ω) (hl : MemLp u q (volume.restrict (Ω : Set ℂ)))
    (hv : v-a ∈ w1p0Submodule volume Ω p) (hw : w-b ∈ w1p0Submodule volume Ω p) :
    (∫ z in (Ω : Set ℂ), G z • u z) = ∫ z in (Ω : Set ℂ), dbar a b z • u z := by
  refine Eq.trans ?_ (same_pair hu hl hv hw)
  apply integral_congr_ae
  filter_upwards [representative h he] with z hz
  rw [hz]

end LeanLibrary.WeakGreenPairing
