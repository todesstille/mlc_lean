module

public import LeanLibrary.ComplexDynamics.Tuning.UniformLift
import TauCeti.Topology.Algebra.Module.Determinant

/-! A moving extension with fixed exterior dynamics. The same compact
set contains the support of the interpolations for all nearby parameters. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}

variable {n : ℕ} {c : ℂ}

variable {Z : ℂ → ℂ → ℂ} {φ : ℂ → ℂ}

variable {S W : Set ℂ}

/-- Glue in moving coordinates. Equality of the two prescriptions on
an open collar lets the join pass through the boundary of an arbitrary
compact set. -/
theorem move_extension (e : Extension f g A B U x) (hF : Differentiable ℂ F)
    (hi : ContDiff ℝ 1 L.symm) (hd : ∀ z, 0 < (fderiv ℝ L.symm z).det)
    (hl : EqOn L id Bᶜ) (hw : IsOpen W) (ha : A ⊆ W) (hu : W ⊆ U)
    (hmatch : ∀ z ∈ W, z ∉ A → F (L z) = g z) :
    ∃ P, Extension F P (L '' A) B (L '' W) x ∧ ∀ z ∈ Aᶜ, P (L z) = g z := by
  classical
  let P := fun z => if z ∈ L '' W then F z else g (L.symm z)
  have he : EqOn F P (L '' W) := fun _ hz => (ite_eq_left hz).symm
  have he' (z) (hz : z ∈ Aᶜ) : P (L z) = g z := by
    by_cases h : L z ∈ L '' W
    · exact (he h).symm.trans (hmatch z (L.injective.mem_set_image.mp h) hz)
    simp only [P,ite_eq_right h,L.symm_apply_apply]
  have ho : EqOn P (g ∘ L.symm) (L '' A)ᶜ := by
    intro z hz
    obtain ⟨z,rfl⟩ := L.surjective z
    rw [he' z (fun h => hz (mem_image_of_mem L h)),comp_apply,L.symm_apply_apply]
  have hb : EqOn P g Bᶜ := by
    intro z hz
    have hh := he' z (fun h => hz (e.contained (e.encloses h)))
    rwa [hl hz] at hh
  have hm := e.exit.mono_left (compl_subset_compl.mpr (e.encloses.trans e.contained))
  have hk := e.inner.image L.continuous
  have hlw := L.isOpenMap _ hw
  have hh : L '' A ⊆ L '' W := image_mono ha
  have hd' (z) (hz : z ∈ (L '' A)ᶜ) : P =ᶠ[𝓝 z] g ∘ L.symm :=
    ho.eventuallyEq_of_mem (hk.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨P,⟨hk,e.outer,hlw,hh,?_,he,?_,?_,?_,?_,?_,?_,e.nonzero⟩,he'⟩
  · rintro _ ⟨z,hz,rfl⟩
    by_contra hn
    have eq : L z = z := L.injective (hl hn)
    rw [eq] at hn
    exact hn (e.contained (hu hz))
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ L '' W
    · exact (hF.contDiff.restrict_scalars ℝ).contDiffAt.congr_of_eventuallyEq
        (he.symm.eventuallyEq_of_mem (hlw.mem_nhds h))
    exact (e.smooth.comp hi).contDiffAt.congr_of_eventuallyEq (hd' z (fun hz => h (hh hz)))
  · intro z hz
    rw [ho hz,comp_apply]
    exact e.exit (show L.symm z ∈ Aᶜ from fun h => hz ⟨_,h,L.apply_symm_apply _⟩)
  · intro z hz
    refine (e.escape z hz).congr' (.of_forall fun n => ?_)
    change g^[n] z = P^[n] z
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',← ih,hb (hm.iterate n hz)]
  · intro z hz
    exact (e.analytic z hz).congr_of_eventuallyEq
      (hb.eventuallyEq_of_mem (e.outer.isClosed.isOpen_compl.mem_nhds hz))
  · intro z hz
    rw [(hd' z hz).fderiv_eq,fderiv_comp _ (e.smooth.differentiable one_ne_zero _)
      (hi.differentiable one_ne_zero _),ContinuousLinearMap.det_comp]
    exact mul_pos (e.positive _ (fun h => hz ⟨_,h,L.apply_symm_apply _⟩)) (hd z)
  refine e.leading.congr' ?_
  filter_upwards [isBounded_def.mp e.outer.isBounded] with z hz
  simp [hb hz]

end Variation

end LeanLibrary.Tuning
