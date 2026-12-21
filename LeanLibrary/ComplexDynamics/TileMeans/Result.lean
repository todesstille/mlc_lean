module

public import LeanLibrary.ComplexDynamics.TileMeans.Testing

/-! TileMeans — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TileMeans

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}
variable {ι : Type*} {D : ι → Set ℂ}

open LeanLibrary.PeriodTiles
variable {A : ℂ ≃ₜ ℂ} {B : ℂ → ℂ}

open LeanLibrary.PeriodIntegrals

open TopologicalSpace TauCeti
variable {u : ℂ → ℝ} {a : ℂ}

/-- The integral of each weak directional derivative of a periodic
function vanishes. No boundedness of the derivative or trace on the
boundary is needed. -/
theorem weak_mean (hM : 0 < M.re) (h : HasWeakLineDerivOn volume ⊤ F B a)
    (hf : Repeats M F) (hb : Repeats M B) :
    (∫ z in tile M, B z) = 0 := by
  obtain ⟨φ,hφ⟩ := unit_probe
  obtain ⟨h₁,h₂⟩ := probe_derivative φ a
  obtain ⟨_,hg,hk,_⟩ := hasWeakLineDerivOn_iff_testFunction.mp h
  have he := weighted hM hf (locallyIntegrableOn_univ.mp hg) h₁
  have hp := weighted hM hb (locallyIntegrableOn_univ.mp hk)
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
  simp_rw [shifted_test h φ] at he
  rw [integral_neg,hp,h₂,zero_smul,hφ,one_smul,neg_eq_zero] at he
  exact he

end LeanLibrary.TileMeans
