module

public import LeanLibrary.ComplexDynamics.RepellingSheet.Exterior

/-! A single chart for the principal and secondary inverse of the exterior map. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingSheet

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- Both signs over a common physical value give distinct preimages. -/
theorem two_preimages (hu : u ∈ base) (hv : -u ∈ base) :
    pre u ≠ pre (-u) ∧ model (pre u) = model (pre (-u)) ∧
    exterior u ≠ exterior (-u) ∧ Q (exterior u) = Q (exterior (-u)) := by
  have hn : u ≠ -u := by
    intro he
    have hz := congrArg Complex.re he
    have hi := congrArg Complex.im he
    rw [neg_re] at hz
    rw [neg_im] at hi
    rcases hu with hh|hh
    · linarith
    · exact hh.1 (by linarith)
  refine ⟨fun h => hn (pre_injective hu hv h),?_,fun h => hn (exterior_injective hu hv h),?_⟩
  · rw [pre_equation hu,pre_equation hv,neg_sq]
  · rw [exterior_equation hu,exterior_equation hv,neg_sq]

theorem sheet_chart :
    AnalyticOnNhd ℂ exterior base ∧ InjOn exterior base ∧
    ∀ u ∈ base, Q (exterior u) = -4/u^2 ∧ L (exterior u) = pre u ∧
      1 < ‖exterior u‖ ∧ 4*(exterior u).im^2 < 3*(‖exterior u‖^2-1)^2 :=
  ⟨exterior_analytic,exterior_injective,fun _ hu => ⟨exterior_equation hu,exterior_model hu,
    outside hu,disks hu⟩⟩

end LeanLibrary.RepellingSheet
