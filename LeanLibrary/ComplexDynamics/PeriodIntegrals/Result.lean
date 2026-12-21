module

public import LeanLibrary.ComplexDynamics.PeriodIntegrals.Combine

/-! PeriodIntegrals — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodIntegrals

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}
variable {ι : Type*} {D : ι → Set ℂ}

open LeanLibrary.PeriodTiles
variable {A : ℂ ≃ₜ ℂ} {B : ℂ → ℂ}

open LeanLibrary.MarkedLogTransfer

theorem summed_square {C : ℝ} (hM : 0 < M.re) (hL : 0 < L.re)
    (he : ‖(Real.pi:ℂ)*(L-M)‖ ≤ C * √((2*Real.pi*L.re)*(2*Real.pi*M.re))) :
    Pair L M (4*C^2) := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le] at he
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hh
  refine ⟨hL,hM,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < Real.pi^2 by positivity)
  linear_combination hh

/-- Summing the complex integral (cancellation inside each sheet
is allowed) gives the measured log inequality. -/
theorem comparison [Countable ι] (g : Deck A M L) (hM : 0 < M.re) (hL : 0 < L.re)
    (h : Separate M D) (hs : ∀ i, MeasurableSet (D i))
    (hp : Repeats M B) (ht : IntegrableOn B (tile M))
    (hb : ∀ i, IntegrableOn B (D i)) (hu : Supported M D B)
    (he : (∫ z in tile M, B z) = (Real.pi:ℂ)*(L-M)) {C w : ℝ}
    (hc : 0 ≤ C) (hw : 0 ≤ w)
    (hd : ∀ i, ‖∫ z in D i, B z‖ ≤ C * w * √(area (A '' D i) * area (D i))) :
    Pair L M (4*C^2*w^2) := by
  obtain ⟨hl,hr⟩ := paired_areas h g hM hL hs
  have hf := integral_sum h hM hp ht hs hb hu
  rw [he] at hf
  rw [show 4*C^2*w^2 = 4*(C*w)^2 by ring]
  exact summed_square hM hL (sum_cost (fun _ => area_nonneg _) (fun _ => area_nonneg _)
    hr hl (by positivity) hf hd)

end LeanLibrary.PeriodIntegrals
