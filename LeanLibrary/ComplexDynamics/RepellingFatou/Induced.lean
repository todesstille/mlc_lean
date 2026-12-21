module

public import LeanLibrary.ComplexDynamics.RepellingFatou.Time

/-! Backward time differs from translation by an error of order one over depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

def induced (f g : ℂ → ℂ) := time f ∘ g ∘ point f

theorem deep_step (hg : Branch f S g) (hu : u ∈ X) (hh : 8000000 ≤ ‖project u‖) :
    ‖g u ^ 2‖ * ‖project u‖ ≤ 8 ∧ ‖g u ^ 2‖ ≤ QuantitativeInverse.radius := by
  have he := drift hg hu (by linarith)
  have hl := norm_le_norm_sub_add (project u - project (g u)) 10
  rw [norm_ofNat] at hl
  have hs : ‖project u‖ ≤ 2*‖project (g u)‖ := by
    linarith [norm_le_norm_sub_add (project u) (project (g u))]
  have hn := norm_pos_iff.mpr (hg.maps hu).1
  rw [project_norm (g u),← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hn)] at hs
  rw [norm_pow]
  unfold QuantitativeInverse.radius
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖g u‖)]

theorem error (hg : Branch f S g) (hu : u ∈ X) (hh : 8000000 ≤ ‖project u‖) :
    ‖time f (g u) - time f u - 1‖ * ‖project u‖ ≤ 4000000 := by
  obtain ⟨hl,hs⟩ := deep_step hg hu hh
  have he := (infinity_error hg.based.base hs (pow_ne_zero 2 (hg.maps hu).1)).2
  rw [hg.equation _ hu,transit,transit,invertAt,invertAt,neg_sub_neg,errInf] at he
  unfold time
  linarith [mul_le_mul_of_nonneg_right he (norm_nonneg (project u))]

theorem time_advance (hg : Branch f S g) (hu : u ∈ X) (hh : 8000000 ≤ ‖project u‖) :
    (time f u).re + 1/2 ≤ (time f (g u)).re := by
  have he := error hg hu hh
  have hb : ‖time f (g u) - time f u - 1‖ ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg (time f (g u) - time f u - 1))]
  have hl := (abs_le.mp ((abs_re_le_norm _).trans hb)).1
  rw [sub_re,sub_re,one_re] at hl
  linarith

theorem induced_analytic (hg : Branch f S g) (hw : 1 < w.re) :
    AnalyticAt ℂ (induced f g) w := by
  have hf := hg.based.base
  have hm := point_mem hf hw
  exact (time_analytic hf (hg.maps hm)).comp (f := g ∘ point f) (x := w)
    ((hg.analytic _ hm).comp (point_analytic hf (by linarith)))

theorem induced_bound (hg : Branch f S g) (hw : 2000000 < w.re) :
    ‖induced f g w - w - 1‖ ≤ 1000000 * w.re ^ (-(1:ℝ)) := by
  have hf := hg.based.base
  have hm := point_mem hf (show 1 < w.re by linarith)
  have he := project_large hf (point f w)
  rw [point_time hf] at he
  have hr := error hg hm (by linarith)
  rw [point_time hf] at hr
  rw [Real.rpow_neg_one,← div_eq_mul_inv,le_div_iff₀ (by linarith : 0 < w.re)]
  change ‖time f (g (point f w)) - w - 1‖ * w.re ≤ _
  linarith [mul_le_mul_of_nonneg_left he (norm_nonneg (time f (g (point f w)) - w - 1))]

structure Chart (f g : ℂ → ℂ) (R : ℝ) (Φ : ℂ → ℂ) : Prop where
  large : 2000000 < R
  abel : IsAbelFatouCoordOn (induced f g) Φ (plane R)
  chord : ∀ w ∈ plane R, ∀ z ∈ plane R, ‖Φ w - Φ z - (w-z)‖ ≤ 1/2 * ‖w-z‖
  derivative : ∀ w ∈ plane R, ‖deriv Φ w - 1‖ ≤ 1/2

theorem chart_exists (hg : Branch f S g) : ∃ R Φ, Chart f g R Φ := by
  obtain ⟨R,Φ,hR,ha,hc,hd⟩ := Dynamics.exists_isAbelFatouCoordOn_halfPlane
    (F := induced f g) (R₀ := 2000000) (M := 1000000) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun z hz => (induced_analytic hg (by change 2000000 < z.re at hz; linarith)).differentiableAt.differentiableWithinAt)
    (fun _ hw => induced_bound hg hw)
  exact ⟨R,Φ,hR,ha,hc,hd⟩

end LeanLibrary.RepellingFatou
