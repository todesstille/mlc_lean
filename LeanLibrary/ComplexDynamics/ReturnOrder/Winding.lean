module

public import LeanLibrary.ComplexDynamics.ReturnOrder.Circles

/-! Compare logarithm increments over one horizontal interval. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnOrder

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

open LeanLibrary.LogarithmicRotation
variable {n : ℤ} {h : ℝ} {Y : ℝ → ℂ}

/-- A logarithm of a constant on the connected interval has equal endpoints. -/
theorem ends_eq {l : ℝ → ℂ} {b : ℂ} (hc : ContinuousOn l (Set.Icc 1 2))
    (he : ∀ t ∈ Set.Icc (1:ℝ) 2, Complex.exp (l t) = b) : l 2 = l 1 := by
  have hh : (1:ℝ) ∈ Set.Icc (1:ℝ) 2 := by norm_num
  have ht : EqOn l (fun _ => l 1) (Set.Icc 1 2) :=
    Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hc continuousOn_const
      (fun t h => Subtype.ext ((he t h).trans (he 1 hh).symm)) hh rfl
  exact ht (by norm_num : (2:ℝ) ∈ Set.Icc (1:ℝ) 2)

/-- A local logarithm for the nonzero factor separates it from the power. -/
theorem log_factor (hg : AnalyticAt ℂ g 0) (hn : g 0 ≠ 0) :
    ∃ B : ℂ → ℂ, ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt B z ∧ Complex.exp (B z) = g z := by
  let B (z : ℂ) := Complex.log (g z / g 0) + Complex.log (g 0)
  have he : AnalyticAt ℂ B 0 := ((hg.div_const).clog
    (by rw [div_self hn];exact one_mem_slitPlane)).add analyticAt_const
  refine ⟨B,?_⟩
  filter_upwards [he.eventually_analyticAt,hg.continuousAt.eventually_ne hn] with z hz ht
  exact ⟨hz.continuousAt,by rw [show B z = _ + _ from rfl,Complex.exp_add,
    Complex.exp_log (div_ne_zero ht hn),Complex.exp_log hn,div_mul_cancel₀ _ hn]⟩

theorem winding_eq (hs : Sign s) (hY : ContinuousOn Y (Set.Icc 1 2))
    (he : Y 2 = Y 1 + 1)
    (hB : ∀ t ∈ Set.Icc (1:ℝ) 2, ContinuousAt g (circlePoint s h t))
    (hf : ∀ t ∈ Set.Icc (1:ℝ) 2, cylinder s (Y t) =
      model (circlePoint s h t) ^ n * Complex.exp (g (circlePoint s h t)))
    (hh : 0 ≤ h) : n = 1 := by
  let c := -kappa * -s
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2) (neg_ne_zero.mpr (sign_ne hs))
  let l (t : ℝ) := c * Y t - (n * (c * level s h t) + g (circlePoint s h t))
  have hl : ContinuousOn l (Set.Icc 1 2) := by
    have hg : ContinuousOn (fun t => g (circlePoint s h t)) (Set.Icc 1 2) :=
      fun t ht => (hB t ht).comp_continuousWithinAt (circle_cont hs h t ht)
    exact (continuousOn_const.mul hY).sub ((continuousOn_const.mul (continuousOn_const.mul
      (show Continuous (level s h) by unfold level;fun_prop).continuousOn)).add hg)
  have hE : ∀ t ∈ Set.Icc (1:ℝ) 2, Complex.exp (l t) = criticalValue ^ n := by
    intro t ht
    have hw : model (circlePoint s h t) = criticalValue * cylinder s (level s h t) := by
      rw [circlePoint,panel_model hs _ (level_strip hs h ht),mark_square hs]
    rw [show l t = c * Y t - _ from rfl,Complex.exp_sub,Complex.exp_add,Complex.exp_int_mul]
    change cylinder s (Y t) / (cylinder s (level s h t) ^ n * _) = _
    rw [hf t ht,hw,mul_zpow,mul_assoc]
    exact mul_div_cancel_right₀ _ (mul_ne_zero (zpow_ne_zero n (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _))
  have hu := ends_eq hl hE
  unfold l at hu
  rw [closed,circle_closed hs hh,he] at hu
  have hn : (n : ℂ) = 1 := mul_right_cancel₀ hc (by linear_combination -hu)
  exact_mod_cast hn

end LeanLibrary.ReturnOrder
