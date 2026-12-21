module

public import LeanLibrary.ComplexDynamics.MarkedStrip.Ends

/-! Returning to the physical dynamical plane over the full target half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedStrip

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.AttractingSector
open LeanLibrary.TiltedFatou
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g j φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

/-- Inverse Fatou coordinate in the original dynamical plane. -/
def physical (j : ℂ → ℂ) (w : ℂ) := -4 / j w

theorem sector_norm (hz : z ∈ sector) : 23.38 ≤ ‖z‖ := by
  rcases hz with h|h
  · exact le_trans (wing_deep upper_direction h) (proj_norm upper upper_direction.unit _)
  · exact le_trans (wing_deep lower_direction h) (proj_norm _ lower_direction.unit _)

theorem inverse_nonzero (hj : Inverse g j) (hw : w ∈ target) : j w ≠ 0 :=
  norm_pos_iff.mp (by linarith [sector_norm (hj.maps hw)])

theorem physical_bound (hj : Inverse g j) (hw : w ∈ target) :
    physical j w ≠ 0 ∧ ‖physical j w‖ < 0.172 := by
  have hn := inverse_nonzero hj hw
  refine ⟨div_ne_zero (by norm_num) hn,?_⟩
  rw [physical,norm_div,norm_neg,norm_ofNat,div_lt_iff₀ (norm_pos_iff.mpr hn)]
  linarith [sector_norm (hj.maps hw)]

theorem physical_old (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (hj : Inverse (coord f Φ) j) (hz : 27 ≤ z.re)
    (hw : Φ (-4/z) ∈ target) : physical j (Φ (-4/z)) = -4/z := by
  have hs : z ∈ sector := by
    rcases le_total 0 (z-27).im with h|h
    · exact Or.inl (upper_iff.mpr (by rw [sub_re];norm_num at h ⊢;nlinarith [upper_direction.lo]))
    · exact Or.inr (lower_iff.mpr (by rw [sub_re];norm_num at h ⊢;nlinarith [upper_direction.lo]))
  rw [physical,← coord_agrees hf hc hz,left (tilted_coord hf hc) hj hs
    (by rwa [coord_agrees hf hc hz])]

theorem physical_mem (h : Represents f φ) (hj : Inverse g j) (hw : w ∈ target) :
    physical j w ∈ φ '' domainV :=
  source_range h.normal (by linarith [sector_norm (hj.maps hw)])

theorem physical_analytic (hj : Inverse g j) : AnalyticOnNhd ℂ (physical j) target :=
  fun _ hw => analyticAt_const.fun_div (hj.analytic _ hw) (inverse_nonzero hj hw)

theorem physical_inj (hj : Inverse g j) : InjOn (physical j) target := by
  intro z hz w hw he
  exact inverse_inj hj hz hw ((undo _).symm.trans ((congrArg (fun u => -4/u) he).trans (undo _)))

theorem physical_mark (hg : Tilted f g) (hj : Inverse g j) : physical j 1 = criticalValue := by
  rw [physical,normalize hg hj,criticalValue]

theorem physical_step (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j)
    (hw : w ∈ target) : f (physical j w) = physical j (w+1) := by
  rw [physical,physical,← translate hf hg hj hw,F,undo]

theorem inverse_growth (hg : Tilted f g) (hj : Inverse g j) (hw : w ∈ target) :
    1.5 * (1 + ‖w‖) ≤ ‖j w‖ ∧ ‖j w‖ ≤ 27 * (1 + ‖w‖) := by
  have hh := (sector_length hg (hj.maps hw) (show (27:ℂ) ∈ sector from Or.inl (vertex _))).2
  rw [hj.right hw,hg.marked] at hh
  have hk := norm_le_norm_sub_add w 1
  have hl := norm_sub_le (j w) 27
  have hn := sector_norm (hj.maps hw)
  have hc := inverse_chord hg hj hw one_mem
  rw [normalize hg hj] at hc
  have ht := norm_le_norm_sub_add (j w) 27
  rw [norm_one] at hk
  rw [norm_ofNat] at hl ht
  change 1 ≤ w.re at hw
  have hm : ‖w-1‖ ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,normSq_sub,
      normSq_eq_norm_sq,map_one,map_one,mul_one]
    linarith
  constructor <;> linarith [re_le_norm w]

theorem physical_product (hj : Inverse g j) (hw : w ∈ target) :
    ‖physical j w‖ * ‖j w‖ = 4 := by
  rw [physical,norm_div,norm_neg,norm_ofNat,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr
    (inverse_nonzero hj hw))]

theorem physical_growth (hg : Tilted f g) (hj : Inverse g j) (hw : w ∈ target) :
    4/27 ≤ ‖physical j w‖ * (1 + ‖w‖) ∧ ‖physical j w‖ * (1 + ‖w‖) ≤ 8/3 := by
  obtain ⟨hl,hu⟩ := inverse_growth hg hj hw
  have hn := norm_nonneg (physical j w)
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl hn,mul_le_mul_of_nonneg_left hu hn,
    physical_product hj hw]

theorem physical_chord (hg : Tilted f g) (hj : Inverse g j)
    (hz : z ∈ target) (hw : w ∈ target) :
    15 * ‖z-w‖ ≤ ‖physical j z - physical j w‖ * (‖j z‖ * ‖j w‖) ∧
    ‖physical j z - physical j w‖ * (‖j z‖ * ‖j w‖) ≤ 72 * ‖z-w‖ := by
  have hh := (sector_length hg (hj.maps hz) (hj.maps hw)).2
  rw [hj.right hz,hj.right hw] at hh
  have hu := inverse_chord hg hj hz hw
  have h : (physical j z - physical j w) * (j z * j w) = 4 * (j z - j w) := by
    have hz' := inverse_nonzero hj hz
    have hw' := inverse_nonzero hj hw
    unfold physical
    field_simp
    ring
  rw [← norm_mul,← norm_mul,h,norm_mul,norm_ofNat]
  constructor <;> linarith [norm_nonneg (z-w)]

end LeanLibrary.MarkedStrip
