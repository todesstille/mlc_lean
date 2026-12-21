module

public import LeanLibrary.ComplexDynamics.CylinderEnd.Result

/-! A fixed disk chart with a margin around the normalizing domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ModelCollar

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

/-- The Koebe chart with a fixed radius strictly below the unit circle. -/
def collar : Set ℂ := L '' ball 0 0.999

theorem denom (ht : ‖t‖ < 1) : 1 + t ≠ 0 := by
  intro h
  rw [eq_neg_of_add_eq_zero_right h,norm_neg,norm_one] at ht
  exact ht.false

theorem one_minus (ht : ‖t‖ < 1) : 1 - t ≠ 0 := by
  intro h;rw [← sub_eq_zero.mp h,norm_one] at ht;exact ht.false

theorem chart_inj : InjOn L (ball 0 1) := by
  intro z hz w hw he
  rw [mem_ball_zero_iff] at hz hw
  have hn : 1 - z * w ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm
    (by rw [norm_one,norm_mul];exact (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) hw.le) hz).ne'))
  rw [L,L,div_eq_div_iff (pow_ne_zero 2 (denom hz)) (pow_ne_zero 2 (denom hw))] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z-w) * (1-z*w) = 0 by linear_combination -(1/4) * he)).resolve_right hn

theorem chart_analytic : AnalyticOnNhd ℂ L (ball 0 1) := by
  intro t ht
  exact (analyticAt_const.mul analyticAt_id).div
    ((analyticAt_const.add analyticAt_id).pow 2) (pow_ne_zero 2 (denom (mem_ball_zero_iff.mp ht)))

theorem chart_regular (ht : ‖t‖ < 1) : deriv L t ≠ 0 :=
  (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (chart_analytic t (mem_ball_zero_iff.mpr ht))).mp
      ⟨_,isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht),chart_inj⟩

theorem collar_open : IsOpen collar := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,ht,rfl⟩
  have h : ‖t‖ < 1 := (mem_ball_zero_iff.mp ht).trans (by norm_num)
  exact regular_image (isOpen_ball.mem_nhds ht)
    (chart_analytic _ (mem_ball_zero_iff.mpr h)) (chart_regular h)

theorem collar_zero : (0 : ℂ) ∈ collar := ⟨0,by norm_num,by simp [L]⟩

theorem ellipse_margin (hz : z ∉ ellipse) : 1.002 < ‖z‖ := by
  by_contra! h
  have hn := (sq_le_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 1.002)).mpr h
  rw [← normSq_eq_norm_sq,normSq_apply] at hn
  apply hz
  change ((z.re + 0.18) / 1.24) ^ 2 + (z.im / 1.04) ^ 2 ≤ 1
  norm_num at hn ⊢
  nlinarith [sq_nonneg (z.re - 1014/2375)]

theorem collar_margin : closure domainV ⊆ L '' closedBall 0 0.9981 := by
  apply closure_minimal
  · intro q hq
    rcases (show q = 0 ∨ q ∈ L '' ellipseᶜ from hq) with rfl|⟨z,hz,rfl⟩
    · exact ⟨0,by norm_num,by simp [L]⟩
    have hh := ellipse_margin hz
    have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hd := denom (show ‖z⁻¹‖ < 1 by rw [norm_inv,inv_lt_one₀ (by linarith : 0 < ‖z‖)];linarith)
    refine ⟨z⁻¹,?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_inv,inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖z‖)]
      linarith
    have hp : 1+z ≠ 0 := by
      intro he;rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at hh;norm_num at hh
    rw [L,L,div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hp)]
    field_simp
    ring
  · exact ((isCompact_closedBall _ _).image_of_continuousOn
      (chart_analytic.continuousOn.mono (closedBall_subset_ball (by norm_num)))).isClosed

theorem contains : closure domainV ⊆ collar :=
  collar_margin.trans (Set.image_mono (closedBall_subset_ball (by norm_num)))

end LeanLibrary.ModelCollar
