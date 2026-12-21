module

public import LeanLibrary.ComplexDynamics.OddRotation.Result

/-! Inverting the exterior ellipse coordinate up to the enlarged boundary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorBranch

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- Reciprocal of the customary exterior parameter. -/
def disk := {t : ℂ | t ≠ 0 ∧ ‖t‖ < 4/5}

def gauge (z : ℂ) (r : ℝ) :=
  ((z.re+0.18)*r/(1.14+0.1*r^2))^2 + (z.im*r/(1.14-0.1*r^2))^2

theorem gauge_level (hz : z ∉ inflated) :
    ∃ r ∈ Ioo (0:ℝ) (4/5), gauge z r = 1 := by
  have ht : ∀ r ∈ Icc (0:ℝ) (4/5), 1.14-0.1*r^2 ≠ 0 := by
    intro r hr
    nlinarith [hr.1,hr.2]
  have ht' : ∀ r ∈ Icc (0:ℝ) (4/5), 1.14+0.1*r^2 ≠ 0 := fun _ _ => by positivity
  have hc : ContinuousOn (gauge z) (Icc 0 (4/5)) := by unfold gauge;fun_prop (disch := grind)
  have he : gauge z 0 < 1 := by norm_num [gauge]
  have hu : 1 < gauge z (4/5) := by
    change ¬ ((z.re+0.18)/1.505)^2 + (z.im/1.345)^2 ≤ 1 at hz
    unfold gauge
    ring_nf at hz ⊢
    exact lt_of_not_ge hz
  obtain ⟨r,⟨hl,hh⟩,heq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4/5) hc
    (show (1:ℝ) ∈ Icc _ _ from ⟨he.le,hu.le⟩)
  exact ⟨r,⟨hl.lt_of_ne (by rintro rfl;linarith),hh.lt_of_ne (by rintro rfl;linarith)⟩,heq⟩

theorem components (t : ℂ) :
    (J t).re+0.18 = t.re*(1.14/‖t‖^2+0.1) ∧
    (J t).im = -t.im*(1.14/‖t‖^2-0.1) := by
  norm_num [J,mul_re,mul_im,inv_re,inv_im,normSq_eq_norm_sq]
  constructor <;> ring

theorem ellipse_solution (hz : z ∉ inflated) : ∃ t ∈ disk, J t = z := by
  obtain ⟨r,⟨hl,hu⟩,he⟩ := gauge_level hz
  let a := (z.re+0.18)*r/(1.14+0.1*r^2)
  let b := z.im*r/(1.14-0.1*r^2)
  let t : ℂ := ⟨r*a,-r*b⟩
  have ht : ‖t‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hl.le,norm2]
    change (r*a)^2+(-r*b)^2 = r^2
    change a^2+b^2=1 at he
    linear_combination r^2*he
  have hp : 0 < 1.14 - 0.1*r^2 := by nlinarith
  refine ⟨t,⟨norm_pos_iff.mp (by rwa [ht]),ht.trans_lt hu⟩,?_⟩
  obtain ⟨hx,hy⟩ := components t
  rw [ht,show t.re = r*a from rfl] at hx
  rw [ht,show t.im = -r*b from rfl] at hy
  apply Complex.ext
  · have hm : r*a*(1.14/r^2+0.1) = z.re+0.18 := by
      unfold a;field_simp
    linarith
  · rw [hy]
    have hh : b*(1.14-0.1*r^2) = z.im*r := div_mul_cancel₀ _ hp.ne'
    apply mul_right_cancel₀ hl.ne'
    rw [← hh]
    field_simp

theorem disk_open : IsOpen disk :=
  (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℂ)))).inter
    (isOpen_lt continuous_norm (continuous_const (y := (4/5:ℝ))))

theorem disk_small (ht : t ∈ disk) : ‖t‖ < 1 := ht.2.trans (by norm_num)

theorem J_injective : InjOn J disk :=
  fun _ ht _ hu => J_inj (disk_small ht) (disk_small hu) ht.1 hu.1

def parameter (z : ℂ) := invFunOn J disk z

theorem parameter_spec (hz : z ∉ inflated) :
    parameter z ∈ disk ∧ J (parameter z) = z :=
  invFunOn_pos (ellipse_solution hz)

theorem parameter_analytic (hz : z ∉ inflated) : AnalyticAt ℂ parameter z := by
  obtain ⟨t,ht,rfl⟩ := ellipse_solution hz
  have ha : AnalyticAt ℂ J t := by
    unfold J
    exact ((analyticAt_const.mul (analyticAt_id.inv ht.1)).add
      (analyticAt_const.mul analyticAt_id)).sub analyticAt_const
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    ⟨_,disk_open.mem_nhds ht,J_injective⟩
  have he : (id : ℂ → ℂ) =ᶠ[𝓝 t] parameter ∘ J :=
    (show ∀ᶠ u in 𝓝 t, u ∈ disk from disk_open.mem_nhds ht).mono
      fun _ hu => (J_injective.leftInvOn_invFunOn hu).symm
  exact (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp (analyticAt_id.congr he)

end LeanLibrary.ExteriorBranch
