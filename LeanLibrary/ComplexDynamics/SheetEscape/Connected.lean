module

public import LeanLibrary.ComplexDynamics.RepellingWedge.Result

/-! Connectedness by a radial deformation to the slit unit circle. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetEscape

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem slit (hu : u ∈ X) : u ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  exact hu.2.2.2.imp_right fun h => h.1

theorem radial_slit (hu : u ∈ slitPlane) (hr : 0 < r) : r • u ∈ slitPlane := by
  rw [mem_slitPlane_iff,smul_re,smul_im,smul_eq_mul,smul_eq_mul]
  exact (mem_slitPlane_iff.mp hu).imp (mul_pos hr) (mul_ne_zero hr.ne')

theorem annulus (hu : u ∈ slitPlane) (hl : 1 ≤ ‖u‖) (hh : ‖u‖^2 < 80) : u ∈ X := by
  have hn := slitPlane_ne_zero hu
  have hs : ‖project u‖ ≤ 4 := by
    rw [project_norm,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn))]
    nlinarith
  refine ⟨hn,?_,?_,(mem_slitPlane_iff.mp hu).imp_right fun hi => ⟨hi,by linarith⟩⟩
  · rw [project_norm,lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn))]; linarith
  · unfold clear
    linarith [Complex.re_le_norm (project u),
      mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg (project u).im)]

theorem radial_out (hu : u ∈ X) (hr : 1 ≤ r) (hh : ‖r • u‖ ≤ 1) : r • u ∈ X := by
  have hr' : 0 < r := by linarith
  have hn := slitPlane_ne_zero (radial_slit (slit hu) hr')
  have he : project (r • u) = project u / ↑(r^2) := by
    rw [real_smul,project,project,mul_pow,ofReal_pow,mul_comm ((r:ℂ) ^ 2),← div_div]
  refine ⟨hn,?_,?_,?_⟩
  · rw [project_norm,lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn))]
    nlinarith [norm_nonneg (r • u)]
  · have hc := hu.2.2.1
    unfold clear at *
    rw [he,div_ofReal_re,div_ofReal_im,abs_div,abs_of_pos (sq_pos_of_pos hr'),
      ← mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos hr'),add_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hr'.ne')]
    nlinarith
  · rw [smul_re,smul_im,smul_eq_mul,smul_eq_mul]
    refine hu.2.2.2.imp (mul_pos hr') fun hi => ⟨mul_ne_zero hr'.ne' hi.1,?_⟩
    rw [he,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos hr'),
      div_lt_iff₀ (sq_pos_of_pos hr')]
    nlinarith [hi.2]

def unit (z : ℂ) := ‖z‖⁻¹ • z

theorem unit_maps : MapsTo unit slitPlane X := by
  intro u hu
  have hn := norm_pos_iff.mpr (slitPlane_ne_zero hu)
  have he : ‖unit u‖ = 1 := by rw [unit,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  exact annulus (radial_slit hu (by positivity)) he.ge (by rw [he]; norm_num)

theorem radial (hu : u ∈ X) :
    ∃ B ⊆ X, u ∈ B ∧ unit u ∈ B ∧ IsPreconnected B := by
  have hn := norm_pos_iff.mpr hu.1
  let I := uIcc 1 ‖u‖⁻¹
  refine ⟨(fun t : ℝ => t • u) '' I,?_,⟨1,left_mem_uIcc,one_smul _ _⟩,
    ⟨‖u‖⁻¹,right_mem_uIcc,rfl⟩,isPreconnected_uIcc.image _ (by fun_prop)⟩
  rintro _ ⟨r,hr,rfl⟩
  unfold I at hr
  rcases le_total 1 ‖u‖⁻¹ with h|h
  · rw [uIcc_of_le h] at hr
    apply radial_out hu hr.1
    rw [norm_smul_of_nonneg (by linarith [hr.1] : 0 ≤ r)]
    simpa [hn.ne'] using mul_le_mul_of_nonneg_right hr.2 hn.le
  · rw [uIcc_of_ge h] at hr
    have hr' := (inv_pos.mpr hn).trans_le hr.1
    apply annulus (radial_slit (slit hu) hr')
    · rw [norm_smul_of_nonneg hr'.le]
      simpa [hn.ne'] using mul_le_mul_of_nonneg_right hr.1 hn.le
    · rw [norm_smul_of_nonneg hr'.le]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (mul_nonneg hr'.le hn.le)
        (mul_le_of_le_one_left hn.le hr.2) 2) (bounded hu)

theorem X_connected : IsPreconnected X := by
  have hs : (1:ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hc : ContinuousOn unit slitPlane := (continuous_norm.continuousOn.inv₀
    (fun _ hz => norm_ne_zero_iff.mpr (slitPlane_ne_zero hz))).smul continuousOn_id
  have hi := (starConvex_one_slitPlane.isPathConnected hs).isConnected.isPreconnected.image unit hc
  apply isPreconnected_of_forall_pair
  intro u hu v hv
  obtain ⟨B,hB,hb,hb',hcB⟩ := radial hu
  obtain ⟨D,hD,hd,hd',hcD⟩ := radial hv
  refine ⟨B ∪ unit '' slitPlane ∪ D,union_subset (union_subset hB unit_maps.image_subset) hD,
    Or.inl (Or.inl hb),Or.inr hd,?_⟩
  exact (hcB.union (unit u) hb' (mem_image_of_mem unit (slit hu)) hi).union
    (unit v) (Or.inr ⟨v,slit hv,rfl⟩) hd' hcD

end LeanLibrary.SheetEscape
