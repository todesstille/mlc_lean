module

public import LeanLibrary.ComplexDynamics.TrapezoidGreen.Curl

/-! TrapezoidGreen — Projected. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TrapezoidGreen

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

open LeanLibrary.TrapezoidIntegral

theorem projected (h : Valid d l a b) (ho : IsOpen U) (hu : trapezoid d l a b ⊆ U)
    (hf : ContDiffOn ℝ 1 F U) :
    (∫ x in a..b, P d l F ⟨x,0⟩ - P d l F ⟨x,1⟩) +
    (∫ y in (0:ℝ)..1, Q d l F ⟨b,y⟩ - Q d l F ⟨a,y⟩) =
      2*I * ∫ z in trapezoid d l a b, conjWirtingerDeriv F z 1 := by
  have hm := (maps h).mono_right hu
  have hd {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc (0:ℝ) 1) :
      DifferentiableAt ℝ F (line d l x y) :=
    (hf.differentiableOn one_ne_zero).differentiableAt
      (ho.mem_nhds (hm (x := (⟨x,y⟩:ℂ)) (box_mem.mpr ⟨hx,hy⟩)))
  have ht := hf.continuousOn_fderiv_of_isOpen ho le_rfl
  have he := ht.comp (frame_cont d l).continuousOn hm
  have hc := hf.continuousOn.comp (frame_cont d l).continuousOn hm
  have hx : Continuous (fun z : ℂ => dx d z.im) :=
    (continuous_iff_continuousAt.mpr fun _ => (dx_diff d _).continuousAt).comp continuous_im
  have hy : Continuous (fun z : ℂ => dy d l z.re) :=
    (continuous_iff_continuousAt.mpr fun _ => (dy_diff d l _).continuousAt).comp continuous_re
  have hp : IntegrableOn (Py d l F) (box a b) :=
    (((he.clm_apply hy.continuousOn).mul hx.continuousOn).add
      (hc.mul continuousOn_const)).integrableOn_compact (box_compact a b)
  have hq : IntegrableOn (Qx d l F) (box a b) :=
    (((he.clm_apply hx.continuousOn).mul hy.continuousOn).add
      (hc.mul continuousOn_const)).integrableOn_compact (box_compact a b)
  have h₁ := integral_graphs_sub_eq_neg_integral_verticalRegion (P := P d l F)
    (lower := fun _ => 0) (upper := fun _ => 1) h.1 continuousOn_const continuousOn_const
    (fun _ _ => zero_le_one)
    (fun _ h₁ _ h₂ => (vertical (hd h₁ h₂)).continuousAt.continuousWithinAt)
    (fun _ h₁ _ h₂ => vertical (hd h₁ (Ioo_subset_Icc_self h₂))) hp
  have hq' := hq
  rw [TrapezoidIntegral.horizontal] at hq'
  have h₂ := integral_graphs_sub_eq_integral_horizontalRegion (Q := Q d l F) zero_le_one
    continuousOn_const continuousOn_const (fun _ _ => h.1)
    (fun _ h₁ _ h₂ => (horizontal (hd h₂ h₁)).continuousAt.continuousWithinAt)
    (fun _ h₁ _ h₂ => horizontal (hd (Ioo_subset_Icc_self h₂) h₁)) hq'
  rw [← TrapezoidIntegral.horizontal] at h₂
  have hg : ContinuousOn (fun z => 2*I*conjWirtingerDeriv F z 1) (trapezoid d l a b) := by
    simp only [conjWirtingerDeriv_apply,smul_eq_mul,mul_one]
    exact (continuousOn_const.mul (continuousOn_const.mul
      ((ht.clm_apply continuousOn_const).add
      (continuousOn_const.mul (ht.clm_apply continuousOn_const))))).mono hu
  rw [h₁,h₂,add_comm,← sub_eq_add_neg,← integral_const_mul,← TrapezoidIntegral.integral h hg]
  rw [show verticalRegion a b (fun _ => 0) (fun _ => 1) = box a b from rfl,← integral_sub hq hp]
  exact setIntegral_congr_fun (box_compact a b).measurableSet (fun z _ => curl d l F z)

end LeanLibrary.TrapezoidGreen
