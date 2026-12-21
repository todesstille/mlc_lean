module

public import LeanLibrary.ComplexDynamics.PlaneExtension.Result
public import LeanLibrary.ComplexDynamics.SignedOrbit.Result

/-! Continuous nonzero divided differences on the diagonal and off it. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CollarExtension

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

open LeanLibrary.PlaneExtension LeanLibrary.AnalyticMotion
open LeanLibrary.InouShishikuraDomain LeanLibrary.ModelCollar LeanLibrary.ParabolicReturn
variable {f g h : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {K S V : Set ℂ} {t u r R : ℝ}
variable {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}

/-- Joint continuity, with derivative values on the diagonal. -/
theorem slope_limit {ι : Type*} {l : Filter ι} {X Y : ι → ℂ}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ f y) :
    Tendsto (fun i => dslope f (X i) (Y i)) l (𝓝 (dslope f x y)) := by
  by_cases he : y = x
  · subst y
    rw [dslope_same]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r,hr,hb⟩ := (stationary hf).chords (half_pos hε)
    obtain ⟨_,hc⟩ := hb.exists
    have hd := (hf.deriv.continuousAt.tendsto.comp hx)
    filter_upwards [hx.eventually_mem (ball_mem_nhds x hr),
      hy.eventually_mem (ball_mem_nhds x hr),Metric.tendsto_nhds.mp hd ε hε] with i hi hj hk
    by_cases he' : Y i = X i
    · rw [he',dslope_same];exact hk
    have ht := hc _ hi _ hj
    rw [← sub_smul_dslope,smul_eq_mul,mul_comm (deriv f x),← mul_sub,norm_mul,mul_comm (ε/2)] at ht
    rw [dist_eq_norm]
    exact (le_of_mul_le_mul_left ht (norm_pos_iff.mpr (sub_ne_zero.mpr he'))).trans_lt
      (half_lt_self hε)
  rw [dslope_of_ne _ he,slope_def_field]
  have h := ((hg.continuousAt.tendsto.comp hy).sub (hf.continuousAt.tendsto.comp hx)).div
    (hy.sub hx) (sub_ne_zero.mpr he)
  apply h.congr'
  filter_upwards [(hy.sub hx).eventually (eventually_ne_nhds (sub_ne_zero.mpr he))] with i hi
  rw [dslope_of_ne _ (sub_ne_zero.mp hi),slope_def_field];rfl

theorem slope_nonzero (ho : IsOpen S) (hf : AnalyticOnNhd ℂ f S)
    (hi : InjOn f S) (hx : x ∈ S) (hy : y ∈ S) : dslope f x y ≠ 0 := by
  by_cases he : y = x
  · subst y
    rw [dslope_same]
    exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hf _ hx)).mp ⟨_,ho.mem_nhds hx,hi⟩
  rw [dslope_of_ne _ he,slope_def_field]
  exact div_ne_zero (sub_ne_zero.mpr fun h => he (hi hy hx h)) (sub_ne_zero.mpr he)

end LeanLibrary.CollarExtension
