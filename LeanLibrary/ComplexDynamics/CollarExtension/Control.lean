module

public import LeanLibrary.ComplexDynamics.CollarExtension.Shrink

/-! One uniform displacement bound over all pairs of points in the smaller disk. -/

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

private theorem tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} {P : X → Y → Prop} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ p in 𝓝 (x,y), P p.1 p.2) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ K, P t y := by
  let A := {p : X × Y | P p.1 p.2}
  have hh : {x} ×ˢ K ⊆ interior A := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = x at hu
    subst u
    exact mem_interior_iff_mem_nhds.mpr (h v hv)
  obtain ⟨U,V,ho,_,hx,hk,hs⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior hh
  filter_upwards [ho.mem_nhds (hx (mem_singleton x))] with t ht y hy
  exact interior_subset (hs (show (t,y) ∈ U ×ˢ V from ⟨ht,hk hy⟩))

def slopeAt (f : ℂ → ℂ) (t : ℝ) (p : ℂ × ℂ) :=
  dslope f (t*p.2) (t*p.1)

theorem slope_control (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (ht : t ∈ Icc (0:ℝ) 1) (hr : r < R) :
    ∀ᶠ u in 𝓝 t, ∀ p ∈ (closedBall (0:ℂ) r) ×ˢ (closedBall (0:ℂ) r),
      ‖slopeAt f u p - slopeAt f t p‖ < 1/4 * ‖slopeAt f t p‖ := by
  apply tube ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  intro p hp
  have hx := inward ht hp.1 hr
  have hy := inward ht hp.2 hr
  have hc : ContinuousAt (fun q : ℝ × ℂ × ℂ => slopeAt f q.1 q.2) (t,p) :=
    slope_limit (by apply ContinuousAt.tendsto;fun_prop) (by apply ContinuousAt.tendsto;fun_prop) (hf _ hy) (hf _ hx)
  have hd : ContinuousAt (fun q : ℝ × ℂ × ℂ => slopeAt f t q.2) (t,p) :=
    slope_limit (by apply ContinuousAt.tendsto;fun_prop) (by apply ContinuousAt.tendsto;fun_prop) (hf _ hy) (hf _ hx)
  refine ((hc.sub hd).norm.eventually_lt (continuousAt_const.mul hd.norm) ?_)
  change ‖slopeAt f t p - slopeAt f t p‖ < 1/4 * ‖slopeAt f t p‖
  rw [sub_self,norm_zero]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr (slope_nonzero isOpen_ball hf hi hy hx))

def Related (K : Set ℂ) (f g : ℂ → ℂ) :=
  ∃ H, Ambient H ∧ ∀ z ∈ K, H (f z) = g z

theorem Related.refl (K : Set ℂ) (f : ℂ → ℂ) : Related K f f :=
  ⟨_,Ambient.refl,fun _ _ => rfl⟩

theorem Related.symm (h : Related K f g) : Related K g f := by
  obtain ⟨H,hH,hh⟩ := h
  exact ⟨_,hH.symm,fun z hz => H.symm_apply_eq.mpr (hh z hz).symm⟩

theorem Related.trans (h₁ : Related K f g) (h₂ : Related K g h) : Related K f h := by
  obtain ⟨H,hH,hh⟩ := h₁
  obtain ⟨G,hG,hg⟩ := h₂
  exact ⟨_,hH.trans hG,fun z hz => by rw [Homeomorph.trans_apply,hh _ hz,hg _ hz]⟩

theorem local_change (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (ht : t ∈ Icc (0:ℝ) 1) (hr₀ : 0 < r) (hr : r < R) :
    ∀ᶠ u in 𝓝 t, Related (closedBall 0 r) (shrink f t) (shrink f u) := by
  filter_upwards [slope_control hf hi ht hr] with u hu
  refine match_maps (shrink_bounded hf hr₀ ht hr) (mem_closedBall_self hr₀.le)
    (shrink_inj hf hi ht hr) (shrink_zero _ _) (shrink_zero _ _) ?_
  intro x hx y hy
  rw [sub_sub_sub_comm,shrink_diff,shrink_diff,← mul_sub,norm_mul,norm_mul,mul_left_comm (1/4:ℝ)]
  exact mul_le_mul_of_nonneg_left (hu (x,y) ⟨hx,hy⟩).le (norm_nonneg _)

end LeanLibrary.CollarExtension
