module

public import LeanLibrary.ComplexDynamics.CollarExtension.Control

/-! From local ambient changes to an extension on the full inner disk. -/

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

open LeanLibrary.InouShishikura

theorem shrink_change (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (hr₀ : 0 < r) (hr : r < R) (h₀ : f 0 = 0) :
    Related (closedBall 0 r) (fun z => z * deriv f 0) f := by
  let T := Icc (0:ℝ) 1
  let A : Set T := {t | Related (closedBall 0 r) (shrink f 0) (shrink f t)}
  have hm (t : T) : ∀ᶠ u : T in 𝓝 t,
      Related (closedBall 0 r) (shrink f t) (shrink f u) :=
    continuous_subtype_val.continuousAt.eventually (local_change hf hi t.property hr₀ hr)
  have hc : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      filter_upwards [hm t] with u hu
      exact fun he => ht (Related.trans he hu.symm)
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [hm t] with u hu
    exact Related.trans ht hu
  have ha := hc.eq_univ ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,Related.refl _ _⟩
  have hh : (⟨1,right_mem_Icc.mpr zero_le_one⟩ : T) ∈ A := ha.symm ▸ mem_univ _
  change Related (closedBall 0 r) (shrink f 0) (shrink f 1) at hh
  rwa [show shrink f 0 = _ from funext (shrink_initial f),
    show shrink f 1 = f from funext (shrink_final h₀)] at hh

theorem shared_derivative (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hj : InjOn g (ball 0 R))
    (hr₀ : 0 < r) (hr : r < R) (h₀ : f 0 = 0) (h₁ : g 0 = 0) (hd : deriv f 0 = deriv g 0) :
    Related (closedBall 0 r) f g := by
  have hx := shrink_change hf hi hr₀ hr h₀
  rw [hd] at hx
  exact hx.symm.trans (shrink_change hg hj hr₀ hr h₁)

end LeanLibrary.CollarExtension
