module

public import LeanLibrary.ComplexDynamics.TrapezoidGreen.Result

/-! Green formula for a continuous weakly differentiable field on a holomorphic image. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TrapezoidTransport

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

open LeanLibrary.TrapezoidIntegral

open LeanLibrary.TrapezoidGreen

variable {D : ℂ → ℂ} {Ω : Opens ℂ} {K : Set ℂ} {u : ℕ → ℂ → ℂ}

/-- Coefficient of the pulled back one-form. -/
def pull (F D : ℂ → ℂ) (z : ℂ) := F (D z)*deriv D z

theorem smooth_image (h : Valid d l a b) (ha : AnalyticOnNhd ℂ D (trapezoid d l a b))
    (hi : InjOn D (interior (trapezoid d l a b))) (hf : ContDiff ℝ 1 F) :
    boundary (pull F D) d l a b = 2*I*∫ z in D '' interior (trapezoid d l a b),
      conjWirtingerDeriv F z 1 := by
  let V := {z | AnalyticAt ℂ D z}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hz =>
    (show AnalyticAt ℂ D _ from hz).eventually_analyticAt
  have hh : AnalyticOnNhd ℂ D V := fun _ hz => hz
  have hc : ContDiffOn ℝ 1 (pull F D) V :=
    (hf.comp_contDiffOn ((hh.contDiffOn ho.uniqueDiffOn).restrict_scalars ℝ)).mul
      ((hh.deriv.contDiffOn ho.uniqueDiffOn).restrict_scalars ℝ)
  rw [TrapezoidGreen.smooth h ho (fun z hz => ha z hz) hc,
    GreenTransport.image_integral isOpen_interior (ha.mono interior_subset) hi
      (hf.differentiable one_ne_zero), setIntegral_congr_set (closed_open d l a b)]
  rfl

theorem edge_limit (hk : IsCompact K) (ha : AnalyticOnNhd ℂ D K)
    (hu : ∀ n, Continuous (u n)) (hf : ContinuousOn F (D '' K))
    (ht : TendstoUniformlyOn u F atTop (D '' K)) {γ : ℝ → ℂ} {v : ℂ}
    (hc : ContinuousOn γ (uIcc a b)) (hs : MapsTo γ (uIcc a b) K) :
    Tendsto (fun n => ∫ t in a..b, pull (u n) D (γ t)*v) atTop
      (𝓝 (∫ t in a..b, pull F D (γ t)*v)) := by
  have hh : IntervalIntegrable (fun t => deriv D (γ t) * v) volume a b :=
    ((ha.deriv.continuousOn.comp hc hs).mul continuousOn_const).intervalIntegrable
  simpa only [pull,mul_assoc,comp_apply] using InteriorDbar.boundary_limit
    (hk.image_of_continuousOn ha.continuousOn) hu hf ht
    (ha.continuousOn.comp hc hs) ((mapsTo_image D K).comp hs) hh

theorem sides (h : Valid d l a b) (x : ℝ) (hx : x ∈ Icc a b) :
    bottom d l x ∈ trapezoid d l a b ∧ bottom (-d) (1-l) x ∈ trapezoid d l a b := by
  rw [← TrapezoidGreen.reverse]
  exact ⟨mem.mpr ⟨hx,le_rfl,h.2 _ hx⟩,mem.mpr ⟨hx,h.2 _ hx,le_rfl⟩⟩

end LeanLibrary.TrapezoidTransport
