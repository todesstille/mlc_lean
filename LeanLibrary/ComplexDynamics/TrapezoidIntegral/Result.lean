module

public import LeanLibrary.ComplexDynamics.TrapezoidIntegral.Coordinates

/-! TrapezoidIntegral — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TrapezoidIntegral

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.GreenTransport
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

theorem fiber (G : ℂ → ℂ) (d l x : ℝ) :
    (∫ y in (0:ℝ)..1, (width d l x:ℂ)*G (line d l x y)) =
    ∫ y in low d l x..high d l x, G ⟨x,y⟩ := by
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun y => G ⟨x,y⟩) (width d l x) (low d l x)
  rw [Complex.real_smul,mul_zero,add_zero,mul_one,
    show low d l x+width d l x = high d l x by unfold width;ring] at he
  rw [intervalIntegral.integral_const_mul]
  exact he

theorem integral (h : Valid d l a b) (hg : ContinuousOn G (trapezoid d l a b)) :
    (∫ z in box a b, (width d l z.re:ℂ)*G (frame d l z)) =
    ∫ z in trapezoid d l a b, G z := by
  have hi : IntegrableOn G (trapezoid d l a b) := hg.integrableOn_compact (compact ..)
  have hc : ContinuousOn (fun z : ℂ => (width d l z.re:ℂ)*G (frame d l z)) (box a b) :=
    (continuous_ofReal.comp ((width_cont d l).comp continuous_re)).continuousOn.mul
      (hg.comp (frame_cont d l).continuousOn (maps h))
  rw [box,trapezoid,integral_verticalRegion (low_cont ..).continuousOn (high_cont ..).continuousOn hi,
    integral_verticalRegion continuousOn_const continuousOn_const (hc.integrableOn_compact (box_compact ..))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simpa only [frame,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (h.2 x hx),integral_Icc_eq_integral_Ioc] using fiber G d l x

theorem closed_open (d l a b : ℝ) : trapezoid d l a b =ᵐ[volume] interior (trapezoid d l a b) := by
  have hf := volume_frontier_verticalRegion_eq_zero (a := a) (b := b)
    (low_cont d l).continuousOn (high_cont d l).continuousOn
  filter_upwards [ae_iff.mpr (show volume {z | ¬ z ∉ frontier (trapezoid d l a b)} = 0 by
    simpa [trapezoid] using hf)] with z hz
  exact ⟨fun h => by
    by_contra he
    exact hz ⟨subset_closure h,he⟩,fun h => interior_subset h⟩

end LeanLibrary.TrapezoidIntegral
