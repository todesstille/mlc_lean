module

public import LeanLibrary.ComplexDynamics.ModelCollar.Chart

/-! Slit avoidance and quantitative polynomial bounds on the collar. -/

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

theorem slit_square (ht : 0 < t.re) : t^2 ∈ slitPlane := by
  rw [mem_slitPlane_iff,pow_two,mul_im,mul_re]
  by_cases h : t.im = 0
  · left;rw [h];nlinarith
  right
  intro he
  apply mul_ne_zero ht.ne' h
  linarith

theorem chart_square (ht : ‖t‖ < 1) : 1 + L t = ((1-t)/(1+t))^2 := by
  have hn := denom ht
  rw [L,div_pow];field_simp;ring

theorem avoids (hz : z ∈ collar) : 1 + z ∈ slitPlane := by
  obtain ⟨t,ht,rfl⟩ := hz
  have hm := (mem_ball_zero_iff.mp ht).trans (show (0.999:ℝ) < 1 by norm_num)
  rw [chart_square hm]
  apply slit_square
  rw [div_re,← add_div]
  refine div_pos ?_ (normSq_pos.mpr (denom hm))
  have hs := (sq_lt_sq₀ (norm_nonneg t) zero_le_one).mpr hm
  rw [norm2] at hs
  rw [sub_re,add_re,sub_im,add_im,one_re,one_im]
  nlinarith

theorem chart_bounds (hz : z ∈ collar) :
    ‖z‖ ≤ 4000000 ∧ 1/4000000 ≤ ‖1+z‖ := by
  obtain ⟨t,ht,rfl⟩ := hz
  have hp := mem_ball_zero_iff.mp ht
  have hm : ‖t‖ < 1 := by linarith
  have hl : 0.001 ≤ ‖1+t‖ := by
    have hh := norm_sub_le (1+t) t
    rw [add_sub_cancel_right,norm_one] at hh
    linarith
  have hr : 0.001 ≤ ‖1-t‖ := by
    have hh := norm_le_norm_sub_add (1:ℂ) t
    rw [norm_one] at hh;linarith
  have hu : ‖1+t‖ ≤ 2 := by
    have hh := norm_add_le (1:ℂ) t
    rw [norm_one] at hh;linarith
  have hs : 0 < ‖1+t‖ := by linarith
  constructor
  · rw [L,norm_div,norm_mul,norm_neg,norm_pow,div_le_iff₀ (sq_pos_of_pos hs)]
    norm_num
    nlinarith
  · rw [chart_square hm,norm_pow,norm_div,div_pow,le_div_iff₀ (sq_pos_of_pos hs)]
    nlinarith [sq_nonneg (‖1-t‖-0.001)]

theorem model_bounds (hz : z ∈ collar) :
    ‖model z‖ ≤ 10^20 ∧ (1/4 ≤ ‖z‖ → 1/10^14 ≤ ‖model z‖) := by
  obtain ⟨hl,hr⟩ := chart_bounds hz
  have hh : ‖1+z‖ ≤ 4000001 := by
    have := norm_add_le (1:ℂ) z
    rw [norm_one] at this;linarith
  rw [model,norm_mul,norm_pow]
  constructor
  · calc
      _ ≤ 4000000 * (4000001:ℝ)^2 := by gcongr
      _ ≤ _ := by norm_num
  · intro hn
    calc
      _ ≤ (1/4:ℝ)*(1/4000000)^2 := by norm_num
      _ ≤ _ := by gcongr

end LeanLibrary.ModelCollar
