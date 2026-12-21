module

public import LeanLibrary.ComplexDynamics.SectorPullback.Disk

/-! Exterior coordinates at the principal inverse, including the marked endpoint. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorPullback

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem disk_lift (hx : ‖x‖ ≤ 1/3) (hn : x ≠ 0) : ∃ z, 9.89 ≤ ‖z‖ ∧ L z = x := by
  let s := Complex.sqrt (1+x)
  have he : s^2 = 1+x := Complex.sq_sqrt _
  have hs : 0 < s.re := by
    apply (Complex.sqrt_re_pos_iff _).mpr
    rw [mem_slitPlane_iff,add_re,one_re]
    left;linarith [(abs_le.mp (abs_re_le_norm x)).1]
  have hd : 1-s ≠ 0 := by
    intro ht
    rw [← sub_eq_zero.mp ht] at he
    simp [hn] at he
  let z := (1+s)/(1-s)
  have hz : 1 < ‖z‖ := by
    rw [show z = _ from rfl,norm_div,lt_div_iff₀ (norm_pos_iff.mpr hd),one_mul,
      add_comm 1,norm_sub_rev,← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),norm2_sub,norm2_add]
    linarith
  have ha : 1+z = 2/(1-s) := by unfold z;field_simp;ring
  have hh : L z = x := by
    rw [L,ha]; unfold z
    field_simp
    linear_combination 4*he
  refine ⟨z,?_,hh⟩
  have ht := norm_add_le (1:ℂ) z
  rw [norm_one] at ht
  have hn' : 1+z ≠ 0 := by rw [ha];exact div_ne_zero (by norm_num) hd
  rw [← hh,L,norm_div,norm_mul,norm_neg,norm_ofNat,norm_pow,
    div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn'))] at hx
  have hp := pow_le_pow_left₀ (norm_nonneg _) ht 2
  by_contra! h
  nlinarith [mul_neg_of_pos_of_neg (show 0 < ‖z‖-1 by linarith)
    (show ‖z‖-9.89 < 0 by linarith)]

theorem sectorImage.model (hy : sectorImage y) : model (cubic y) = y := by
  by_cases hn : y = criticalValue
  · rw [hn,cubic_value]
    norm_num [InouShishikura.model,criticalValue,sourcePoint]
  · exact cubic_right (hy.window hn).1

theorem principal_label (hy : sectorImage y) :
    ∃ t ∈ disk, 9.89 ≤ ‖J t‖ ∧ param t = cubic y ∧ Q (J t) = -4/y := by
  have hn : cubic y ≠ 0 := by
    intro he
    apply hy.small.1
    rw [← hy.model,he]; simp [model]
  obtain ⟨z,hz,h⟩ := disk_lift (main_disk hy) hn
  have he : z ∉ inflated := fun hh => by nlinarith [inflated_norm hh]
  obtain ⟨t,ht,ht'⟩ := ellipse_solution he
  refine ⟨t,ht,by rwa [ht'],by rwa [param_eq ht.1,ht'],?_⟩
  rw [ht',← model_identity (by linarith : 1 < ‖z‖),h,hy.model]

end LeanLibrary.SectorPullback
