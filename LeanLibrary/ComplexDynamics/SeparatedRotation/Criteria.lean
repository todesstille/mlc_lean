module

public import LeanLibrary.ComplexDynamics.SeparatedRotation.Angle

/-! Exclusion of a real cut without estimating a branch of the argument. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeparatedRotation

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

set_option maxHeartbeats 1300000 in
theorem separated_slit (hf : IsSchlicht f) (ht : t ∈ disk)
    (hz : -0.18 ≤ (J t).re) (hs : separated (J t)) : f t ∈ slitPlane := by
  rcases le_total ‖t‖ 0.641 with h0|h0
  · refine test (a := 1.53) (c := 0) hf ht h0 (by norm_num) (by norm_num)
      (by norm_num [poly,Finset.sum_range_succ,Nat.factorial]) (by norm_num [cost]) ?_
    have he := real_part ht hz
    rw [le_div_iff₀ (norm_pos_iff.mpr ht.1)] at he
    exact he
  rcases le_total ‖t‖ 0.65 with h1|h1
  · refine test (a := 1.57) (c := 0.065) hf ht h1 (by norm_num) (by norm_num)
      (by norm_num [poly,Finset.sum_range_succ,Nat.factorial]) (by norm_num [cost]) ?_
    exact angle ht hz hs (by norm_num) h0 (by norm_num [ordinate,minor])
  rcases le_total ‖t‖ 0.7 with h2|h2
  · refine test (a := 1.75) (c := 0.24) hf ht h2 (by norm_num) (by norm_num)
      (by norm_num [poly,Finset.sum_range_succ,Nat.factorial]) (by norm_num [cost]) ?_
    exact angle ht hz hs (by norm_num) h1 (by norm_num [ordinate,minor])
  rcases le_total ‖t‖ 0.76 with h3|h3
  · refine test (a := 2.025) (c := 0.57) hf ht h3 (by norm_num) (by norm_num)
      (by norm_num [poly,Finset.sum_range_succ,Nat.factorial]) (by norm_num [cost]) ?_
    exact angle ht hz hs (by norm_num) h2 (by norm_num [ordinate,minor])
  rcases le_total ‖t‖ 0.79 with h4|h4
  · refine test (a := 2.17) (c := 0.75) hf ht h4 (by norm_num) (by norm_num)
      (by norm_num [poly,Finset.sum_range_succ,Nat.factorial]) (by norm_num [cost]) ?_
    exact angle ht hz hs (by norm_num) h3 (by norm_num [ordinate,minor])
  have h5 : ‖t‖ ≤ 0.8 := by linarith [ht.2]
  refine test (a := 2.23) (c := 0.81) hf ht h5 (by norm_num) (by norm_num)
      (by norm_num [poly,Finset.sum_range_succ,Nat.factorial]) (by norm_num [cost]) ?_
  exact angle ht hz hs (by norm_num) h4 (by norm_num [ordinate,minor])

theorem image_slit (hφ : IsNormalizer φ) (ht : t ∈ disk)
    (hz : -0.18 ≤ (J t).re) (hs : separated (J t)) : SectorPullback.image φ t ∈ slitPlane := by
  have hh := separated_slit (normal_schlicht hφ) ht hz hs
  have hp := Complex.normSq_pos.mpr (slitPlane_ne_zero hh)
  rw [SectorPullback.image_eq,mem_slitPlane_iff,div_re,div_im,
    show (1.14:ℂ).re = 1.14 by norm_num,show (1.14:ℂ).im = 0 by norm_num,
    zero_mul,zero_div,add_zero,zero_mul,zero_div,zero_sub]
  exact (mem_slitPlane_iff.mp hh).imp
    (fun hr => div_pos (mul_pos (by norm_num) hr) hp)
    (fun hi => neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hi) hp.ne'))

end LeanLibrary.SeparatedRotation
