module

public import LeanLibrary.ComplexDynamics.SheetEscape.Connected

/-! Uniform drift near the primary end for the cubic maps. -/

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

theorem primary_end (hu : u ∈ X) (hh : 266 ≤ ‖project u‖) :
    0 < u.re ∧ ‖u‖^2 ≤ 4/266 := by
  refine ⟨hu.2.2.2.resolve_right (fun h => hh.not_gt h.2),?_⟩
  rw [project_norm,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu.1))] at hh
  linarith

theorem label_small (hu : u ∈ X) (he : 29 < ‖exterior u‖) : ‖label u‖ ≤ 1/5 := by
  obtain ⟨ht,hv⟩ := label_spec hu
  have hc : ‖J (label u)‖ ≤ 1.14 / ‖label u‖ + 0.1*‖label u‖ + 0.18 := by
    unfold J
    refine le_trans (norm_sub_le _ _) (le_trans (add_le_add_left (norm_add_le _ _) _) ?_)
    rw [norm_mul,norm_mul,norm_inv,div_eq_mul_inv]
    norm_num
  rw [hv] at hc
  by_contra! h
  have hq : 1.14 / ‖label u‖ ≤ 6 := by
    rw [div_le_iff₀ (by linarith : 0 < ‖label u‖)]; linarith
  linarith [ht.2]

theorem model_near (hz : 29 < ‖z‖) : ‖Q z - z - 10‖ < 2 := by
  have he := (ExteriorStep.inner_model (show 20.87 ≤ ‖z‖ by linarith)).2
  have hh : 25 < ‖z - 3.25‖ := by
    have hl := norm_sub_norm_le z (3.25:ℂ)
    norm_num at hl;linarith
  have hp : ‖49 / (z - 3.25)‖ ≤ 49/25 := by
    rw [norm_div,norm_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh.le
  linarith [norm_le_norm_sub_add (Q z - z - 10) (49/(z-3.25))]

theorem cubic_estimate (hφ : IsNormalizer φ) (hu : u ∈ X) (he : 29 < ‖exterior u‖) :
    ‖project u - project (step φ u) - 10‖ ≤ 5 := by
  have h := model_near he
  rw [exterior_equation (on_base hu),← project] at h
  have hd := displacement hφ hu (label_small hu he)
  rw [show project u - project (step φ u) - 10 =
    (project u - exterior u - 10) - (project (step φ u) - exterior u) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

theorem cubic_drift (hφ : IsNormalizer φ) (hu : u ∈ X) (hh : 266 ≤ ‖project u‖) :
    ‖project u - project (step φ u) - 10‖ ≤ 5 := by
  obtain ⟨hr,hs⟩ := primary_end hu hh
  have he := primary_large hr hs
  exact cubic_estimate hφ hu he

end LeanLibrary.SheetEscape
