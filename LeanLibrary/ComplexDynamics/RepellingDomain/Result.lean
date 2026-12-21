module

public import LeanLibrary.ComplexDynamics.RepellingDomain.Surface

/-! The inverse sheet stays beyond the enlarged ellipse throughout X. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingDomain

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

theorem exclude_annulus (hz : separated z) (hl : 1/20 ≤ ‖Q z‖) (hu : ‖Q z‖ ≤ 266) :
    z ∉ inflated := by
  refine exclusion hz (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · exact (hz.above h.le).not_ge hu
  · exact (hz.below h.le).not_ge hl

theorem exclude_primary (hu : 0 < u.re) (hn : ‖u‖^2 ≤ 4/266) : exterior u ∉ inflated := by
  intro he
  nlinarith [primary_large hu hn,inflated_norm he]

theorem outside_inflated (hu : u ∈ X) : exterior u ∉ inflated := by
  have hb := on_base hu
  have hs : separated (exterior u) := ⟨outside hb,disks hb⟩
  have ht : Q (exterior u) = project u := exterior_equation hb
  rcases le_or_gt ‖project u‖ 266 with he|he
  · exact exclude_annulus hs (by rw [ht];exact hu.2.1.le) (ht ▸ he)
  have hh := hu.2.2.2.resolve_right (fun h => h.2.not_ge he.le)
  rw [project_norm,lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu.1))] at he
  exact exclude_primary hh (by linarith)

theorem pre_mem (hu : u ∈ X) : pre u ∈ domainV :=
  Or.inr ⟨exterior u,fun he => outside_inflated hu (ellipse_subset he),exterior_model (on_base hu)⟩

theorem pre_nonzero (hu : u ∈ base) : pre u ≠ 0 :=
  pow_ne_zero 2 (fun he => by
    have hh := positive_re hu
    rw [he,zero_re] at hh
    exact lt_irrefl _ hh)

theorem pre_real (hu : u ∈ base) (hi : (pre u).im = 0) : 0 < (pre u).re := by
  have hx := positive_re hu
  rw [RepellingSheet.pre,pow_two,mul_im,mul_comm (solve u).im,← two_mul] at hi
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (by norm_num))).resolve_left hx.ne'
  rw [RepellingSheet.pre,pow_two,mul_re,hz]; nlinarith

theorem exterior_not_positive (hu : u ∈ base) :
    (exterior u).im = 0 → (exterior u).re < 0 := by
  intro hi
  by_contra! hle
  have he : exterior u = ↑(exterior u).re := by apply Complex.ext <;> simp [hi]
  have hs := exterior_model hu
  conv_lhs at hs => rw [he,L]
  have hh : (↑(-4*(exterior u).re / (1+(exterior u).re)^2 : ℝ):ℂ) = pre u := by
    push_cast;exact hs
  have hd := pre_real hu (by rw [← hh,ofReal_im])
  rw [← hh,ofReal_re] at hd
  exact hd.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hle) (sq_nonneg _))

/-- The selected preimage lies in the prescribed representation, for each
normalizer, including on the crossings of the two sheets. -/
theorem inverse_step (h : Represents f φ) (hu : u ∈ X) :
    φ (pre u) ∈ φ '' domainV ∧ f (φ (pre u)) = u^2 := by
  have hh := pre_mem hu
  exact ⟨mem_image_of_mem _ hh,(h.equation hh).trans (pre_equation (on_base hu))⟩

end LeanLibrary.RepellingDomain
