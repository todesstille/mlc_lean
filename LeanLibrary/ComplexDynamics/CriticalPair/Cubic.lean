module

public import LeanLibrary.ComplexDynamics.CriticalPair.Roots

/-! The two marked physical inverses and compatibility with the chosen global branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

/-- The selected principal inverse G is defined on the old window. H
is only needed on the closed middle band. -/
structure Pair (f : ℂ → ℂ) (S : Set ℂ) (g G H : ℂ → ℂ) : Prop where
  branch : Branch f S g
  first : First f S G
  left : ∀ y ∈ band, Pulled f S y (G y)
  right : ∀ y ∈ band, Pulled f S y (H y)
  continuous : ContinuousOn H band
  analytic : ∀ y ∈ band, y ≠ criticalValue → AnalyticAt ℂ H y
  coalesce : ∀ y ∈ band, H y = G y ↔ y = criticalValue
  compatible : ∀ u ∈ X, u^2 ∈ band → g u ^ 2 = G (u^2) ∨ g u ^ 2 = H (u^2)

def mate (φ : ℂ → ℂ) (y : ℂ) := φ (secondRoot y ^ 2)

theorem upper_candidate (hu : u ∈ X) (hy : u^2 ∈ band) :
    ∃ v ∈ patch, cover v = up (u^2) ∧ v^2 = RepellingSheet.pre u := by
  have hm := on_base hu
  have hn := imaginary_ne (safe_slit (band_allowed hy).1)
  have he := sign_im hm
  obtain ⟨hl,hh⟩ := solves hm
  rcases lt_or_gt_of_ne hn with h|h
  · have hs : (solve u).im < 0 := neg_of_mul_neg_left (he ▸ h)
      (sub_pos.mpr hl.2).le
    have hc : cover (-solve u) = -u := by
      calc
        _ = -cover (solve u) := by unfold cover;ring
        _ = -u := by rw [hh]
    have hp : 0 < (-u).im := by rw [neg_im];linarith
    exact ⟨-solve u,⟨by rw [neg_im];linarith,by rwa [hc]⟩,
      hc.trans (up_eq (band_allowed hy).slit hp (neg_sq _)).symm,neg_sq _⟩
  · have hs : 0 < (solve u).im := pos_of_mul_pos_left (he ▸ h)
      (sub_pos.mpr hl.2).le
    exact ⟨solve u,⟨hs,by rwa [hh]⟩,hh.trans (up_eq (band_allowed hy).slit h rfl).symm,rfl⟩

theorem cubic_pair (h : Represents f φ) :
    Pair f (φ '' domainV) (step φ) (φ ∘ cubic) (mate φ) := by
  have ha := h.normal.differentiableOn.analyticOnNhd domain_open
  refine ⟨cubic_branch h,⟨principal_cubic h,fun _ hy => cubic_safe h.normal hy⟩,
    ?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    have he := cubic_pulled h (first_mem hy) (by rw [first_cover hy.1,up_sq];exact band_allowed hy)
    rw [first_cover hy.1,up_sq,first_square hy.1] at he
    exact he
  · intro y hy
    have he := cubic_pulled h (second_mem hy) (by rw [second_cover hy.1,up_sq];exact band_allowed hy)
    rw [second_cover hy.1,up_sq] at he
    exact he
  · exact ha.continuousOn.comp (second_continuous.pow 2) (fun _ hy => second_source hy)
  · intro y hy hn
    exact (ha _ (second_source hy)).comp (f := fun z => secondRoot z ^ 2)
      ((second_analytic hy hn).pow 2)
  · intro y hy
    rw [mate,comp_apply,h.normal.injOn.eq_iff (second_source hy) (first_source hy)]
    exact roots_match hy
  intro u hu hy
  obtain ⟨v,hv,he,hp⟩ := upper_candidate hu hy
  have hh := pair_only (first_mem hy) hv.1 (he.trans (first_cover hy.1).symm)
  rw [step_sq _ hu,← hp]
  rcases hh with hh | hh
  · left;rw [hh,first_square hy.1,comp_apply]
  · right;rw [hh];rfl

end LeanLibrary.CriticalPair
