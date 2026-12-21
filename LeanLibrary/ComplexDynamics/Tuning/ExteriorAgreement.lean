module

public import LeanLibrary.ComplexDynamics.Tuning.PulledMotion
public import LeanLibrary.ComplexDynamics.Tuning.InverseTrace
public import LeanLibrary.ComplexDynamics.Tuning.Collar

/-! Uniqueness on the entire external domain from a common slope at infinity.
This argument uses escape, connectedness and the quadratic equation only. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

theorem difference_bound (hl : Tendsto (fun z => G z - H z) (cobounded ℂ) (𝓝 b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖G z - H z‖ ≤ C := by
  let S := {z | ‖G z - H z‖ ≥ ‖b‖ + 1}
  have hb : IsBounded S := isBounded_def.mpr
    ((hl.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hz => not_le.mpr hz)
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.image
    (G.continuous.sub H.continuous)).isBounded.exists_norm_le
  refine ⟨max C (‖b‖+1),le_max_of_le_right (by positivity),fun z => ?_⟩
  by_cases hz : z ∈ S
  · exact le_max_of_le_left (hC _ (mem_image_of_mem _ (subset_closure hz)))
  exact le_max_of_le_right (not_le.mp hz).le

theorem large_equal_on {G H : ℂ → ℂ} (hm : MapsTo f E E) (hg : ∀ z ∈ E, G (f z) = quadraticMap d (G z))
    (hh : ∀ z ∈ E, H (f z) = quadraticMap d (H z)) (hc : 0 ≤ C)
    (hb : ∀ z ∈ E, ‖G z - H z‖ ≤ C) (hz : z ∈ E) (hl : C + ‖d‖ + 3 < ‖G z‖) :
    G z = H z := by
  have grow (n : ℕ) : C + ‖d‖ + 3 < ‖G (f^[n] z)‖ ∧
      2^n * ‖G z - H z‖ ≤ ‖G (f^[n] z) - H (f^[n] z)‖ := by
    induction n with
    | zero => simpa using hl
    | succ n ih =>
      have hn := hm.iterate n hz
      have hsum : 2 ≤ ‖G (f^[n] z) + H (f^[n] z)‖ := by
        have h := norm_sub_norm_le (G (f^[n] z) + G (f^[n] z)) (G (f^[n] z) - H (f^[n] z))
        rw [show ∀ x y : ℂ, x+x-(x-y) = x+y from fun x y => by ring,
          ← two_mul,norm_mul,Complex.norm_ofNat] at h
        linarith [hb (f^[n] z) hn,norm_nonneg d,ih.1]
      rw [iterate_succ_apply',hg _ hn,hh _ hn]
      constructor
      · have ht := norm_sub_norm_le ((G (f^[n] z))^2) (-d)
        rw [sub_neg_eq_add,norm_neg,norm_pow] at ht
        change C + ‖d‖ + 3 < ‖G (f^[n] z) ^ 2 + d‖
        nlinarith [ih.1,norm_nonneg d]
      · rw [show ∀ x y, quadraticMap d x - quadraticMap d y = (x+y)*(x-y)
            from fun x y => by simp [quadraticMap]; ring,
          norm_mul,pow_succ',mul_assoc]
        exact mul_le_mul hsum ih.2 (by positivity) (norm_nonneg _)
  by_contra h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / ‖G z - H z‖) (by norm_num : (1:ℝ) < 2)
  exact (not_lt.mpr ((grow n).2.trans (hb _ (hm.iterate n hz)))) ((div_lt_iff₀ hp).mp hn)

theorem large_equal (hm : MapsTo f E E) (hg : ∀ z ∈ E, G (f z) = quadraticMap d (G z))
    (hh : ∀ z ∈ E, H (f z) = quadraticMap d (H z)) (hc : 0 ≤ C)
    (hb : ∀ z, ‖G z - H z‖ ≤ C) (hz : z ∈ E) (hl : C + ‖d‖ + 3 < ‖G z‖) :
    G z = H z := by
  exact large_equal_on hm hg hh hc (fun z _ => hb z) hz hl

/-- Bounded differences on an invariant set suffice. Neither map is
required to extend through a pole or across the boundary of the set. -/
theorem bounded_agreement {G H : ℂ → ℂ} (hE : IsPreconnected E)
    (hf : Continuous f) (hm : MapsTo f E E) (hG : ContinuousOn G E) (hH : ContinuousOn H E)
    (he : ∀ z ∈ E, Tendsto (fun n : ℕ => G (f^[n] z)) atTop (cobounded ℂ))
    (hg : ∀ z ∈ E, G (f z) = quadraticMap d (G z))
    (hh : ∀ z ∈ E, H (f z) = quadraticMap d (H z))
    (hn : ∀ z ∈ E, G z ≠ 0) (hc : 0 ≤ C) (hb : ∀ z ∈ E, ‖G z - H z‖ ≤ C) :
    EqOn G H E := by
  have far (z : ℂ) (hz : z ∈ E) : ∃ n : ℕ, C + ‖d‖ + 3 < ‖G (f^[n] z)‖ :=
    ((tendsto_norm_cobounded_atTop.comp (he z hz)).eventually
      (eventually_gt_atTop _)).exists
  have near (n : ℕ) (z : ℂ) (hz : z ∈ E) (heq : G z = H z)
      (hx : C + ‖d‖ + 3 < ‖G (f^[n] z)‖) : G =ᶠ[𝓝[E] z] H := by
    induction n generalizing z with
    | zero =>
      filter_upwards [self_mem_nhdsWithin,(hG z hz).norm.eventually (lt_mem_nhds hx)] with y hy h
      exact large_equal_on hm hg hh hc hb hy h
    | succ n ih =>
      have ht := ih (f z) (hm hz) (by rw [hg _ hz,hh _ hz,heq]) hx
      have hh' : G z + H z ≠ 0 := by rw [← heq,← two_mul]; exact mul_ne_zero two_ne_zero (hn z hz)
      filter_upwards [self_mem_nhdsWithin,
        (hf.continuousWithinAt.tendsto_nhdsWithin hm).eventually ht,
        ((hG z hz).add (hH z hz)).tendsto.eventually_ne hh']
        with y hy h h'
      change G (f y) = H (f y) at h
      rw [hg _ hy,hh _ hy] at h
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel
        (show (G y)^2 + d = (H y)^2 + d from h))).resolve_right fun he =>
          h' (show G y + H y = 0 by rw [he,neg_add_cancel])
  have both (z : ℂ) (hz : z ∈ E) : ∀ᶠ y in 𝓝[E] z, G z = H z ↔ G y = H y := by
    by_cases h : G z = H z
    · obtain ⟨n,hn⟩ := far z hz
      exact (near n z hz h hn).mono fun _ he => iff_of_true h he
    filter_upwards [((hG z hz).sub (hH z hz)).tendsto.eventually_ne (sub_ne_zero.mpr h)]
      with y hy using iff_of_false h (sub_ne_zero.mp hy)
  intro z hz
  obtain ⟨n,hn⟩ := far z hz
  have hi := hm.iterate n hz
  exact (hE.induction₂ (fun x y => G x = H x ↔ G y = H y) both
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hi hz).mp
    (large_equal_on hm hg hh hc hb hi hn)

/-- Equality propagates inwards along an arbitrary escaping orbit. The
condition on the source avoids having to recognize any target marking. -/
theorem exterior_agreement (hE : IsPreconnected E) (hf : Continuous f) (hm : MapsTo f E E)
    (he : ∀ z ∈ E, Tendsto (fun n : ℕ => f^[n] z) atTop (cobounded ℂ))
    (hg : ∀ z ∈ E, G (f z) = quadraticMap d (G z))
    (hh : ∀ z ∈ E, H (f z) = quadraticMap d (H z))
    (hn : ∀ z ∈ E, G z ≠ 0) (hl : Tendsto (fun z => G z - H z) (cobounded ℂ) (𝓝 b)) :
    EqOn G H E := by
  obtain ⟨C,hc,hb⟩ := difference_bound hl
  exact bounded_agreement hE hf hm G.continuous.continuousOn H.continuous.continuousOn
    (fun z hz => (homeo_infinity G).comp (he z hz)) hg hh hn hc (fun z _ => hb z)

end Variation

end LeanLibrary.Tuning
