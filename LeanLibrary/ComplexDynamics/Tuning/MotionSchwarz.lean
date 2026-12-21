module

public import LeanLibrary.ComplexDynamics.Tuning.MotionLog

/-! Half-plane Schwarz estimate for the logarithmic stretch of a principal solution. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.RepellingDisk
variable {t w : ℂ}

theorem schwarz_halfplane (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (hu : ∀ t ∈ ball (0:ℂ) 1, (f t).re < R) (ht : ‖t‖ < 1) :
    ‖f t‖ ≤ ‖t‖ * ‖2*(R:ℂ)-f t‖ := by
  have hr := hu 0 (mem_ball_self one_pos)
  rw [h0,zero_re] at hr
  have h (z) (hz : z ∈ ball (0:ℂ) 1) : ‖f z‖ < ‖2*(R:ℂ)-f z‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,mul_re,mul_im,ofReal_re,
      ofReal_im,re_ofNat,im_ofNat]
    nlinarith [mul_pos hr (sub_pos.mpr (hu z hz))]
  have hn (z) (hz : z ∈ ball (0:ℂ) 1) :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (h z hz))
  have hd : DifferentiableOn ℂ (fun z => f z / (2*(R:ℂ)-f z)) (ball 0 1) :=
    hf.div ((differentiableOn_const _).sub hf) hn
  have hm : MapsTo (fun z => f z / (2*(R:ℂ)-f z)) (ball 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff,norm_div]
    exact div_le_one_of_le₀ (h _ hz).le (norm_nonneg _)
  have he := Complex.norm_le_norm_of_mapsTo_ball hd hm (by simp [h0]) ht
  rw [norm_div] at he
  exact (div_le_iff₀ (norm_pos_iff.mpr (hn t (mem_ball_zero_iff.mpr ht)))).mp he

variable {A : ℂ → ℂ ≃ₜ ℂ}

/-- One continuous logarithm, with a bound simultaneously on all small scales.
There is no loss from reducing the argument modulo a full turn. -/
theorem MovingPlane.stretch_bound (h : MovingPlane A) (x : ℂ) (ht : ‖t‖ < 1) :
    ∃ l : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] x, ContinuousAt l z ∧
      Complex.exp (l z) = (A t z-A t x)/(z-x) ∧
      ‖l z‖ ≤ ‖t‖ * ‖2*((-Real.log ‖z-x‖ : ℝ):ℂ)-l z‖ := by
  choose! L hL using fun z (hz : z ≠ x) => h.lift hz
  obtain ⟨δ,hd,hu⟩ := h.uniform x 1 one_pos
  refine ⟨fun z => L z t,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd)]
    with z hz hz'
  obtain ⟨ha,h0,he⟩ := hL z hz
  refine ⟨h.lift_continuous hL ht hz,he _ (mem_ball_zero_iff.mpr ht),
    schwarz_halfplane ha h0 (fun s hs => ?_) ht⟩
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (show z ≠ x from hz))
  apply Real.exp_lt_exp.mp
  rw [← norm_exp,he _ hs,stretch,norm_div,Real.exp_neg,Real.exp_log hn,← one_div]
  exact div_lt_div_of_pos_right (hu s (mem_ball_zero_iff.mp hs).le z
    (by rwa [← dist_eq_norm])) hn

theorem solution_motion (hd : Data μ k R) (hk : k < 1) :
    ∃ A : ℂ → ℂ ≃ₜ ℂ, MovingPlane A ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
      ∃ p u v, 2 ≤ p ∧ Solution (t • μ) p (A t) u v := by
  obtain ⟨p,_,_,hp,_,_,_,_,hs⟩ := measurable_riemann_mapping hk
  have hh (t : ℂ) : ∃ F : ℂ ≃ₜ ℂ, ‖t‖ ≤ 1 → ∃ u v, Solution (t • μ) p F u v := by
    by_cases ht : ‖t‖ ≤ 1
    · obtain ⟨F,u,v,h,_⟩ := hs (disk_data hd ht)
      exact ⟨F,fun _ => ⟨u,v,h⟩⟩
    exact ⟨Homeomorph.refl _,fun h => False.elim (ht h)⟩
  choose A ha using hh
  have he (t : ℂ) (ht : ‖t‖ ≤ 1) : ∃ r u v, 2 ≤ r ∧ Solution (t • μ) r (A t) u v := by
    obtain ⟨u,v,h⟩ := ha t ht
    exact ⟨p,u,v,hp.le,h⟩
  obtain ⟨_,_,h⟩ := ha 0 (by simp)
  refine ⟨A,⟨zero_solution h hp.le hd,holomorphic_motion (A:=fun t => ⇑(A t)) hk hd he,?_⟩,he⟩
  intro z ε hε
  obtain ⟨δ,hδ,hu⟩ := uniform_control hk R (isCompact_singleton (x:=z)) hε
  refine ⟨δ,hδ,fun t ht => ?_⟩
  obtain ⟨u,v,h'⟩ := ha t ht
  exact hu (disk_data hd ht) hp.le h' z rfl

end LeanLibrary.Tuning
