module

public import LeanLibrary.ComplexDynamics.PeriodExtension.Extension

/-! PeriodExtension — Lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodExtension

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

open LeanLibrary.KoenigsGerms

open LeanLibrary.Surgery LeanLibrary.Tuning
variable {U V H J l : ℂ → ℂ} {Φ : ℂ ≃ₜ ℂ}

open LeanLibrary.OrientedGerms
variable {M L W d : ℂ} {F G : ℂ → ℂ}

structure Displacement (H l : ℂ → ℂ) (b d : ℂ) : Prop where
  local_rel : ∀ᶠ z in 𝓝[≠] (0:ℂ), ContinuousAt l z ∧ Complex.exp (l z) * z = H z ∧
        l (b*z) = l z + d

def inverse_offset (l J : ℂ → ℂ) (z : ℂ) := -l (J z)

theorem Displacement.inverse (hc : Displacement H l b d) (h : Similar H J b a) :
    Displacement J (inverse_offset l J) a (-d) := by
  constructor
  filter_upwards [h.back.punctured.eventually hc.local_rel,
    h.back.cont.filter_mono nhdsWithin_le_nhds,h.backward.filter_mono nhdsWithin_le_nhds,
    h.right.filter_mono nhdsWithin_le_nhds] with z hz ht he hr
  refine ⟨(hz.1.comp ht).neg,?_,?_⟩
  · have hh := hz.2.1
    rw [hr] at hh
    rw [inverse_offset,Complex.exp_neg,inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _),hh]
  · rw [inverse_offset,inverse_offset,he,hz.2.2,neg_add]

theorem far_left {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] (0:ℂ), p z) :
    ∃ r : ℝ, ∀ z : ℂ, z.re < r → p (Complex.exp z) := by
  obtain ⟨t,ht,he⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hp)
  exact ⟨Real.log t,fun z hz => he (by
    rw [dist_zero_right,Complex.norm_exp,← Real.lt_log_iff_exp_lt ht]
    exact hz) (Complex.exp_ne_zero z)⟩

theorem Displacement.lift (hc : Displacement H l b d) (hM : 0 < M.re) (hm : Complex.exp M = b) :
    ∃ F : ℂ → ℂ, Deck F M (M+d) ∧
      ∃ r : ℝ, ∀ z : ℂ, z.re < r → F z = z + l (Complex.exp z) := by
  obtain ⟨r,hr⟩ := far_left hc.local_rel
  let f (z : ℂ) := z + l (Complex.exp z)
  have he (z : ℂ) (hz : z.re < r) : f (z+M) = f z+(M+d) := by
    unfold f
    rw [Complex.exp_add,hm,mul_comm _ b,(hr z hz).2.2]
    ring
  have hv (z : ℂ) (_ : z.re < r) : f (z+vertical) = f z+vertical := by
    unfold f
    rw [show Complex.exp (z+vertical) = Complex.exp z from Complex.exp_periodic z]
    ring
  obtain ⟨F,hF,hg⟩ := extend hM (fun z hz => continuousAt_id.add
    ((hr z hz).1.comp Complex.continuous_exp.continuousAt)) he hv
  exact ⟨F,hF,r,hg⟩

theorem Displacement.project (hc : Displacement H l b d)
    (he : ∀ z : ℂ, z.re < r → F z = z + l (Complex.exp z)) :
    ∃ t : ℝ, ∀ z : ℂ, z.re < t → Complex.exp (F z) = H (Complex.exp z) := by
  obtain ⟨s,hs⟩ := far_left hc.local_rel
  refine ⟨min r s,fun z hz => ?_⟩
  rw [he z (lt_min_iff.mp hz).1,Complex.exp_add,mul_comm,(hs z (lt_min_iff.mp hz).2).2.1]

theorem height (hH : Direct H 0 0)
    (he : ∀ z : ℂ, z.re < r → Complex.exp (F z) = H (Complex.exp z)) (t : ℝ) :
    ∃ s : ℝ, ∀ z : ℂ, z.re < s → (F z).re < t := by
  obtain ⟨s,hs⟩ := far_left (hH.punctured.eventually
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (Real.exp_pos t)) :
      ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ ball (0:ℂ) (Real.exp t)))
  refine ⟨min r s,fun z hz => ?_⟩
  have hu := mem_ball.mp (hs z (lt_min_iff.mp hz).2)
  rwa [dist_zero_right,← he z (lt_min_iff.mp hz).1,Complex.norm_exp,Real.exp_lt_exp] at hu

end LeanLibrary.PeriodExtension
