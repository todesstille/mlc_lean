module

public import LeanLibrary.ComplexDynamics.KoenigsGerms.Repelling

/-! KoenigsGerms — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.KoenigsGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

theorem Linear.nonzero (h : Linear f x a u v) : a ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans h.expands)

theorem Linear.center (h : Linear f x a u v) : v 0 = x := by
  simpa only [h.origin] using h.regular.left.self_of_nhds

theorem Linear.inverse (h : Linear f x a u v) : AnalyticAt ℂ v 0 := by
  simpa only [h.origin] using h.regular.inverse

theorem Linear.cancel (h : Linear f x a u v) : ∀ᶠ z in 𝓝 (0 : ℂ), u (v z) = z := by
  simpa only [h.origin] using h.regular.right

theorem Linear.normal (h : Linear f x a u v) : HasDerivAt v 1 0 := by
  simpa using HasDerivAt.of_local_left_inverse h.inverse.continuousAt
    (show HasDerivAt u 1 (v 0) by
      rw [h.center,← h.tangent]
      exact h.regular.analytic.differentiableAt.hasDerivAt)
    one_ne_zero h.cancel

theorem Linear.window (h : Linear f x a u v) (hs : Set ℂ) (hx : hs ∈ 𝓝 x) :
    ∃ r > (0:ℝ), MapsTo v (ball 0 r) hs ∧ InjOn v (ball 0 r) ∧
      ∀ z ∈ ball (0:ℂ) r, AnalyticAt ℂ v z ∧ AnalyticAt ℂ u (v z) ∧
        u (v z) = z ∧ f (v z) = v (a*z) := by
  have ht := h.inverse.continuousAt.tendsto
  rw [h.center] at ht
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp ((ht.eventually (eventually_mem_set.mpr hx)).and
    (h.inverse.eventually_analyticAt.and ((ht.eventually h.regular.analytic.eventually_analyticAt).and
    (h.cancel.and h.law'))))
  refine ⟨r,hr,fun _ hz => (he hz).1,?_,fun _ hz => (he hz).2⟩
  exact (show LeftInvOn u v (ball 0 r) from fun _ hz => (he hz).2.2.2.1).injOn

/-- Two actual linearizations normalized to derivative one.
Neither the periods nor the sizes of their neighborhoods are bounded. -/
theorem both {Φ : ℂ ≃ₜ ℂ} (h : PairAt f g x y a b Φ) :
    ∃ u v U V, Linear f x a u v ∧ Linear g y b U V := by
  obtain ⟨u,v,hu⟩ := linearize h.first h.left h.derivative h.repelling
  obtain ⟨U,V,hU⟩ := linearize h.second h.right h.derivative' h.repelling'
  exact ⟨u,v,U,V,hu,hU⟩

end LeanLibrary.KoenigsGerms
