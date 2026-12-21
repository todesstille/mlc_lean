module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem eventually_slice {f : Family} {q : ℕ} {c : ℂ} {R : ℝ}
    (hw : Window f q c R)
    (ho : analyticOrderAt (gap (f 0) q) c = ↑(q + 1))
    (hst : ∀ᶠ t in 𝓝 (0 : ℂ), RegularSlice f q c R t) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Slice (f t) q c R := by
  -- BEGIN PROOF
  obtain ⟨ε, hε, hregular⟩ := Metric.nhds_basis_ball.mem_iff.mp hst
  let D : ℂ × ℂ → ℂ := fun p ↦ p.2 - step f q p
  have hD (t : ℂ) (ht : t ∈ ball (0 : ℂ) ε) (z : ℂ) (hz : z ∈ closedBall c R) :
      AnalyticAt ℂ D (t, z) :=
    analyticAt_snd.fun_sub ((hregular ht).regular q le_rfl z hz)
  have hboundary (t : ℂ) (ht : t ∈ ball (0 : ℂ) ε) (z : ℂ) (hz : z ∈ sphere c R) :
      D (t, z) ≠ 0 :=
    (hregular ht).boundary z hz
  have hgap : AnalyticOnNhd ℂ (gap (f 0) q) (closedBall c R) :=
    fun z hz ↦ gap_analytic (hw.regular q le_rfl z hz).curry_right
  have hcenter : (rootsIn (f 0) q c R).card = q + 1 := by
    have hroots := hgap.zeroMultiset_eq_replicate (mem_ball_self hw.pos) ho
      (fun z hz hne hzero ↦ hne (hw.only z (ball_subset_closedBall hz) hzero))
    rw [rootsIn, hroots, Multiset.card_replicate]
  filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
  have hs := hregular ht
  refine ⟨fun i hi z hz ↦ (hs.regular i hi z hz).curry_right, hs.boundary, ?_⟩
  have hcard : (rootsIn (f t) q c R).card = (rootsIn (f 0) q c R).card :=
    TauCeti.Contour.card_zeroMultiset_eq_of_isPreconnected (f := D)
      (convex_ball (0 : ℂ) ε).isPreconnected hD hboundary ht (mem_ball_self hε)
  exact hcard.trans hcenter
  -- END PROOF

end LeanLibrary.Satellite
