module

public import LeanLibrary.ComplexDynamics.InouShishikura.Preparation

public section

namespace LeanLibrary.InouShishikura

open Set Metric Filter
open scoped Topology

/-- Build Complex.IsSchlicht for z ↦ (-1/2) * φ (m z). Use
Complex.norm_iteratedDeriv_two_zero_le_four. The normalizer's nonzero derivative implies
differentiability at zero. No openness of domainV is needed. -/
theorem normalized_bound {φ m : ℂ → ℂ} (hφ : IsNormalizer φ)
    (hd : DifferentiableOn ℂ m (ball 0 1)) (hi : InjOn m (ball 0 1))
    (hm : MapsTo m (ball 0 1) domainV) (hz : m 0 = 0) (hdz : deriv m 0 = -2) :
    (φ ∘ m) 0 = 0 ∧ AnalyticAt ℂ (φ ∘ m) 0 ∧
      deriv (φ ∘ m) 0 = -2 ∧ ‖iteratedDeriv 2 (φ ∘ m) 0‖ ≤ 8 := by
  -- BEGIN PROOF
  let G := φ ∘ m
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have hGd : DifferentiableOn ℂ G (ball 0 1) := hφ.differentiableOn.comp hd hm
  have hGi : InjOn G (ball 0 1) := hφ.injOn.comp hi hm
  have hGz : G 0 = 0 := by
    simpa [G, hz] using hφ.map_zero
  have hGa : AnalyticAt ℂ G 0 := hGd.analyticAt hball
  have hφd : DifferentiableAt ℂ φ (m 0) := by
    rw [hz]
    apply differentiableAt_of_deriv_ne_zero
    rw [hφ.deriv_zero]
    exact one_ne_zero
  have hGdz : deriv G 0 = -2 := by
    change deriv (φ ∘ m) 0 = -2
    rw [deriv_comp 0 hφd (hd.differentiableAt hball), hz, hφ.deriv_zero, hdz, one_mul]
  let c : ℂ := -1 / 2
  have hc : c ≠ 0 := by norm_num [c]
  let F : ℂ → ℂ := fun z ↦ c * G z
  have hF : Complex.IsSchlicht F := by
    refine Complex.isSchlicht_iff.mpr ⟨hGd.const_mul c, ?_, ?_, ?_⟩
    · intro z hz' w hw' h
      exact hGi hz' hw' (mul_left_cancel₀ hc h)
    · change c * G 0 = 0
      rw [hGz, mul_zero]
    · have hGderiv : HasDerivAt G (-2) 0 :=
        hGdz ▸ (hGd.differentiableAt hball).hasDerivAt
      change deriv (fun z ↦ c * G z) 0 = 1
      rw [(hGderiv.const_mul c).deriv]
      norm_num [c]
  refine ⟨hGz, hGa, hGdz, ?_⟩
  have hbound := Complex.norm_iteratedDeriv_two_zero_le_four hF
  change ‖iteratedDeriv 2 (fun z ↦ c * G z) 0‖ ≤ 4 at hbound
  rw [iteratedDeriv_const_mul_field, norm_mul] at hbound
  have hcnorm : ‖c‖ = 1 / 2 := by
    simp [c]
  rw [hcnorm] at hbound
  change ‖iteratedDeriv 2 G 0‖ ≤ 8
  linarith
  -- END PROOF

end LeanLibrary.InouShishikura
