module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem regular_slices {f : Family} {q : ℕ} {c : ℂ} {R : ℝ}
    (hw : Window f q c R) :
    ∀ᶠ t in 𝓝 (0 : ℂ), RegularSlice f q c R t := by
  -- BEGIN PROOF
  have hregular : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i ≤ q, ∀ z ∈ closedBall c R,
      AnalyticAt ℂ (step f i) (t, z) := by
    apply (eventually_all_finite (Set.finite_Iic q)).mpr
    intro i hi
    refine (isCompact_closedBall c R).eventually_forall_of_forall_eventually (fun z hz ↦ ?_)
    exact (isOpen_analyticAt ℂ (step f i)).eventually_mem (hw.regular i hi z hz)
  have hboundary : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ sphere c R, gap (f t) q z ≠ 0 := by
    refine (isCompact_sphere c R).eventually_forall_of_forall_eventually (fun z hz ↦ ?_)
    have hzclosed := sphere_subset_closedBall hz
    have hne : gap (f 0) q z ≠ 0 := by
      intro hzero
      have hzc := hw.only z hzclosed hzero
      have hdist := mem_sphere.mp hz
      rw [hzc, dist_self] at hdist
      exact hw.pos.ne' hdist.symm
    have ha : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2 - step f q p) (0, z) :=
      analyticAt_snd.fun_sub (hw.regular q le_rfl z hzclosed)
    exact ha.continuousAt.eventually_ne hne
  filter_upwards [hregular, hboundary] with t ht hb
  exact ⟨ht, hb⟩
  -- END PROOF

end LeanLibrary.Satellite
