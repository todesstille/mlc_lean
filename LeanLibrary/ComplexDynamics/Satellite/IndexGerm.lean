module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem analytic_index {f : Family} {q : ℕ} {c : ℂ} {R : ℝ}
    (hw : Window f q c R) :
    AnalyticAt ℂ (fun t => totalIndex (f t) q c R) 0 := by
  -- BEGIN PROOF
  let D : ℂ × ℂ → ℂ := fun p ↦ p.2 - step f q p
  refine analyticAt_const.fun_mul (TauCeti.analyticAt_circleIntegral
    (f := fun p ↦ (D p)⁻¹) (p₀ := (0 : ℂ)) (c := c) (R := R) ?_)
  intro z hz
  rw [abs_of_pos hw.pos] at hz
  have hzclosed := sphere_subset_closedBall hz
  have hD : AnalyticAt ℂ D (0, z) :=
    analyticAt_snd.fun_sub (hw.regular q le_rfl z hzclosed)
  apply hD.fun_inv
  intro hzero
  have hzc := hw.only z hzclosed hzero
  have hdist := mem_sphere.mp hz
  rw [hzc, dist_self] at hdist
  exact hw.pos.ne' hdist.symm
  -- END PROOF

end LeanLibrary.Satellite
