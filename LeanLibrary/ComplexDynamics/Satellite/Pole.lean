module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem simple_index {G : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ G z) (hz : G z = z) (hd : deriv G z ≠ 1) :
    TauCeti.Contour.residue (fun w => (w - G w)⁻¹) z = (1 - deriv G z)⁻¹ := by
  -- BEGIN PROOF
  have hderiv : deriv (fun w => w - G w) z = 1 - deriv G z :=
    ((hasDerivAt_id' z).fun_sub ha.differentiableAt.hasDerivAt).deriv
  have hne : deriv (fun w => w - G w) z ≠ 0 := by
    rw [hderiv]
    exact sub_ne_zero.mpr hd.symm
  rw [TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero (h := fun w => w - G w)
    (analyticAt_id.fun_sub ha) (sub_eq_zero.mpr hz.symm) hne, hderiv]
  -- END PROOF

end LeanLibrary.Satellite
