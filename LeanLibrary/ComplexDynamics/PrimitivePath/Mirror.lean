module

public import LeanLibrary.ComplexDynamics.PrimitivePath.Defs

public section

namespace LeanLibrary.PrimitivePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch

theorem mirror_derivative {k j : ℂ → ℂ} (h : Coordinate k 1 j) (hk : k 1 = 0)
    (hj : j 0 = 1) (hd : deriv j (k 1) * deriv k 1 = 1) :
    mirror k j 0 = 1 ∧ HasDerivAt (mirror k j) (-1) 0 := by
  -- BEGIN PROOF
  obtain ⟨_, he, hr⟩ := radius_germ 1
  refine ⟨by rw [mirror, he, hk, neg_zero, hj], ?_⟩
  have hK : HasDerivAt k (deriv k 1) (radiusPath 1 0) :=
    he.symm ▸ h.analytic.differentiableAt.hasDerivAt
  have hN : HasDerivAt (fun t => -k (radiusPath 1 t)) (-deriv k 1) 0 := by
    simpa only [Function.comp_def, mul_one] using! (hK.comp 0 hr).fun_neg
  have harg : -k (radiusPath 1 0) = k 1 := by rw [he, hk, neg_zero]
  have hJ : HasDerivAt j (deriv j (k 1)) (-k (radiusPath 1 0)) :=
    harg.symm ▸ h.inverse.differentiableAt.hasDerivAt
  simpa only [mirror, Function.comp_def, mul_neg, hd] using! hJ.comp 0 hN
  -- END PROOF

end LeanLibrary.PrimitivePath
