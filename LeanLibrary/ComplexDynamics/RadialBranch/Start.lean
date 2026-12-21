module

public import LeanLibrary.ComplexDynamics.RadialBranch.Defs

public section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

theorem radius_germ (l : ℂ) : AnalyticAt ℂ (radiusPath l) 0 ∧ radiusPath l 0 = l ∧
    HasDerivAt (radiusPath l) l 0 := by
  -- BEGIN PROOF
  unfold radiusPath
  refine ⟨by fun_prop, by simp, ?_⟩
  simpa only [mul_one] using ((hasDerivAt_id' (0 : ℂ)).const_add 1).const_mul l
  -- END PROOF

end LeanLibrary.RadialBranch
