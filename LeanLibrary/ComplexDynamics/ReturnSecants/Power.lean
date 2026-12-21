module

public import LeanLibrary.ComplexDynamics.ReturnSecants.Defs

public section

namespace LeanLibrary.ReturnSecants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath

theorem power_jump_germ (q : ℕ) : AnalyticAt ℂ (powerJump q) 1 ∧ powerJump q 1 = 0 ∧
    HasDerivAt (powerJump q) (q:ℂ) 1 := by
  -- BEGIN PROOF
  have ha : AnalyticAt ℂ (fun z : ℂ => z ^ q) 1 := analyticAt_id.fun_pow q
  have hn : (1 : ℂ) ^ q ≠ 0 := by simp
  have hp : HasDerivAt (fun z : ℂ => z ^ q) (q : ℂ) 1 := by
    simpa using (hasDerivAt_id' (1 : ℂ)).fun_pow q
  refine ⟨analyticAt_const.fun_sub (ha.fun_inv hn), by simp [powerJump], ?_⟩
  unfold powerJump
  simpa only [one_pow, div_one, neg_neg] using (hp.fun_inv hn).const_sub (1 : ℂ)
  -- END PROOF

end LeanLibrary.ReturnSecants
