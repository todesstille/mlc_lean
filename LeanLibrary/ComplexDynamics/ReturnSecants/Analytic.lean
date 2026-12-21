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

theorem secant_analytic {P Z : ℂ → ℂ} (hP : AnalyticAt ℂ P 0) (hZ : AnalyticAt ℂ Z 0)
    (n : ℕ) : AnalyticAt ℂ (movingFactor n P Z) 0 := by
  -- BEGIN PROOF
  have hp : AnalyticAt ℂ (fun w : ℂ × ℂ => P w.1) 0 :=
    hP.fun_comp_of_eq analyticAt_fst rfl
  have hz : AnalyticAt ℂ (fun w : ℂ × ℂ => Z w.1) 0 :=
    hZ.fun_comp_of_eq analyticAt_fst rfl
  have hiter {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (i : ℕ) :
      AnalyticAt ℂ (fun w : ℂ × ℂ => (quadraticMap (P w.1))^[i] (g w)) 0 := by
    induction i with
    | zero => simpa only [iterate_zero_apply] using hg
    | succ i ih =>
      simpa only [iterate_succ_apply', quadraticMap_def] using (ih.fun_pow 2).fun_add hp
  induction n with
  | zero =>
    have h : AnalyticAt ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) 0 := analyticAt_const
    refine h.congr (Eventually.of_forall fun w => ?_)
    simp [movingFactor, orbitSecant]
  | succ n ih =>
    have h := ih.fun_mul ((hiter (hz.fun_add analyticAt_snd) n).fun_add (hiter hz n))
    refine h.congr (Eventually.of_forall fun w => ?_)
    simp only [movingFactor, orbitSecant, Finset.prod_range_succ]
  -- END PROOF

end LeanLibrary.ReturnSecants
