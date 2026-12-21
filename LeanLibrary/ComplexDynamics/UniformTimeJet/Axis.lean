module

public import LeanLibrary.ComplexDynamics.UniformTimeJet.Defs

public section

namespace LeanLibrary.UniformTimeJet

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
open LeanLibrary.ReturnSecants

theorem axis_differential {f : ℂ × ℂ → ℂ} {A : ℂ} (ha : AnalyticAt ℂ f 0)
    (hd : HasDerivAt (fun t : ℂ => f (t,0)) A 0) :
    ∀ t : ℂ, fderiv ℂ f 0 (t,0) = A*t := by
  -- BEGIN PROOF
  let L := ContinuousLinearMap.inl ℂ ℂ ℂ
  have hf : HasFDerivAt f (fderiv ℂ f 0) (L 0) := by
    simpa only [map_zero] using ha.differentiableAt.hasFDerivAt
  have hc : HasFDerivAt (fun t : ℂ => f (t, 0)) ((fderiv ℂ f 0).comp L) 0 :=
    hf.comp 0 L.hasFDerivAt
  intro t
  have he := DFunLike.congr_fun (hc.unique hd.hasFDerivAt) t
  simpa only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm t A] using he
  -- END PROOF

end LeanLibrary.UniformTimeJet
