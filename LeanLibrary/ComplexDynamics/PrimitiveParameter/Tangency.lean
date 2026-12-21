module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem same_tangent {F : ℂ × ℂ → ℂ} {a : ℂ} {f : ℂ → ℂ}
    (hF : AnalyticAt ℂ F (0,a)) (hf : AnalyticAt ℂ f a)
    (hv : f a = 0) (hd : deriv f a = 0) :
    deriv (fun z => F (f z,z)) a = deriv (fun z => F (0,z)) a := by
  -- BEGIN PROOF
  have hcurve : HasDerivAt (fun z ↦ (f z, z)) (0, 1) a :=
    (hf.differentiableAt.hasDerivAt.congr_deriv hd).prodMk (hasDerivAt_id' a)
  have hline : HasDerivAt (fun z : ℂ ↦ ((0 : ℂ), z)) (0, 1) a :=
    (hasDerivAt_const a (0 : ℂ)).prodMk (hasDerivAt_id' a)
  have hF' := hF.differentiableAt.hasFDerivAt
  have h₁ := hF'.comp_hasDerivAt_of_eq a hcurve (by simp [hv])
  have h₂ := hF'.comp_hasDerivAt a hline
  exact h₁.deriv.trans h₂.deriv.symm
  -- END PROOF

end LeanLibrary.PrimitiveParameter
