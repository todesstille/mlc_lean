module

public import LeanLibrary.ComplexDynamics.GreenError.Defs

public section

namespace LeanLibrary.GreenError

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight

theorem height_approx_limit (c z : ℂ) : Tendsto (fun n => heightApprox n c z) atTop (𝓝 (potential c z)) := by
  -- BEGIN PROOF
  have hd : 2 ≤ (quadraticPoly c).natDegree := by rw [natDegree_quadraticPoly]
  simpa only [heightApprox, logSize, potential, Polynomial.greenApprox_def,
    eval_quadraticPoly_eq_quadraticMap, natDegree_quadraticPoly, Nat.cast_ofNat] using
    Polynomial.tendsto_greenApprox hd z
  -- END PROOF

end LeanLibrary.GreenError
