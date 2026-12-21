module

public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Defs

public section

namespace LeanLibrary.HyperbolicBoundary

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods

theorem one_limit : (1 : ℂ) ∈ closure rotations := by
  -- BEGIN PROOF
  let a (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)
  have ht : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.cast_le.mpr (Nat.le_add_right n 2))
      tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n => 1 / a n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hcont : Continuous unitTurn := by unfold unitTurn; fun_prop
  have hlimit : Tendsto (fun n => unitTurn (1 / a n)) atTop (𝓝 1) := by
    simpa only [unitTurn, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Function.comp_def] using
      (hcont.tendsto 0).comp hdiv
  refine isClosed_closure.mem_of_tendsto hlimit (Eventually.of_forall fun n => subset_closure ?_)
  refine ⟨n + 2, by omega, ?_⟩
  simpa only [unitTurn, a, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    mul_one_div] using Complex.isPrimitiveRoot_exp (n + 2) (by omega)
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
