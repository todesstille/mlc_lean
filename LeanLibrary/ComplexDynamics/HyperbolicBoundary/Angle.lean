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

theorem angle_exists {l : ℂ} (hl : ‖l‖ = 1) : ∃ t : ℝ, unitTurn t = l := by
  -- BEGIN PROOF
  refine ⟨l.arg / (2 * Real.pi), ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((l.arg / (2 * Real.pi) : ℝ) : ℂ) =
      (l.arg : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [unitTurn, hexp]
  simpa only [hl, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I l
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
