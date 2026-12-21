module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Defs

public section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem velocity {k : ℕ} {A B l : ℂ} (ha : A ≠ 0) (hl : l ≠ 0) (hr : (k : ℂ)^2 * B = -(l*A)) :
    A * (l * Complex.I) ≠ 0 ∧ B * (1 * Complex.I) ≠ 0 ∧
      (k : ℂ)^2 * (B * (1 * Complex.I)) = -(A * (l * Complex.I)) := by
  -- BEGIN PROOF
  have hb : B ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hr
    exact (neg_ne_zero.mpr (mul_ne_zero hl ha)) hr.symm
  refine ⟨mul_ne_zero ha (mul_ne_zero hl I_ne_zero),
    mul_ne_zero hb (mul_ne_zero one_ne_zero I_ne_zero), ?_⟩
  rw [one_mul, ← mul_assoc, hr]
  ring
  -- END PROOF

end LeanLibrary.SatelliteTangency
