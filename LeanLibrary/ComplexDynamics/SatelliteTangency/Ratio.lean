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

theorem inverse_ratio {k : ℕ} {A B D E l : ℂ} (ha : A*D = 1) (hb : B*E = 1)
    (hm : E*l = -(k : ℂ)^2 * D) :
    (k : ℂ)^2 * B = -(l*A) := by
  -- BEGIN PROOF
  have hD : D ≠ 0 := by
    intro h
    rw [h, mul_zero] at ha
    exact zero_ne_one ha
  apply mul_right_cancel₀ hD
  calc
    (k : ℂ)^2 * B * D = -B * (-(k : ℂ)^2 * D) := by ring
    _ = -B * (E * l) := by rw [← hm]
    _ = -(B * E) * l := by ring
    _ = -l := by rw [hb, neg_one_mul]
    _ = -(l * A) * D := by rw [neg_mul, mul_assoc, ha, mul_one]
  -- END PROOF

end LeanLibrary.SatelliteTangency
