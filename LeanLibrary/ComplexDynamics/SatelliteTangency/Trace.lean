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

theorem arc_boundary {p : ℕ} {a l : ℂ} {F : ℂ → ℂ} (h : Extends p a F) (hl : ‖l‖ = 1) (t : ℝ) :
    arc F l t ∈ frontier (region p a) := by
  -- BEGIN PROOF
  change F (l * Complex.exp ((t : ℂ) * Complex.I)) ∈ frontier (region p a)
  apply boundary_image h
  rw [norm_mul, hl, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- END PROOF

end LeanLibrary.SatelliteTangency
