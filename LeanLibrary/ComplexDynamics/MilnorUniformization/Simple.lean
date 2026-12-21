module

public import LeanLibrary.ComplexDynamics.MilnorUniformization.Defs

public section

namespace LeanLibrary.MilnorUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency

theorem root_simple {p : ℕ} {b : ℂ} {F : ℂ → ℂ} (h : Extends p b F) :
    deriv F 1 = 0 → deriv (deriv F) 1 ≠ 0 := by
  -- BEGIN PROOF
  intro hd
  obtain ⟨z, _, _, hshape⟩ := h.boundary 1 norm_one
  rcases hshape with ⟨_, _, hsimple⟩ | ⟨_, _, hreg⟩
  · exact (hsimple rfl).2
  · exact (hreg hd).elim
  -- END PROOF

end LeanLibrary.MilnorUniformization
