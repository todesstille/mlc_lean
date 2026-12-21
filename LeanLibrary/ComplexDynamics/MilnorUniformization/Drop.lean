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

theorem regular_drop {p : ℕ} {b : ℂ} {F : ℂ → ℂ} (h : Extends p b F) (hr : deriv F 1 ≠ 0) :
    ∃ z, SatelliteMark p (F 1) z := by
  -- BEGIN PROOF
  obtain ⟨z, _, _, hshape⟩ := h.boundary 1 norm_one
  rcases hshape with ⟨_, _, hsimple⟩ | ⟨_, hsat, _⟩
  · exact (hr (hsimple rfl).1).elim
  · exact ⟨z, hsat⟩
  -- END PROOF

end LeanLibrary.MilnorUniformization
