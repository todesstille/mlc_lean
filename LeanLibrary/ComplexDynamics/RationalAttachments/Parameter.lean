module

public import LeanLibrary.ComplexDynamics.RationalAttachments.Defs

public section

namespace LeanLibrary.RationalAttachments

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem step_parameter {n : ℕ} {a c : ℂ} {S : Set ℂ} {F : ℂ → ℂ} {θ : ℚ}
    (hn : 0 < n) (h : Extends n a F) (ht : ‖rotation θ‖ = 1)
    (hs : IsSatelliteRoot n (region n a) S θ c) : F (rotation θ) = c := by
  -- BEGIN PROOF
  have hcl : rotation θ ∈ closedDisk := by simp [closedDisk, mem_closedBall, ht]
  obtain ⟨⟨hc, _⟩, z, ⟨_, _, hper⟩, hval⟩ := hs
  exact parameter_eq hn h hc hcl ⟨z, hper, hval⟩
  -- END PROOF

end LeanLibrary.RationalAttachments
