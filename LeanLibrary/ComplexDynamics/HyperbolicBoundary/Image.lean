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

theorem closed_rotations {F : ℂ → ℂ} {l : ℂ} (hc : ContinuousOn F closedDisk)
    (hl : ‖l‖ = 1) (hm : l ∈ closure rotations) :
    F l ∈ closure (F '' rotations) := by
  -- BEGIN PROOF
  have hs : rotations ⊆ closedDisk := by
    rintro u ⟨k, hk, hr⟩
    simp [closedDisk, mem_closedBall, (unit_root hk hr).1]
  have hlmem : l ∈ closedDisk := by simp [closedDisk, mem_closedBall, hl]
  exact ((hc l hlmem).mono hs).mem_closure_image hm
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
