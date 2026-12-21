module

public import LeanLibrary.ComplexDynamics.SatelliteRootData.Defs

public section

namespace LeanLibrary.SatelliteRootData

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections

theorem angle_unit {q : ℕ} {θ : ℚ} (hq : 1 < q) (hl : IsPrimitiveRoot (rotation θ) q) :
    ‖rotation θ‖ = 1 ∧ rotation θ ≠ 1 := by
  -- BEGIN PROOF
  exact unit_root hq hl
  -- END PROOF

end LeanLibrary.SatelliteRootData
