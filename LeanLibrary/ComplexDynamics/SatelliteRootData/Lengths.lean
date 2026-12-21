module

public import LeanLibrary.ComplexDynamics.SatelliteRootData.Defs

public section

namespace LeanLibrary.SatelliteRootData

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections

theorem larger_period {n q : ℕ} (hn : 0 < n) (hq : 1 < q) :
    ∃ m : ℕ, n*q = m+1 ∧ 1 < m+1 ∧ n < m+1 := by
  -- BEGIN PROOF
  have h : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq hn
  exact ⟨n * q - 1, by omega, by omega, by omega⟩
  -- END PROOF

end LeanLibrary.SatelliteRootData
