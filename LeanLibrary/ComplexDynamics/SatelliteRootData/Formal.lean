module

public import LeanLibrary.ComplexDynamics.SatelliteRootData.Defs

public section

namespace LeanLibrary.SatelliteRootData

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections

theorem formal_from_angle {n q : ℕ} {r l : ℂ} (hn : 0 < n) (hq : 1 < q) (h : IsPrimitiveRoot l q)
    (he : Realizes n r l) : Parabolic (n*q) r := by
  -- BEGIN PROOF
  obtain ⟨z, hz, hl⟩ := he
  exact ⟨n, q, z, hn, Nat.zero_lt_of_lt hq, rfl, hz, hl.symm ▸ h⟩
  -- END PROOF

end LeanLibrary.SatelliteRootData
