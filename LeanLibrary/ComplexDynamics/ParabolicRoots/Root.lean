module

public import LeanLibrary.ComplexDynamics.ParabolicRoots.Defs

public section

namespace LeanLibrary.ParabolicRoots

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods
open LeanLibrary.HyperbolicBoundary

theorem parabolic_at_one {n : ℕ} {b : ℂ} {F : ℂ → ℂ}
    (hn : 0 < n) (h : Extends n b F) : Parabolic n (F 1) := by
  -- BEGIN PROOF
  obtain ⟨z, hz, hshape⟩ := root_alternative h
  rcases hshape with ⟨hp, _, _⟩ | ⟨hmark, _⟩
  · exact ⟨n, 1, z, hn, Nat.zero_lt_one, (Nat.mul_one n).symm, hp,
      IsPrimitiveRoot.one_right_iff.mpr hz.mult⟩
  · obtain ⟨p, k, hp, hk, hnk, he, hr⟩ := hmark
    exact ⟨p, k, z, hp, Nat.zero_lt_of_lt hk, hnk, he, hr⟩
  -- END PROOF

end LeanLibrary.ParabolicRoots
