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

theorem rooted_of_parabolic {n : ℕ} {c : ℂ} (h : Parabolic n c)
    (hu : ∀ {p : ℕ} {z : ℂ}, 0 < p → minimalPeriod (quadraticMap c) z = p →
      value p (c,z) = 1 → ∃ S, Rooted p c S) : ∃ S, Rooted n c S := by
  -- BEGIN PROOF
  obtain ⟨p, k, z, hp, hk, hn, hz, hr⟩ := h
  by_cases hk1 : k = 1
  · subst k
    rw [Nat.mul_one] at hn
    rw [hn]
    exact hu hp hz (IsPrimitiveRoot.one_right_iff.mp hr)
  · have hk' : 1 < k := by omega
    have hs : SatelliteMark n c z := ⟨p, k, hp, hk', hn, hz, hr⟩
    have hn' : 0 < n := hn.symm ▸ Nat.mul_pos hp hk
    exact (satellite_root hn' hs).exists
  -- END PROOF

end LeanLibrary.ParabolicRoots
