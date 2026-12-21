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

theorem order_unique {n m : ℕ} {c : ℂ} (h : Parabolic n c) (g : Parabolic m c) : n = m := by
  -- BEGIN PROOF
  obtain ⟨p, k, z, hp, hk, rfl, hz, hroot⟩ := h
  obtain ⟨q, l, w, hq, hl, rfl, hw, hroot'⟩ := g
  have hnz : NeutralReturn p c z :=
    ⟨hp, hz ▸ iterate_minimalPeriod, hroot.norm'_eq_one hk.ne'⟩
  have hnw : NeutralReturn q c w :=
    ⟨hq, hw ▸ iterate_minimalPeriod, hroot'.norm'_eq_one hl.ne'⟩
  have hpq := same_minimal hnz hnw
  have hmu := same_exact_multiplier hnz hnw
  rw [hz, hw] at hpq hmu
  rw [← hmu] at hroot'
  rw [hpq, hroot.unique hroot']
  -- END PROOF

end LeanLibrary.ParabolicRoots
