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

theorem root_value {n : ℕ} {a c : ℂ} {F : ℂ → ℂ} (hn : 0 < n)
    (h : Extends n a F) (hc : c ∈ frontier (region n a)) (hg : Parabolic n c)
    (hu : ∀ {p k : ℕ} {l u : ℂ}, 0 < p → IsPrimitiveRoot u k → Label (p*k) p l u → l = 1) :
    F 1 = c := by
  -- BEGIN PROOF
  obtain ⟨p, k, z, hp, hk, rfl, hz, hroot⟩ := hg
  have hneutral : NeutralReturn p c z :=
    ⟨hp, hz ▸ iterate_minimalPeriod, hroot.norm'_eq_one hk.ne'⟩
  obtain ⟨l, hFc, hlabel⟩ := relative_label hn h hc hneutral
  rw [hz] at hlabel
  exact (hu hp hroot hlabel) ▸ hFc
  -- END PROOF

end LeanLibrary.ParabolicRoots
