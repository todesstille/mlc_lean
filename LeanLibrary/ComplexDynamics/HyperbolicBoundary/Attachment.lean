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

theorem root_contact {p : ℕ} {a l : ℂ} {F : ℂ → ℂ} (hp : 0 < p) (ha : a ∈ locus p)
    (h : Extends p a F) (hl : l ∈ rotations) :
    F l ∈ contacts p (region p a) := by
  -- BEGIN PROOF
  obtain ⟨k, hk, hr⟩ := hl
  obtain ⟨S, hS, _⟩ := unique_attachment hp ha hk hr
  obtain ⟨b, G, hb, hregion, hG, he⟩ := attached_intrinsic h (unit_root hk hr).1 hS
  have ht := attached_touch h hG (unit_root hk hr).1 he
  have hlt : p < p*k := lt_mul_of_one_lt_right hp hk
  exact ⟨ht.1, p*k, hlt, S, ⟨b, hb, hregion⟩, hregion.symm ▸ ht.2⟩
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
