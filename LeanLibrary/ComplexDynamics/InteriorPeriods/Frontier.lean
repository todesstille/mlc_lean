module

public import LeanLibrary.ComplexDynamics.InteriorPeriods.Defs

public section

namespace LeanLibrary.InteriorPeriods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem interior_contact_impossible {p q : ℕ} {U : Set ℂ} {a b c : ℂ}
    (ho : IsOpen U) (hc : c ∈ U) (ht : Touch p q a b c)
    (hu : ∀ x ∈ U, x ∈ locus p → ∀ y ∈ U, y ∈ locus q → p = q) : p = q := by
  -- BEGIN PROOF
  have hn := ho.mem_nhds hc
  obtain ⟨x, hxU, hxp⟩ := mem_closure_iff_nhds.mp ht.1 U hn
  obtain ⟨y, hyU, hyq⟩ := mem_closure_iff_nhds.mp ht.2 U hn
  exact hu x hxU (connectedComponentIn_subset (locus p) a hxp)
    y hyU (connectedComponentIn_subset (locus q) b hyq)
  -- END PROOF

end LeanLibrary.InteriorPeriods
