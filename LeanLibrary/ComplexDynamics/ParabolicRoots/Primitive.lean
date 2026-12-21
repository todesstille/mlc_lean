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

theorem primitive_rooted {p : ℕ} {c z : ℂ} (hp : 0 < p)
    (he : minimalPeriod (quadraticMap c) z = p) (hv : value p (c,z) = 1) :
    ∃ S, Rooted p c S := by
  -- BEGIN PROOF
  obtain ⟨a, F, ha, hF, heq⟩ :=
    neutral_component hp (l := 1) norm_one ⟨z, he, hv⟩
  exact ⟨region p a, a, F, ha, rfl, hF, heq⟩
  -- END PROOF

end LeanLibrary.ParabolicRoots
