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

theorem neutral_on_boundary {p : ℕ} {c l : ℂ} (hp : 0 < p) (hl : ‖l‖ = 1) (he : Realizes p c l)
    (hb : ∀ H, IsComponent p H → frontier H ⊆ frontier mandelbrotSet) :
    c ∈ frontier mandelbrotSet := by
  -- BEGIN PROOF
  obtain ⟨a, F, ha, hF, hvalue⟩ := neutral_component hp hl he
  have hedge : c ∈ frontier (region p a) := hvalue ▸ boundary_image hF hl
  exact hb (region p a) ⟨a, ha, rfl⟩ hedge
  -- END PROOF

end LeanLibrary.HyperbolicBoundary
