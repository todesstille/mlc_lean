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

theorem return_divisor {p q : ℕ} {U : Set ℂ} {g : ℂ → ℂ} {b : ℂ}
    (h : ReturnsOn p g U) (hb : b ∈ U) (he : minimalPeriod (quadraticMap b) (g b) = q) :
    q ∣ p := by
  -- BEGIN PROOF
  have hret : IsPeriodicPt (quadraticMap b) p (g b) := h b hb
  exact he ▸ hret.minimalPeriod_dvd
  -- END PROOF

end LeanLibrary.InteriorPeriods
