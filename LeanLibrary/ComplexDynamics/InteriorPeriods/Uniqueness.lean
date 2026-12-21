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

theorem sample_period {p m : ℕ} {c : ℂ} {U : Set ℂ} {g : ℂ → ℂ}
    (h : LimitOn U m g) (hc : c ∈ U)
    (he : ∃ z, minimalPeriod (quadraticMap c) z = p ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun i => sample m (φ i) c) atTop (𝓝 z)) :
    minimalPeriod (quadraticMap c) (g c) = p := by
  -- BEGIN PROOF
  obtain ⟨z, hz, hlim⟩ := he
  obtain ⟨φ, hφ, hφlim⟩ := h.2
  rw [tendsto_nhds_unique (hφlim c hc) (hlim φ hφ)]
  exact hz
  -- END PROOF

end LeanLibrary.InteriorPeriods
