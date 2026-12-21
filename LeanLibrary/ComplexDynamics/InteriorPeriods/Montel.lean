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

theorem sample_limit {U : Set ℂ} {m : ℕ} (ho : IsOpen U)
    (ha : ∀ i, AnalyticOnNhd ℂ (sample m i) U)
    (hb : TauCeti.IsLocallyBoundedOn (sample m) U) : ∃ g, LimitOn U m g := by
  -- BEGIN PROOF
  obtain ⟨φ, g, hφ, hg, hlim⟩ := TauCeti.montel ho (fun i => (ha i).differentiableOn) hb
  exact ⟨g, (Complex.analyticOnNhd_iff_differentiableOn ho).mpr hg,
    φ, hφ, fun _ hc => hlim.tendsto_at hc⟩
  -- END PROOF

end LeanLibrary.InteriorPeriods
