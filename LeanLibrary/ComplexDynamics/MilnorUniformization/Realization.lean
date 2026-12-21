module

public import LeanLibrary.ComplexDynamics.MilnorUniformization.Defs

public section

namespace LeanLibrary.MilnorUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency

theorem exact_iff {p : ℕ} {a : ℂ} {F : ℂ → ℂ} (hp : 0 < p) (h : Extends p a F)
    (l : ℂ) (hl : l ∈ closedDisk) (hn : l ≠ 1) (c : ℂ) (hc : c ∈ closure (region p a)) :
    Realizes p c l ↔ F l = c := by
  -- BEGIN PROOF
  refine ⟨parameter_eq hp h hc hl, ?_⟩
  rintro rfl
  exact (regular_except_one h hl hn).2
  -- END PROOF

end LeanLibrary.MilnorUniformization
