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

theorem root_label {p k : ℕ} {l u : ℂ} (hp : 0 < p)
    (hr : IsPrimitiveRoot u k) (h : Label (p*k) p l u) : l = 1 := by
  -- BEGIN PROOF
  rcases h with ⟨he, rfl⟩ | ⟨hl, _⟩
  · have hk : k = 1 := mul_left_cancel₀ hp.ne' (he.trans (mul_one p).symm)
    exact IsPrimitiveRoot.one_right_iff.mp (hk ▸ hr)
  · exact hl
  -- END PROOF

end LeanLibrary.ParabolicRoots
