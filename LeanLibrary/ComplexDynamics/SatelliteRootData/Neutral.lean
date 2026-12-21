module

public import LeanLibrary.ComplexDynamics.SatelliteRootData.Defs

public section

namespace LeanLibrary.SatelliteRootData

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections

theorem neutral_realized {n : ℕ} {r l z : ℂ} (hn : 0 < n) (hl : ‖l‖ = 1)
    (hz : minimalPeriod (quadraticMap r) z = n) (he : value n (r,z) = l) :
    NeutralReturn n r z := by
  -- BEGIN PROOF
  have hf := Function.isPeriodicPt_minimalPeriod (quadraticMap r) z
  rw [hz] at hf
  exact ⟨hn, hf, he.symm ▸ hl⟩
  -- END PROOF

end LeanLibrary.SatelliteRootData
