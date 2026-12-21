module

public import LeanLibrary.ComplexDynamics.SatelliteRootData.Defs

public section

namespace LeanLibrary.SatelliteRootData

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections

theorem neutral_short {n k : ℕ} {r x z : ℂ} (hz : NeutralReturn n r z)
    (hm : minimalPeriod (quadraticMap r) z = n) (hx : UnitTime r x k) :
    minimalPeriod (quadraticMap r) x = n ∧ value n (r,x) = value n (r,z) := by
  -- BEGIN PROOF
  have hx' : NeutralReturn k r x := ⟨hx.1, hx.2.1, by rw [hx.2.2, norm_one]⟩
  refine ⟨(same_minimal hx' hz).trans hm, ?_⟩
  obtain ⟨j, _, he⟩ := same_neutral_orbit hx' hz
  rw [he]
  exact cyclic_value hz.fixed j
  -- END PROOF

end LeanLibrary.SatelliteRootData
