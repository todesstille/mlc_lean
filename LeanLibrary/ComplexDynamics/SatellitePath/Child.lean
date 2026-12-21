module

public import LeanLibrary.ComplexDynamics.SatellitePath.Defs

public section

namespace LeanLibrary.SatellitePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath

theorem regular_child {p q : ℕ} {c x l : ℂ} (hp : 0 < p) (hq : 1 < q)
    (hm : minimalPeriod (quadraticMap c) x = p) (hv : value p (c,x) = l) (hr : IsPrimitiveRoot l q) :
    ∃ G J, Branch (p*q) c x 1 G ∧ Coordinate G 1 J := by
  -- BEGIN PROOF
  have hs : SatelliteMark (p * q) c x := ⟨p, q, hp, hq, rfl, hm, hv.symm ▸ hr⟩
  obtain ⟨G, hG, hshape⟩ := satellite_branch hs
  have hne : deriv G 1 ≠ 0 := by
    rcases hshape with hprimitive | hsatellite
    · have hlt : p < p * q := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hq hp
      exact (hlt.ne (hm.symm.trans hprimitive.1)).elim
    · exact hsatellite.2.2
  obtain ⟨J, hJ⟩ := coordinate_of_regular hG.analytic hne
  exact ⟨G, J, hG, hJ⟩
  -- END PROOF

end LeanLibrary.SatellitePath
