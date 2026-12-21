module

public import LeanLibrary.ComplexDynamics.RepellingPath.Defs

public section

namespace LeanLibrary.RepellingPath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents

theorem entry_by_order {p q : ℕ} {c x : ℂ} (hp : 0 < p) (hq : 0 < q)
    (hm : minimalPeriod (quadraticMap c) x = p) (hr : IsPrimitiveRoot (value p (c,x)) q) :
    RadialEntry (p*q) q c x := by
  -- BEGIN PROOF
  by_cases he : q = 1
  · subst q
    have hd := IsPrimitiveRoot.one_right_iff.mp hr
    simpa only [mul_one] using primitive_entry hp hm hd
  · exact satellite_entry hp (by omega) hm hr
  -- END PROOF

end LeanLibrary.RepellingPath
