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

theorem return_order {p q : ℕ} {c x : ℂ} (hp : 0 < p) (hq : 0 < q)
    (hm : minimalPeriod (quadraticMap c) x = p) (hr : IsPrimitiveRoot (value p (c,x)) q) :
    Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[p*q]) x q := by
  -- BEGIN PROOF
  exact quadratic_petal_number hp hq hm hr
  -- END PROOF

end LeanLibrary.RepellingPath
