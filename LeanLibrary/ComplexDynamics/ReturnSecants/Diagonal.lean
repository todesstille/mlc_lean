module

public import LeanLibrary.ComplexDynamics.ReturnSecants.Defs

public section

namespace LeanLibrary.ReturnSecants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath

theorem secant_diagonal (n : ℕ) (c z : ℂ) :
    orbitSecant n c z z = deriv ((quadraticMap c)^[n]) z := by
  -- BEGIN PROOF
  rw [Dynamics.deriv_iterate_eq_prod (fun _ _ => differentiableAt_quadraticMap c _)]
  simp only [orbitSecant, deriv_quadraticMap, two_mul]
  -- END PROOF

end LeanLibrary.ReturnSecants
