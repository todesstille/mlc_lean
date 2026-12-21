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

theorem secant_difference (n : ℕ) (c y z : ℂ) :
    (quadraticMap c)^[n] y - (quadraticMap c)^[n] z = (y-z) * orbitSecant n c y z := by
  -- BEGIN PROOF
  induction n with
  | zero => simp [orbitSecant]
  | succ n ih =>
    let a := (quadraticMap c)^[n] y
    let b := (quadraticMap c)^[n] z
    simp only [Function.iterate_succ_apply', quadraticMap_def, orbitSecant,
      Finset.prod_range_succ]
    change a ^ 2 + c - (b ^ 2 + c) = (y - z) * (orbitSecant n c y z * (a + b))
    calc
      _ = (a - b) * (a + b) := by ring
      _ = _ := by
        change a - b = (y - z) * orbitSecant n c y z at ih
        rw [ih, mul_assoc]
  -- END PROOF

end LeanLibrary.ReturnSecants
