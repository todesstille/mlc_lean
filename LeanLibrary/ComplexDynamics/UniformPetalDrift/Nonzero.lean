module

public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Defs

public section

namespace LeanLibrary.UniformPetalDrift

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
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet

theorem monomial_nonzero {A v : ℂ} (ha : A ≠ 0) (hv : v ≠ 0) (q : ℕ) : petalMonomial q A v ≠ 0 := by
  -- BEGIN PROOF
  exact mul_ne_zero ha (pow_ne_zero q hv)
  -- END PROOF

end LeanLibrary.UniformPetalDrift
