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

theorem reciprocal_image {q : ℕ} {A v y z : ℂ} (he : y = v*z) :
    petalRecip q A y = (1 - powerJump q z) * petalRecip q A v := by
  -- BEGIN PROOF
  rw [he, petalRecip, petalRecip, petalMonomial, petalMonomial, powerJump,
    sub_sub_cancel, mul_pow, ← mul_assoc, mul_inv_rev]
  -- END PROOF

end LeanLibrary.UniformPetalDrift
