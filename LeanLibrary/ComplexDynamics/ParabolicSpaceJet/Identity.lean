module

public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Defs

public section

namespace LeanLibrary.ParabolicSpaceJet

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

theorem relative_factor {q : ℕ} {B : ℂ → ℂ} {v z : ℂ} (hb : B 0 ≠ 0)
    (hz : z = 1 + v^q * B v) :
    powerJump q z = petalMonomial q (B 0) v * (B v / B 0 * dslope (powerJump q) 1 z) := by
  -- BEGIN PROOF
  have h := sub_smul_dslope_of_zero (power_jump_germ q).2.1 z
  rw [smul_eq_mul, show z - 1 = v ^ q * B v by rw [hz]; ring] at h
  rw [← h, petalMonomial]
  field_simp [hb]
  -- END PROOF

end LeanLibrary.ParabolicSpaceJet
