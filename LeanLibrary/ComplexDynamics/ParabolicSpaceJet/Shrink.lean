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

theorem monomial_bound {q : ℕ} {A : ℂ} (hq : 0 < q) (ha : A ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < ‖A‖*r^q ∧ ∀ v, ‖petalMonomial q A v‖ < ‖A‖*r^q → ‖v‖ < r := by
  -- BEGIN PROOF
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr ha
  refine ⟨mul_pos hA (pow_pos hr q), fun v hv => ?_⟩
  rw [petalMonomial, norm_mul, norm_pow] at hv
  by_contra! hvr
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hvr q) hA.le)) hv
  -- END PROOF

end LeanLibrary.ParabolicSpaceJet
