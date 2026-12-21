module

public import LeanLibrary.ComplexDynamics.ParameterRoots.Defs

public section

namespace LeanLibrary.ParameterRoots

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct

theorem root_identity {n : ℕ} {c : ℂ} (hs : orbitProduct n c ≠ 0)
    (he : Complex.exp (-Complex.log (orbitProduct n c) / (2:ℂ)^n) ^ ((2:ℕ)^n) =
      (orbitProduct n c)⁻¹) :
    orbitRoot n c ^ ((2:ℕ)^n) = (criticalIter n c)⁻¹ := by
  -- BEGIN PROOF
  have hp : parameterCoord c ^ ((2 : ℕ) ^ n) ≠ 0 := by
    intro hz
    exact hs (by rw [orbitProduct, hz, zero_mul])
  rw [orbitRoot, mul_pow, he, orbitProduct, mul_inv_rev, mul_comm (criticalIter n c)⁻¹,
    ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  -- END PROOF

end LeanLibrary.ParameterRoots
