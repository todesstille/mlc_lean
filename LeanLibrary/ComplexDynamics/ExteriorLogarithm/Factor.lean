module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Defs

public section

namespace LeanLibrary.ExteriorLogarithm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion

theorem numerator_eq {z : ℂ} (hz : z ∈ puncturedBall) (g : ℂ → ℂ) (x : ℂ) :
    numerator g x z = (externalPoint g z - x)*z := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := fun he ↦ hz.2 (mem_singleton_iff.mpr he)
  rw [numerator, externalPoint, sub_mul, div_mul_cancel₀ _ hn]
  -- END PROOF

end LeanLibrary.ExteriorLogarithm
