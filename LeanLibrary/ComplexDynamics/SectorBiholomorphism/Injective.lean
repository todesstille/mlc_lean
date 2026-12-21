module

public import LeanLibrary.ComplexDynamics.SectorBiholomorphism.Defs

public section

namespace LeanLibrary.SectorBiholomorphism

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate

theorem no_antipodes {U : Set ℂ} (c : ℂ) (h : ∀ y ∈ U, -y ∉ U) :
    InjOn (quadraticMap c) U ∧ ∀ y ∈ U, deriv (quadraticMap c) y ≠ 0 := by
  -- BEGIN PROOF
  constructor
  · intro y hy z hz he
    rw [quadraticMap_def, quadraticMap_def] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel he) with hEq | hOpp
    · exact hEq
    · exact (h z hz (hOpp ▸ hy)).elim
  · intro y hy
    have hy0 : y ≠ 0 := by
      intro he
      subst y
      exact h 0 hy (by simpa only [neg_zero] using hy)
    rw [deriv_quadraticMap]
    exact mul_ne_zero two_ne_zero hy0
  -- END PROOF

end LeanLibrary.SectorBiholomorphism
