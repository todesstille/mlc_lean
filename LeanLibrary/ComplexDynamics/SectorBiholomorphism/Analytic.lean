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

theorem inverse_branch_regular {U V : Set ℂ} {c : ℂ} (ho : IsOpen U)
    (h : BijOn (quadraticMap c) U V) (hn : ∀ y ∈ U, deriv (quadraticMap c) y ≠ 0) :
    AnalyticOnNhd ℂ (invFunOn (quadraticMap c) U) V := by
  -- BEGIN PROOF
  intro z hz
  obtain ⟨y, hy, rfl⟩ := h.surjOn hz
  exact (inverse_regular_at ho hy (analyticAt_quadraticMap c y) (hn y hy)
    h.injOn.leftInvOn_invFunOn).1
  -- END PROOF

end LeanLibrary.SectorBiholomorphism
