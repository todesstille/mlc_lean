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

theorem sector_onto {U V : Set ℂ} {c : ℂ}
    (h : ∀ y, quadraticMap c y ∈ V → y ∈ U ∨ -y ∈ U) :
    SurjOn (quadraticMap c) U V := by
  -- BEGIN PROOF
  intro z hz
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z - c) (n := 2) (by norm_num)
  have he : quadraticMap c y = z := by rw [quadraticMap_def, hy, sub_add_cancel]
  rcases h y (he.symm ▸ hz) with hmem | hneg
  · exact ⟨y, hmem, he⟩
  · exact ⟨-y, hneg, by simpa [quadraticMap_def] using he⟩
  -- END PROOF

end LeanLibrary.SectorBiholomorphism
