module

public import LeanLibrary.ComplexDynamics.CyclicSectors.Defs

public section

namespace LeanLibrary.CyclicSectors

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
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition

theorem avoid_repetitions {p : ℕ} {f : ℂ → ℂ} {c x : ℂ} {S : ℕ → Set ℂ}
    (ha : ∀ i < p, f^[i] c ∈ S i) (hx : ∀ i < p, x ∉ S i)
    (hd : ∀ i < p, ∀ j < p, i ≠ j → f^[i] c ∈ S j → f^[i] c = x) :
    InjOn (fun i : ℕ => f^[i] c) (Iio p) := by
  -- BEGIN PROOF
  intro i hi j hj he
  change i < p at hi
  change j < p at hj
  change f^[i] c = f^[j] c at he
  by_contra hn
  have hx' := hd i hi j hj hn (he.symm ▸ ha j hj)
  exact hx i hi (hx' ▸ ha i hi)
  -- END PROOF

end LeanLibrary.CyclicSectors
