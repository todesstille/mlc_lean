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

theorem sector_antipode {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hs : d < 1/2) :
    ∀ y ∈ raySector g x u v, -y ∉ raySector g x u v := by
  -- BEGIN PROOF
  intro y hy hn
  have hp := (width_scale hd).1
  rw [← (opposite_side h hd hs hy).2] at hp
  exact hp.not_gt hn.2
  -- END PROOF

end LeanLibrary.SectorBiholomorphism
