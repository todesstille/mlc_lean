module

public import LeanLibrary.ComplexDynamics.SectorFrontier.Only
public import LeanLibrary.ComplexDynamics.SectorFrontier.Endpoints
public import LeanLibrary.ComplexDynamics.SectorFrontier.Tip
public import LeanLibrary.ComplexDynamics.SectorFrontier.Pair
public import LeanLibrary.ComplexDynamics.SectorFrontier.Inside
public import LeanLibrary.ComplexDynamics.SectorFrontier.Frontier

public section
noncomputable section

namespace LeanLibrary.SectorFrontier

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

variable {g : ℂ → ℂ} {c x u v y : ℂ} {a b : ℝ}

theorem sector_frontier (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hu : b < a+1) :
    frontier (raySector g x (direction a) (direction b)) =
      (offPair g (direction a) (direction b) x)ᶜ := by
  refine frontier_by_complement (sector_is_open h) (fun _ hz => hz.1) ?_
    (fun _ hz => closure_off_pair h hz)
  rw [trace_pair h]
  rintro z (rfl | (⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩))
  · exact boundary_tip_close h.left (fun _ hr => boundary_rays_close h ha hu (Or.inl rfl) hr)
  · exact boundary_rays_close h ha hu (Or.inl rfl) hr
  · exact boundary_rays_close h ha hu (Or.inr rfl) hr

theorem filled_sector_closure (h : LandingPair c g x u v)
    (hy : y ∈ filled c) (hz : y ∈ closure (raySector g x u v)) :
    y = x ∨ y ∈ raySector g x u v :=
  filled_closure h hy hz (fun _ he => closure_off_pair h he)

end LeanLibrary.SectorFrontier
