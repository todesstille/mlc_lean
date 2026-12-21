module

public import LeanLibrary.ComplexDynamics.SectorCoordinates.Defs

public section

namespace LeanLibrary.SectorCoordinates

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

theorem angle_inside {g : ℂ → ℂ} {c x : ℂ} {a b t r : ℝ}
    (h : LandingPair c g x (direction a) (direction b)) (ha : a < b)
    (ht : t ∈ Ico a (a+1)) (hr : 0 < r)
    (hy : dynRay g (direction t) r ∈ raySector g x (direction a) (direction b))
    (hl : dynRay g (direction a) r ∉ offRay g (direction a) x)
    (hr' : dynRay g (direction b) r ∉ offRay g (direction b) x) :
    t ∈ Ioo a b := by
  -- BEGIN PROOF
  have hat : a < t := lt_of_le_of_ne ht.1 fun he => hl (he.symm ▸ hy.1.1)
  refine ⟨hat, lt_of_not_ge ?_⟩
  intro hbt
  rcases lt_or_eq_of_le hbt with hlt | he
  · have hb := beyond_rays h ha hlt ht.2 hr
    rw [reverse_sector] at hb
    exact (not_lt_of_ge hb.2.le) hy.2
  · exact hr' (he.symm ▸ hy.1.2)
  -- END PROOF

end LeanLibrary.SectorCoordinates
