module

public import LeanLibrary.ComplexDynamics.ExteriorSector.Defs

public section

namespace LeanLibrary.ExteriorSector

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

theorem arc_avoids {g : ℂ → ℂ} {c x : ℂ} {a b t r : ℝ}
    (h : LandingPair c g x (direction a) (direction b)) (ha : a < t)
    (hb : t < b) (hu : b < a+1) (hr : 0 < r) :
    dynRay g (direction t) r ∈ offPair g (direction a) (direction b) x := by
  -- BEGIN PROOF
  have hat := width_distinct (direction_norm t) (direction_width ha (hb.trans hu))
  have htb := width_distinct (direction_norm b) (direction_width hb (by linarith))
  exact ⟨ray_avoids h.left (direction_norm t) hat hr,
    ray_avoids h.right (direction_norm t) htb.symm hr⟩
  -- END PROOF

end LeanLibrary.ExteriorSector
