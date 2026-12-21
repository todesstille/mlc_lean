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

theorem arc_comparison {g : ℂ → ℂ} {c x : ℂ} {a b r : ℝ}
    (h : LandingPair c g x (direction a) (direction b)) (hr : 0 < r)
    (hi : ∀ t ∈ Ioo a b, dynRay g (direction t) r ∈ offPair g (direction a) (direction b) x)
    {t q : ℝ} (ht : t ∈ Ioo a b) (hq : q ∈ Ioo a b) :
    separation g (direction a) (direction b) x (dynRay g (direction t) r) =
    separation g (direction a) (direction b) x (dynRay g (direction q) r) := by
  -- BEGIN PROOF
  let f : ℝ → ℂ := fun s => dynRay g (direction s) r
  have hc : IsPreconnected (f '' Ioo a b) :=
    isPreconnected_Ioo.image f (angle_continuity h.left.chart hr).continuousOn
  have hf : f '' Ioo a b ⊆ offPair g (direction a) (direction b) x := by
    rintro _ ⟨s, hs, rfl⟩
    exact hi s hs
  exact constant_on_sector h.left h.right hc hf (mem_image_of_mem f ht) (mem_image_of_mem f hq)
  -- END PROOF

end LeanLibrary.ExteriorSector
