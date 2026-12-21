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

theorem on_boundary_ray {g : ℂ → ℂ} {c x u : ℂ} {r : ℝ} (h : RayEnd c g u x) (hr : 0 < r) :
    dynRay g u r ∉ offRay g u x := by
  -- BEGIN PROOF
  have hs : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  let s : unitInterval := ⟨Real.exp (-r), (Real.exp_pos _).le, hs.le⟩
  have hn : s ≠ 1 := fun he => hs.ne (congrArg Subtype.val he)
  have hp : 0 < s.val := Real.exp_pos _
  have ht : -Real.log s.val = r := by
    change -Real.log (Real.exp (-r)) = r
    rw [Real.log_exp, neg_neg]
  intro hOff
  apply hOff s
  rw [rayDifference, (numerator_values h).2.2 s hn, ray_as_radius g u hp h.unit, ht, sub_self]
  -- END PROOF

end LeanLibrary.SectorCoordinates
