module

public import LeanLibrary.ComplexDynamics.SmallSectorOpposite.Defs

public section

namespace LeanLibrary.SmallSectorOpposite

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

theorem opposite_trace_value {g : ℂ → ℂ} {c x u v y w : ℂ} (h : LandingPair c g x u v)
    (hw : RayEnd c g w x) (he : y = -x ∨ ∃ t : ℝ, 0 < t ∧ y = dynRay g (-w) t) :
    separation g u v x y = separation g u v x (-x) := by
  -- BEGIN PROOF
  rcases he with rfl | ⟨t, ht, rfl⟩
  · rfl
  · exact separation_on_ray h.left h.right (negative_end hw) (opposite_tip h.nonzero) ht
  -- END PROOF

end LeanLibrary.SmallSectorOpposite
