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

theorem negative_trace {g : ℂ → ℂ} {c x u y : ℂ} (h : RayEnd c g u x)
    (he : -y = x ∨ ∃ t : ℝ, 0 < t ∧ -y = dynRay g u t) :
    y = -x ∨ ∃ t : ℝ, 0 < t ∧ y = dynRay g (-u) t := by
  -- BEGIN PROOF
  rcases he with he | ⟨t, ht, he⟩
  · exact Or.inl (neg_eq_iff_eq_neg.mp he)
  · refine Or.inr ⟨t, ht, ?_⟩
    rw [negative_ray h ht]
    exact neg_eq_iff_eq_neg.mp he
  -- END PROOF

end LeanLibrary.SmallSectorOpposite
