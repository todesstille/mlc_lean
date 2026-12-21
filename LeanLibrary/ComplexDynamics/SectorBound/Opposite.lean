module

public import LeanLibrary.ComplexDynamics.SectorBound.Defs

public section

namespace LeanLibrary.SectorBound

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

theorem opposite_reference {g : ℂ → ℂ} {c u v x : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hn : x ≠ 0) : -x ∈ offPair g u v x ∧
    |separation g u v x (-x)| < Real.pi := by
  -- BEGIN PROOF
  exact ⟨filled_off_pair h k (end_inside (negative_end h)) (opposite_tip hn).symm,
    lifted_semicircle h k hn⟩
  -- END PROOF

end LeanLibrary.SectorBound
