module

public import LeanLibrary.ComplexDynamics.SectorDoubling.Defs

public section

namespace LeanLibrary.SectorDoubling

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

theorem at_critical {g : ℂ → ℂ} {c x u v : ℂ}
    (hd : quadraticMap c 0 ∈ offPair g (u^2) (v^2) (quadraticMap c x))
    (he : separation g (u^2) (v^2) (quadraticMap c x) (quadraticMap c 0) =
      separation g u v x 0 + separation g u v x (-0)) :
    c ∈ offPair g (u^2) (v^2) (quadraticMap c x) ∧ separation g (u^2) (v^2) (quadraticMap c x) c =
      2 * separation g u v x 0 := by
  -- BEGIN PROOF
  have hzero : quadraticMap c 0 = c := by simp [quadraticMap_def]
  rw [hzero] at hd he
  exact ⟨hd, by simpa only [neg_zero, two_mul] using he⟩
  -- END PROOF

end LeanLibrary.SectorDoubling
