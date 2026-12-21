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

theorem negative_branch {g : ℂ → ℂ} {x u v y : ℂ} {d : ℝ} (hd : angularWidth u v d)
    (hy : y ∈ raySector g x u v)
    (he : separation g u v x y = 2*Real.pi*d ∨
      separation g u v x y = 2*Real.pi*d - 2*Real.pi) :
    separation g u v x y = 2*Real.pi*d - 2*Real.pi := by
  -- BEGIN PROOF
  have hs : separation g u v x y < 0 := hy.2
  rcases he with he | he
  · rw [he] at hs
    exact (not_lt_of_ge (mul_nonneg Real.two_pi_pos.le hd.1.le) hs).elim
  · exact he
  -- END PROOF

end LeanLibrary.SmallSectorOpposite
