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

theorem separation_exp {g : ℂ → ℂ} {c x u v y : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hy : y ∈ offPair g u v x) :
    Complex.exp (rayLog g u x y 1 - rayLog g v x y 1) = u/v := by
  -- BEGIN PROOF
  have hn := (off_endpoint h hy.1 y).1
  rw [Complex.exp_sub, ray_log_endpoint h (log_off h hy.1), ray_log_endpoint k (log_off k hy.2)]
  exact mul_div_mul_right _ _ (sub_ne_zero.mpr hn)
  -- END PROOF

end LeanLibrary.SectorBound
