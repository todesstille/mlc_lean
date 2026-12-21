module

public import LeanLibrary.ComplexDynamics.TurnFactorization.Result

@[expose] public section
noncomputable section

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

structure LandingPair (c : ℂ) (g : ℂ → ℂ) (x u v : ℂ) : Prop where
  parameter : c ∈ mandelbrotSet
  orbit : AvoidsZero c x
  nonzero : x ≠ 0
  left : RayEnd c g u x
  right : RayEnd c g v x

end LeanLibrary.SectorDoubling
