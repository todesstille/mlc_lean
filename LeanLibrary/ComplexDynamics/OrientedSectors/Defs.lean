module

public import LeanLibrary.ComplexDynamics.SectorDoubling.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.OrientedSectors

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

def angularWidth (u v : ℂ) (d : ℝ) : Prop :=
  0 < d ∧ d < 1 ∧ u/v = direction (-d)

def raySector (g : ℂ → ℂ) (x u v : ℂ) : Set ℂ :=
  {y | y ∈ offPair g u v x ∧ separation g u v x y < 0}

end LeanLibrary.OrientedSectors
