module

public import LeanLibrary.ComplexDynamics.SectorExterior.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.DistinctLandingDensity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.RayAccumulation LeanLibrary.PrimaryRayPeriod

def AvoidsZero (c x : ℂ) : Prop := ∀ n : ℕ, (quadraticMap c)^[n] x ≠ 0

end LeanLibrary.DistinctLandingDensity
