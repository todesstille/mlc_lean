module

public import LeanLibrary.ComplexDynamics.SectorPartition.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CyclicSectors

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
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition

structure SectorCycle (c : ℂ) (g : ℂ → ℂ) (x : ℂ) (p : ℕ) (U V : ℕ → ℂ)
    (d : ℕ → ℝ) : Prop extends SectorFan c g x p U V d where
  fixed : quadraticMap c x = x
  period : 1 < p
  narrow : ∀ i, i+1 < p → d i < 1/2
  wide : 1/2 < d (p-1)
  step : ∀ i, i+1 < p → U (i+1) = (U i)^2 ∧ V (i+1) = (V i)^2
  wrap : U 0 = (U (p-1))^2 ∧ V 0 = (V (p-1))^2

end LeanLibrary.CyclicSectors
