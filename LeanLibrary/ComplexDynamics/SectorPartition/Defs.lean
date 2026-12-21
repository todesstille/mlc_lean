module

public import LeanLibrary.ComplexDynamics.SectorFrontier.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorPartition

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

structure SectorFan (c : ℂ) (g : ℂ → ℂ) (x : ℂ) (p : ℕ) (U V : ℕ → ℂ) (d : ℕ → ℝ) : Prop where
  data : ∀ i < p, LandingPair c g x (U i) (V i)
  widths : ∀ i < p, angularWidth (U i) (V i) (d i)
  total : ∑ i ∈ Finset.range p, d i = 1
  balance : ∀ f : ℂ → ℝ, ∑ i ∈ Finset.range p, (f (U i) - f (V i)) = 0

def phaseSector (g : ℂ → ℂ) (x : ℂ) (U V : ℕ → ℂ) (i : ℕ) :=
  raySector g x (U i) (V i)

open Classical in
def sectorSet (g : ℂ → ℂ) (x : ℂ) (p : ℕ) (U V : ℕ → ℂ) (y : ℂ) :=
  (Finset.range p).filter (fun i => y ∈ phaseSector g x U V i)

end LeanLibrary.SectorPartition
