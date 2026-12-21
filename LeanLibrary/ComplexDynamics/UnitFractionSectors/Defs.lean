module

public import LeanLibrary.ComplexDynamics.CyclicSectors.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.UnitFractionSectors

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
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait

def sectorWidth (p i : ℕ) := (2:ℝ)^i * firstAngle p
def startAngle (p : ℕ) (rev : Bool) := if rev then -firstAngle p else firstAngle p
def signedMultiplier (p : ℕ) (rev : Bool) :=
  if rev then internalRotation (-(1/(p:ℝ))) else primaryMultiplier p
def edgeAt (p : ℕ) (rev : Bool) (i : ℕ) := direction ((2:ℝ)^i * startAngle p rev)
def startEdge (p : ℕ) (rev : Bool) (i : ℕ) :=
  if rev then edgeAt p rev (i+1) else edgeAt p rev i
def endEdge (p : ℕ) (rev : Bool) (i : ℕ) :=
  if rev then edgeAt p rev i else edgeAt p rev (i+1)

end LeanLibrary.UnitFractionSectors
