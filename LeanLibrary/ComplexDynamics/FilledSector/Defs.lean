module

public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FilledSector

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn

def sectorBase (c x : ℂ) (g : ℂ → ℂ) (a b : ℝ) :=
  closure (characteristicSector g x a b) ∩ filled c

def oppositeSide (g : ℂ → ℂ) (x : ℂ) (a b : ℝ) :=
  raySector g x (direction b) (direction a)

end LeanLibrary.FilledSector
