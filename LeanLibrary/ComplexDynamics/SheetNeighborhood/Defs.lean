module

public import LeanLibrary.ComplexDynamics.RepellingDisk.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetNeighborhood

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn
open LeanLibrary.FilledSector
open LeanLibrary.MandelbrotConnected LeanLibrary.ExternalPotential LeanLibrary.ConnectedSublevel
open LeanLibrary.ReturnHeights LeanLibrary.ExternalUniformization
open LeanLibrary.SectorCollars
open LeanLibrary.CompactUnivalence LeanLibrary.ConformalPullback LeanLibrary.ClosedBranch
open LeanLibrary.TrappedReturn LeanLibrary.QuadraticDegree LeanLibrary.QuadraticPreimage
open LeanLibrary.UnivalentCollar
open LeanLibrary.OrbitCut
open LeanLibrary.RepellingDisk

structure SheetNeighborhood (c x : ℂ) (m : ℕ) (U S N : Set ℂ) : Prop where
  opened : IsOpen N
  bounded : Bornology.IsBounded N
  base : closure U ∩ filled c ⊆ N
  extension : ∃ E, SheetChart c m U E ∧ closure N ⊆ E
  expands : ∃ r, ExpandingDisk ((quadraticMap c)^[m+1]) x r ∧ closure N ⊆ S ∪ ball x r

end LeanLibrary.SheetNeighborhood
