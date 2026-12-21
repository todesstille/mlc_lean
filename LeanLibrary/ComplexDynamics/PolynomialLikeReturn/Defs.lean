module

public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Result
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected

@[expose] public section
noncomputable section

namespace LeanLibrary.PolynomialLikeReturn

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
open LeanLibrary.SheetNeighborhood
open LeanLibrary.SheetTarget
open LeanLibrary.StrictCollar
open LeanLibrary.FilledCollar
open LeanLibrary.ParameterRayCuts
open LeanLibrary.FullPlaneDomains
open LeanLibrary.FullTrappedSet LeanLibrary.ProperComponent
open LeanLibrary.FullPreimages
open LeanLibrary.ReturnIntersection LeanLibrary.ReturnConnectivity LeanLibrary.FullPlaneDomains
open LeanLibrary.BufferedReturn
open LeanLibrary.ReturnFilledSet

/-- Expanded conditions of PaperLib's polynomial-like restriction in the plane. -/
def PolynomialLike (f : ℂ → ℂ) (D V : Set ℂ) : Prop :=
  (IsOpen D ∧ IsOpen V) ∧
  (Bornology.IsBounded D ∧ Bornology.IsBounded V) ∧
  (IsSimplyConnected D ∧ IsSimplyConnected V) ∧
  closure D ⊆ V ∧ DifferentiableOn ℂ f D ∧ f '' D = V ∧
  ∀ K : Set ℂ, IsCompact K → K ⊆ V → IsCompact (D ∩ f ⁻¹' K)

def QuadraticLike (f : ℂ → ℂ) (D V : Set ℂ) : Prop :=
  PolynomialLike f D V ∧ (∃! z : ℂ, z ∈ D ∧ deriv f z = 0) ∧
  ∀ w ∈ V, ∀ z ∈ D, deriv f z = 0 →
    (w = f z → D ∩ f ⁻¹' {w} = {z}) ∧
    (w ≠ f z → (D ∩ f ⁻¹' {w}).ncard = 2)

end LeanLibrary.PolynomialLikeReturn
