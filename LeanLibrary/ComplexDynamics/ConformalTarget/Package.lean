module

public import LeanLibrary.ComplexDynamics.ConformalTarget.Defs

public section

namespace LeanLibrary.ConformalTarget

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
open LeanLibrary.PolynomialLikeReturn

theorem degree_polynomial_like {f : ℂ → ℂ} {c : ℂ} {D V : Set ℂ}
    (h : DegreeTwoOn f D V c) (hd : FullDomain D) (hv : FullDomain V) (hs : closure D ⊆ V) :
    PolynomialLike f D V := by
  -- BEGIN PROOF
  exact ⟨⟨hd.opened, hv.opened⟩, ⟨hd.bounded, hv.bounded⟩,
    ⟨full_domain_simple hd, full_domain_simple hv⟩, hs, h.analytic.differentiableOn,
    degree_onto h, fun K hK hKV => h.proper K hKV hK⟩
  -- END PROOF

end LeanLibrary.ConformalTarget
