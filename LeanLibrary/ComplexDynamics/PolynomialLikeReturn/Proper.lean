module

public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Defs

public section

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

theorem as_polynomial_like {c : ℂ} {n : ℕ} {D V : Set ℂ} (h : BufferedMap c n D V)
    (hd : IsSimplyConnected D) (hv : IsSimplyConnected V)
    (he : ((quadraticMap c)^[n]) '' D = V) : PolynomialLike ((quadraticMap c)^[n]) D V := by
  -- BEGIN PROOF
  refine ⟨⟨h.source.opened, h.target.opened⟩, ⟨h.source.bounded, h.target.bounded⟩,
    ⟨hd, hv⟩, h.strict, h.degree.analytic.differentiableOn, he, ?_⟩
  intro K hK hKV
  exact h.degree.proper K hKV hK
  -- END PROOF

end LeanLibrary.PolynomialLikeReturn
