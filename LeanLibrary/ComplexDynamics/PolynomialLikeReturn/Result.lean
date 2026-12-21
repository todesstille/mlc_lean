module

public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Simple
public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Image
public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Critical
public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Special
public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Two
public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Proper

public section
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

theorem buffered_quadratic_like {c : ℂ} {n : ℕ} {D V : Set ℂ} (h : BufferedMap c n D V) :
    QuadraticLike ((quadraticMap c)^[n]) D V := by
  refine ⟨as_polynomial_like h (full_domain_simple h.source) (full_domain_simple h.target)
    (degree_onto h.degree),degree_critical_unique h.degree,?_⟩
  intro w hw z hz he
  constructor
  · intro ht
    rw [ht]
    exact critical_single h.degree hz he
  · intro ht
    exact ordinary_pair h.degree hw (fun hm => ht (hm.trans ((h.degree.critical z hz).mp he).symm))

theorem milnor_thickening {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) (hc : c ∈ trapped c (m+1) U) :
    ∃ D V, QuadraticLike ((quadraticMap c)^[m+1]) D V ∧
      staysIn ((quadraticMap c)^[m+1]) D = trapped c (m+1) U ∧
      c ∈ staysIn ((quadraticMap c)^[m+1]) D := by
  obtain ⟨D,V,hd,he⟩ := exact_restriction h hr hc
  exact ⟨D,V,buffered_quadratic_like hd,he,by rw [he]; exact hc⟩

end LeanLibrary.PolynomialLikeReturn
