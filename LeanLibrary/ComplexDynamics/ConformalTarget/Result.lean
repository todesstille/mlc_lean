module

public import LeanLibrary.ComplexDynamics.ConformalTarget.Proper
public import LeanLibrary.ComplexDynamics.ConformalTarget.Derivative
public import LeanLibrary.ComplexDynamics.ConformalTarget.Unique
public import LeanLibrary.ComplexDynamics.ConformalTarget.Pair
public import LeanLibrary.ComplexDynamics.ConformalTarget.Holomorphic
public import LeanLibrary.ComplexDynamics.ConformalTarget.Package

public section
noncomputable section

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

theorem degree_postcompose {f j : ℂ → ℂ} {c : ℂ} {D V W : Set ℂ}
    (h : DegreeTwoOn f D V c) (k : ConformalOn j V W) :
    DegreeTwoOn (j ∘ f) D W (j c) := by
  obtain ⟨ha,hm⟩ := post_analytic h k
  exact ⟨h.source,h.connected,k.target,k.bijective.mapsTo h.value,ha,hm,
    post_proper h k,post_critical h k,post_special h k,post_regular h k⟩

theorem degree_quadratic_like {f : ℂ → ℂ} {c : ℂ} {D V : Set ℂ}
    (h : DegreeTwoOn f D V c) (hd : FullDomain D) (hv : FullDomain V) (hs : closure D ⊆ V) :
    QuadraticLike f D V := by
  refine ⟨degree_polynomial_like h hd hv hs,degree_critical_unique h,?_⟩
  intro w hw z hz he
  constructor
  · intro ht
    rw [ht]
    exact critical_single h hz he
  · intro ht
    exact ordinary_pair h hw (fun hm => ht (hm.trans ((h.critical z hz).mp he).symm))

end LeanLibrary.ConformalTarget
