module

public import LeanLibrary.ComplexDynamics.QuadraticDegree.Relative
public import LeanLibrary.ComplexDynamics.QuadraticDegree.Chain
public import LeanLibrary.ComplexDynamics.QuadraticDegree.Special
public import LeanLibrary.ComplexDynamics.QuadraticDegree.Regular
public import LeanLibrary.ComplexDynamics.QuadraticDegree.Analytic
public import LeanLibrary.ComplexDynamics.QuadraticDegree.Total

public section
noncomputable section

namespace LeanLibrary.QuadraticDegree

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
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback

variable {f : ℂ → ℂ} {U V : Set ℂ} {c : ℂ} {n : ℕ}

theorem branch_degree (h : ConformalOn f U ((quadraticMap c) ⁻¹' V))
    (ho : IsOpen V) (hv : IsConnected V) (hc : c ∈ V) :
    DegreeTwoOn (quadraticMap c ∘ f) U V c := by
  obtain ⟨ha,hm⟩ := return_analytic h
  exact ⟨h.source,connected_lift h (connected_quadratic_preimage hv.isPreconnected hc),
    ho,hc,ha,hm,fun _ hi hk => return_compact h hi hk,fun _ hz => return_critical h hz,
    return_special h hc,fun _ hw hn => return_regular h hw hn⟩

theorem iterate_degree (h : ConformalOn ((quadraticMap c)^[n]) U ((quadraticMap c) ⁻¹' V))
    (ho : IsOpen V) (hv : IsConnected V) (hc : c ∈ V) :
    DegreeTwoOn ((quadraticMap c)^[n+1]) U V c := by
  rw [Function.iterate_succ']
  exact branch_degree h ho hv hc

end LeanLibrary.QuadraticDegree
