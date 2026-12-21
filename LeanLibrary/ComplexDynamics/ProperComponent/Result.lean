module

public import LeanLibrary.ComplexDynamics.ProperComponent.Closed
public import LeanLibrary.ComplexDynamics.ProperComponent.Boundary
public import LeanLibrary.ComplexDynamics.ProperComponent.Maximal
public import LeanLibrary.ComplexDynamics.ProperComponent.Forward
public import LeanLibrary.ComplexDynamics.ProperComponent.Iterate

public section
noncomputable section

namespace LeanLibrary.ProperComponent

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
open LeanLibrary.QuadraticDegree

variable {f : ℂ → ℂ} {U V : Set ℂ} {c z : ℂ} {n : ℕ}

theorem full_component (h : DegreeTwoOn f U V c) (hf : Continuous f) (hz : z ∈ U) :
    connectedComponentIn (f ⁻¹' V) z = U :=
  proper_component h.source h.connected h.maps
    (fun _ hw => proper_closure hf.continuousAt h.target h.proper hw) hz

theorem frontier_maps (h : DegreeTwoOn f U V c) (hf : Continuous f) :
    MapsTo f (frontier U) (frontier V) :=
  proper_boundary hf h.source h.target h.maps
    (fun _ hw => proper_closure hf.continuousAt h.target h.proper hw)

theorem return_component (h : DegreeTwoOn ((quadraticMap c)^[n]) U V c) (hz : z ∈ U) :
    connectedComponentIn (((quadraticMap c)^[n]) ⁻¹' V) z = U :=
  full_component h (continuous_quadratic_iterate c n) hz

end LeanLibrary.ProperComponent
