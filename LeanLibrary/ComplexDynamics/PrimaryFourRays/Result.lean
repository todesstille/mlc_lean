module

public import LeanLibrary.ComplexDynamics.PrimaryFourRays.Edges
public import LeanLibrary.ComplexDynamics.PrimaryFourRays.Width
public import LeanLibrary.ComplexDynamics.PrimaryFourRays.Shift
public import LeanLibrary.ComplexDynamics.PrimaryFourRays.Signed
public import LeanLibrary.ComplexDynamics.PrimaryFourRays.Both
public import LeanLibrary.ComplexDynamics.PrimaryFourRays.Landing

public section
noncomputable section

namespace LeanLibrary.PrimaryFourRays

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
open LeanLibrary.ProperComponent
open LeanLibrary.DisjointSheets
open LeanLibrary.AngularWindows
open LeanLibrary.WindowPullback
open LeanLibrary.CentralWindows
open LeanLibrary.WindowSide
open LeanLibrary.CharacteristicGap
open LeanLibrary.OrbitCut
open LeanLibrary.CharacteristicBoundary
open LeanLibrary.ReturnPieces
open LeanLibrary.MilnorPullback
open LeanLibrary.ClosedBranch
open LeanLibrary.InnerDirections
open LeanLibrary.FourRayTips
open LeanLibrary.ReturnBoundary
open LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.PeriodicLanding
open LeanLibrary.PeriodicSpacing

variable {p : ℕ} {rev : Bool} {H : Set ℂ} {c : ℂ}

theorem primary_gap (hp : 1 < p) (h : ClosedLimb p rev H) (hc : c ∈ primarySide p rev H) :
    CharacteristicGap c (seriesAt c) (alphaPoint c) (angleLeft p rev) (angleRight p rev)
      (p-1) := by
  obtain ⟨hl,hr,hw⟩ := primary_width hp rev
  have he := primary_landing_pair hp h hc (primary_edges p rev)
  have ht := signed_exact hp rev
  obtain ⟨hu,hv⟩ := initial_exact ht (exact_double (by omega) ht)
  apply grid_gap he hl hr
  · rw [show p-1+1 = p by omega]
    exact hw
  · rw [show p-1+1 = p by omega]
    exact hu
  · rw [show p-1+1 = p by omega]
    exact hv

theorem primary_four_rays (hp : 1 < p) (h : ClosedLimb p rev H)
    (hc : c ∈ primarySide p rev H) :
    ∃ U y, FourRayReturn c (seriesAt c) (alphaPoint c)
      (angleLeft p rev) (angleRight p rev) (p-1) U y ∧
      frontier U ∩ filled c = {alphaPoint c,y} ∧
      ∀ z ∈ U, connectedComponentIn (((quadraticMap c)^[p]) ⁻¹' primarySector p rev c 0) z = U := by
  obtain ⟨U,y,k,hf,hu⟩ := milnor_8_1 (primary_gap hp h hc)
  rw [show p-1+1 = p by omega,characteristicSector,(primary_edges p rev).1,
    (primary_edges p rev).2] at hu
  exact ⟨U,y,k,hf,hu⟩

end LeanLibrary.PrimaryFourRays
