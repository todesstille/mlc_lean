module

public import LeanLibrary.ComplexDynamics.OrbitCut.Access
public import LeanLibrary.ComplexDynamics.OrbitCut.Orbit
public import LeanLibrary.ComplexDynamics.OrbitCut.Return
public import LeanLibrary.ComplexDynamics.OrbitCut.Target
public import LeanLibrary.ComplexDynamics.OrbitCut.Connected

public section
noncomputable section

namespace LeanLibrary.OrbitCut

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}

theorem orbit_pair (h : CharacteristicGap c g x a b m) (i : ℕ) :
    LandingPair c g (orbitPoint c x i) (direction (angleAfter i a)) (direction (angleAfter i b)) := by
  obtain ⟨ho,hn⟩ := orbit_regular h.landing.orbit i
  have hc := h.landing.parameter
  exact ⟨hc,ho,hn,endpoint_after h.landing.left hc i,endpoint_after h.landing.right hc i⟩

theorem return_tip (h : CharacteristicGap c g x a b m) :
    quadraticMap c (orbitPoint c x m) = x :=
  tip_return h.landing.left (orbit_pair h (m+1)).left h.leftReturn

theorem cut_sheets (h : CharacteristicGap c g x a b m) :
    ConformalStep c (upperSheet g c x a b m) (oppositeSector g x a b) ∧
    ConformalStep c (lowerSheet g c x a b m) (oppositeSector g x a b) ∧
    (quadraticMap c) ⁻¹' oppositeSector g x a b =
      upperSheet g c x a b m ∪ lowerSheet g c x a b m ∧
    Disjoint (closure (upperSheet g c x a b m)) (closure (lowerSheet g c x a b m)) := by
  have k := reverse_data (orbit_pair h m)
  obtain ⟨hd,hs⟩ := last_gap h
  obtain ⟨hl,hr,he⟩ := two_sheets k hd hs
  rw [← (last_target h (return_tip h)).1]
  exact ⟨hl,hr,he,separated_sheets k hd hs⟩

theorem gap_critical (h : CharacteristicGap c g x a b m) : c ∈ characteristicSector g x a b := by
  rw [← (last_target h (return_tip h)).2]
  exact (critical_branch (reverse_data (orbit_pair h m)) (last_gap h).1 (last_gap h).2).1

end LeanLibrary.OrbitCut
