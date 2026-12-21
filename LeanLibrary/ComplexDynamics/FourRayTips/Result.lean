module

public import LeanLibrary.ComplexDynamics.FourRayTips.Windows
public import LeanLibrary.ComplexDynamics.FourRayTips.Closed
public import LeanLibrary.ComplexDynamics.FourRayTips.Width
public import LeanLibrary.ComplexDynamics.FourRayTips.Value
public import LeanLibrary.ComplexDynamics.FourRayTips.Distinct
public import LeanLibrary.ComplexDynamics.FourRayTips.Interior

public section
noncomputable section

namespace LeanLibrary.FourRayTips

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b t r : ℝ} {m : ℕ} {U : Set ℂ}

theorem four_rays_closed (h : CharacteristicGap c g x a b m)
    (k : ReturnPiece c g x a b m 0 U) (ht : t ∈ fourEdges a b m) (hr : 0 < r) :
    dynRay g (direction t) r ∈ closure U :=
  four_edge_closure h.landing.left.chart (inner_positive h.lower m).1
    (inner_positive h.lower m).2 (base_windows k) ht hr

theorem common_landing (h : CharacteristicGap c g x a b m)
    (k : ReturnPiece c g x a b m 0 U) (hr : RegularOnClosure ((quadraticMap c)^[m]) U) :
    ∃ y ∈ closure U, y ∈ characteristicSector g x a b ∧ y ≠ x ∧
      (quadraticMap c)^[m] y = -orbitPoint c x m ∧
      RayEnd c g (direction (leftInner a b m)) y ∧
      RayEnd c g (direction (rightInner a b m)) y := by
  obtain ⟨⟨y,hl⟩,⟨z,ht⟩⟩ := inner_landings h
  have hy := boundary_tip_close (S := U) hl
    (fun _ hw => four_rays_closed h k (by simp [fourEdges]) hw)
  have hz := boundary_tip_close (S := U) ht
    (fun _ hw => four_rays_closed h k (by simp [fourEdges]) hw)
  have ho := orbit_pair h m
  have hv := inner_value h.landing.parameter hl ho.right (penultimate_rays h).1
  have hw := inner_value h.landing.parameter ht ho.left (penultimate_rays h).2
  have he := hr.injective hy hz (hv.trans hw.symm)
  have hn := inner_distinct ho.nonzero hv
  exact ⟨y,hy,inner_sector h k hl hy hn,hn,hv,hl,he.symm ▸ ht⟩

end LeanLibrary.FourRayTips
