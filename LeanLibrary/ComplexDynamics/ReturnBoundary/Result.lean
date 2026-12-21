module

public import LeanLibrary.ComplexDynamics.ReturnBoundary.Regular
public import LeanLibrary.ComplexDynamics.ReturnBoundary.Two
public import LeanLibrary.ComplexDynamics.ReturnBoundary.Interior
public import LeanLibrary.ComplexDynamics.ReturnBoundary.Tips
public import LeanLibrary.ComplexDynamics.ReturnBoundary.Tip
public import LeanLibrary.ComplexDynamics.ReturnBoundary.Value

public section
noncomputable section

namespace LeanLibrary.ReturnBoundary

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

variable {g : ℂ → ℂ} {c x y z : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}

theorem piece_degree (h : CharacteristicGap c g x a b m)
    (k : ReturnPiece c g x a b m 0 U) :
    DegreeTwoOn ((quadraticMap c)^[m+1]) U (characteristicSector g x a b) c := by
  simpa only [Nat.sub_zero] using stage_degree h k

theorem boundary_regular (h : CharacteristicGap c g x a b m)
    (k : ReturnPiece c g x a b m 0 U)
    (hr : RegularOnClosure ((quadraticMap c)^[m]) U) (hz : z ∈ frontier U) :
    deriv ((quadraticMap c)^[m+1]) z ≠ 0 :=
  regular_except_value hr hz.1 (frontier_misses_value (piece_degree h k)
    (continuous_quadratic_iterate c (m+1)) hz)

theorem boundary_tips (h : CharacteristicGap c g x a b m)
    (k : ReturnPiece c g x a b m 0 U) (hy : y ∈ closure U)
    (he : (quadraticMap c)^[m] y = -orbitPoint c x m) :
    x ∈ frontier U ∧ y ∈ frontier U := by
  have hx := boundary_tip_close (S := U) h.landing.left
    (fun _ hw => four_rays_closed h k (by simp [fourEdges]) hw)
  have hd := piece_degree h k
  have ht := continuous_quadratic_iterate c (m+1)
  obtain ⟨hl,hr⟩ := image_other_tip (return_tip h) he
  exact ⟨(frontier_image_iff hd ht hx).mpr (by rw [hl]; exact tip_on_boundary h),
    (frontier_image_iff hd ht hy).mpr (by rw [hr]; exact tip_on_boundary h)⟩

end LeanLibrary.ReturnBoundary
