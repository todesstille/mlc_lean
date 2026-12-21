module

public import LeanLibrary.ComplexDynamics.FourRayReturn.Outer
public import LeanLibrary.ComplexDynamics.FourRayReturn.Tip
public import LeanLibrary.ComplexDynamics.FourRayReturn.Left
public import LeanLibrary.ComplexDynamics.FourRayReturn.Right
public import LeanLibrary.ComplexDynamics.FourRayReturn.Filled

public section
noncomputable section

namespace LeanLibrary.FourRayReturn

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

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}

theorem four_ray_return (h : CharacteristicGap c g x a b m) :
    ∃ U y, FourRayReturn c g x a b m U y := by
  obtain ⟨U,k,hr⟩ := closed_return h
  obtain ⟨y,hy,hs,hn,he,hl,ht⟩ := common_landing h k hr
  have hd := piece_degree h k
  refine ⟨U,y,initial_side h k,hd,hs,hn,(image_other_tip (return_tip h) he).2,
    hl,ht,?_,fun _ hz => boundary_regular h k hr hz,?_⟩
  · rw [frontier_pullback hd (continuous_quadratic_iterate c _) (outer_boundary h),
      tip_preimages h k hr hy hn he,left_preimages h k hr hn ht,right_preimages h k hr hn hl]
    rfl
  · simpa only [stageWindows,windowScale,angleAfter,pow_zero,one_mul] using k.windows

theorem milnor_8_1 (h : CharacteristicGap c g x a b m) :
    ∃ U y, FourRayReturn c g x a b m U y ∧
      frontier U ∩ filled c = {x,y} ∧
      ∀ z ∈ U, connectedComponentIn
        (((quadraticMap c)^[m+1]) ⁻¹' characteristicSector g x a b) z = U := by
  obtain ⟨D,w,k⟩ := four_ray_return h
  exact ⟨D,w,k,filled_tips h k,fun _ hz => return_component k.degree hz⟩

end LeanLibrary.FourRayReturn
