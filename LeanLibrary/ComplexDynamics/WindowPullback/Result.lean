module

public import LeanLibrary.ComplexDynamics.WindowPullback.Onto
public import LeanLibrary.ComplexDynamics.WindowPullback.Shift
public import LeanLibrary.ComplexDynamics.WindowPullback.Integer
public import LeanLibrary.ComplexDynamics.WindowPullback.Injective
public import LeanLibrary.ComplexDynamics.WindowPullback.Equal

public section
noncomputable section

namespace LeanLibrary.WindowPullback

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

variable {g : ℂ → ℂ} {c : ℂ} {a b w : ℝ} {S T : Set ℂ}

theorem window_image (h : ExteriorChart c g) (a b : ℝ) :
    quadraticMap c '' angularWindow g a b = angularWindow g (2*a) (2*b) :=
  Subset.antisymm (window_forward (fun _ _ hr => double_chart h hr)).image_subset
    (window_surjective h a b)

theorem double_windows (h : ExteriorChart c g) (a b w : ℝ) :
    quadraticMap c '' twoWindows g a b w = twoWindows g (2*a) (2*b) (2*w) := by
  unfold twoWindows
  rw [image_union,window_image h,window_image h,mul_add,mul_sub]

theorem windows_pullback (h : ExteriorChart c g) (ht : InjOn (quadraticMap c) T)
    (hi : twoWindows g a b w ⊆ T)
    (hs : S ∩ outside c = twoWindows g (2*a) (2*b) (2*w)) :
    pullDomain (quadraticMap c) T S ∩ outside c = twoWindows g a b w :=
  sheet_window_exact ht hi hs (double_windows h a b w)
    (union_subset (windows_outside h _ _) (windows_outside h _ _))

end LeanLibrary.WindowPullback
