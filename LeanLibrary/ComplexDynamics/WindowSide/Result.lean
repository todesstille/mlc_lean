module

public import LeanLibrary.ComplexDynamics.WindowSide.Middle
public import LeanLibrary.ComplexDynamics.WindowSide.Wrap
public import LeanLibrary.ComplexDynamics.WindowSide.Touch
public import LeanLibrary.ComplexDynamics.WindowSide.Off
public import LeanLibrary.ComplexDynamics.WindowSide.Split
public import LeanLibrary.ComplexDynamics.WindowSide.Contain

public section
noncomputable section

namespace LeanLibrary.WindowSide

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b A w : ℝ} {S : Set ℂ}

theorem window_outside (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hb : b < a+1) (hw : 0 < w)
    (hs : IsPreconnected S)
    (ho : Disjoint S (frontier (raySector g x (direction a) (direction b))))
    (hi : angularWindow g A (A+w) ⊆ S) (hn : direction A ≠ direction a)
    (he : dynRay g (direction A) 1 ∉ raySector g x (direction a) (direction b)) :
    S ⊆ raySector g x (direction b) (direction a) := by
  refine (either_side h (direction_width ha hb) hs ho).resolve_left ?_
  intro ht
  by_cases hv : direction A = direction b
  · obtain ⟨z,hz,hz'⟩ := wrap_meets h ha hb hw hv
    exact Set.disjoint_left.mp (sector_disjoint _ _ _ _) (ht (hi hz)) hz'
  · exact he (closure_off_pair h (window_reaches h.left.chart hw (hi.trans ht))
      (ray_off_other h hn hv))

theorem window_returns (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hb : b < a+1) (hw : 0 < w)
    (hs : IsPreconnected S)
    (ho : Disjoint S (frontier (raySector g x (direction a) (direction b))))
    (hi : angularWindow g a (a+w) ⊆ S) :
    S ⊆ raySector g x (direction a) (direction b) :=
  window_inside h ha hb hs ho hi (intersect_window ha hw)

end LeanLibrary.WindowSide
