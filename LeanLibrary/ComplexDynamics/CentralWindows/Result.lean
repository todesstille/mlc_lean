module

public import LeanLibrary.ComplexDynamics.CentralWindows.Shift
public import LeanLibrary.ComplexDynamics.CentralWindows.Negative
public import LeanLibrary.ComplexDynamics.CentralWindows.Translate
public import LeanLibrary.ComplexDynamics.CentralWindows.Opposite
public import LeanLibrary.ComplexDynamics.CentralWindows.One
public import LeanLibrary.ComplexDynamics.CentralWindows.All

public section
noncomputable section

namespace LeanLibrary.CentralWindows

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

theorem central_windows {g : ℂ → ℂ} {c x : ℂ} {A B a b d w : ℝ}
    (h : LandingPair c g x (direction a) (direction b)) (ha : a < b) (hb : b < a+1)
    (hd : angularWidth (direction B) (direction A) d) (hs : d+w = 1/2)
    (he : direction (2*A) = direction a) (hw : 2*w = b-a) :
    ((quadraticMap c) ⁻¹' raySector g x (direction a) (direction b)) ∩ outside c =
      twoWindows g A B w := by
  have hc := h.left.chart
  have hi := (first_window_image hc he hw).trans (sector_chart h ha hb).symm
  have ht := opposite_windows (g := g) hs (width_shift hd)
    (fun a b => half_window a b (fun _ _ hr => negative_window_point hc hr))
  rw [twoWindows,ht]
  exact both_preimages (windows_outside hc _ _) hi

end LeanLibrary.CentralWindows
