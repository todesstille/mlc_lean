module

public import LeanLibrary.ComplexDynamics.AngularWindows.Window
public import LeanLibrary.ComplexDynamics.AngularWindows.Endpoints
public import LeanLibrary.ComplexDynamics.AngularWindows.Tip
public import LeanLibrary.ComplexDynamics.AngularWindows.Height
public import LeanLibrary.ComplexDynamics.AngularWindows.Double
public import LeanLibrary.ComplexDynamics.AngularWindows.Outside

public section
noncomputable section

namespace LeanLibrary.AngularWindows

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b w : ℝ} {A B : Set ℂ}

theorem simultaneous_choice (h : RayEnd c g (direction a) x)
    (k : RayEnd c g (direction b) x) (hw : 0 < w)
    (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint (closure A) (closure B))
    (hi : twoWindows g a b w ⊆ A ∪ B) :
    twoWindows g a b w ⊆ A ∨ twoWindows g a b w ⊆ B := by
  have hl : a < a+w := by linarith
  have hr : b-w < b := by linarith
  have he := window_tip h (fun _ ht => window_endpoints h.chart hl (Or.inl rfl) ht)
  have hf := window_tip k (fun _ ht => window_endpoints k.chart hr (Or.inr rfl) ht)
  have hd' := hd.mono (subset_closure (s := A)) (subset_closure (s := B))
  exact common_sheet hd he hf
    (one_sheet ha hb hd' (window_connected h.chart hl).isPreconnected
      (fun _ hz => hi (Or.inl hz)))
    (one_sheet ha hb hd' (window_connected k.chart hr).isPreconnected
      (fun _ hz => hi (Or.inr hz)))

theorem windows_forward (h : ExteriorChart c g) :
    MapsTo (quadraticMap c) (twoWindows g a b w) (twoWindows g (2*a) (2*b) (2*w)) := by
  unfold twoWindows
  rw [← mul_add,← mul_sub]
  intro z hz
  rcases hz with hh | hh
  · exact Or.inl (window_forward (fun _ _ ht => double_chart h ht) hh)
  · exact Or.inr (window_forward (fun _ _ ht => double_chart h ht) hh)

end LeanLibrary.AngularWindows
