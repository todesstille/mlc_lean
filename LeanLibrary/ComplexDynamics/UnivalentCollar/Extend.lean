module

public import LeanLibrary.ComplexDynamics.UnivalentCollar.Defs

public section

namespace LeanLibrary.UnivalentCollar

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn
open LeanLibrary.FilledSector
open LeanLibrary.MandelbrotConnected LeanLibrary.ExternalPotential LeanLibrary.ConnectedSublevel
open LeanLibrary.ReturnHeights LeanLibrary.ExternalUniformization
open LeanLibrary.SectorCollars
open LeanLibrary.CompactUnivalence LeanLibrary.ConformalPullback LeanLibrary.ClosedBranch
open LeanLibrary.TrappedReturn LeanLibrary.QuadraticDegree LeanLibrary.QuadraticPreimage

theorem chart_on_sheet {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : ClosedReturn c g x a b m U y) (hk : IsCompact (lowSheet c U))
    (ha : ∀ z, AnalyticAt ℂ ((quadraticMap c)^[m]) z) :
    ∃ E, SheetChart c m U E := by
  -- BEGIN PROOF
  have hs : lowSheet c U ⊆ closure U := inter_subset_left
  obtain ⟨E, hE, hchart⟩ := compact_univalence hk ha (iterate_open c m)
    (h.branch.injective.mono hs) (fun z hz => h.branch.regular z (hs hz))
  exact ⟨E, hE, hchart⟩
  -- END PROOF

end LeanLibrary.UnivalentCollar
