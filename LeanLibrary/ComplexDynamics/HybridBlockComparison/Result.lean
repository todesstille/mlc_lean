module

public import LeanLibrary.ComplexDynamics.HybridBlockComparison.Chart

/-! HybridBlockComparison — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridBlockComparison
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.KoenigsGerms
open LeanLibrary.LiftDifferentials LeanLibrary.PeriodTiles LeanLibrary.PeriodIntegrals
open LeanLibrary.ExteriorSheets LeanLibrary.SheetRayFormula LeanLibrary.OppositeLanding
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes LeanLibrary.MarkedLogTransfer
open LeanLibrary.CanonicalRays LeanLibrary.CanonicalFixedMarks LeanLibrary.ExteriorLogarithm
open LeanLibrary.FirstPhaseDisks LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk
open LeanLibrary.InfiniteSatelliteMarks LeanLibrary.FullCopyMarks LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.TrappedReturn LeanLibrary.ReturnLocus LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
variable {M L c e : ℂ} {U V u v : ℂ → ℂ} {Φ A : ℂ ≃ₜ ℂ}
variable {E : ℂ → ℂ →L[ℝ] ℂ} {P : Plane} {i j b n : ℕ} {C w : ℝ}

open LeanLibrary.TowerCriticalVisits LeanLibrary.FixedCopyStart LeanLibrary.PhysicalTransfer
open LeanLibrary.PhysicalCriterion
variable {Q : ℝ}

open LeanLibrary.PhysicalSheetOrbit LeanLibrary.PhysicalRayPanels LeanLibrary.BinarySheetShift
open LeanLibrary.SatelliteNesting LeanLibrary.SatelliteSector LeanLibrary.MarkedSheetEstimate

/-- Proposition 2.2, using only the two-angle start. There is no cost
per deleted level or per point in an orbit. -/
theorem comparison (hs : Start 1) (Q : ℝ) :
    ∃ Q' ≥ Q, Across Q' (WindowProducts.factor ^ 2) := by
  obtain ⟨R,_,hg⟩ := FirstPhaseDisks.uniform hs
  refine ⟨max Q (max R SheetTurns.threshold),le_max_left ..,?_⟩
  intro P n hσ hh i b j hi hb hj c hx M hm
  obtain ⟨Φ,hΦ⟩ := chart_exists hx hi (hb.trans hj).le
  have he : P.straighten i b c ∈ P.X b n := by
    rw [← P.image hi (hb.trans hj).le]
    exact mem_image_of_mem _ hx
  have hs' : Signed (P.drop b).angle 1 := by
    intro k hk
    rw [P.angle_drop]
    exact hσ _ (by omega)
  have hh' : High R (P.drop b).angle 1 := by
    intro k hk
    rw [P.angle_drop]
    exact lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) (hh _ (by omega))
  have hf := hg (P.drop b).main hs' hh' (P.drop b).sectors (n-b) (by omega) _ he
  have hw : SheetTurns.threshold ≤ P.q b :=
    ((le_max_right ..).trans (le_max_right ..)).trans (hh b (by omega)).le
  exact on_chart hΦ hx he hi hb hj hf hw hm

end LeanLibrary.HybridBlockComparison
