module

public import LeanLibrary.ComplexDynamics.MarkedBlockSurgery.Cell

/-! MarkedBlockSurgery — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedBlockSurgery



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

open LeanLibrary.MarkedSheetEstimate LeanLibrary.PhysicalInversion LeanLibrary.ExteriorPiece
open LeanLibrary.PolygonCorrespondence LeanLibrary.SideRectangles
variable {θ ω : ℝ}
open LeanLibrary.RationalSatelliteChains

/-- The outstanding geometric existence statement. The chart and marking
are selected without reference to a later repelling orbit or to any
choice of logarithms. -/
def MarkedAt (Q : ℝ) :=
  ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n →
    ∀ {i b}, i < b → b+1 < n →
      ∀ c ∈ P.X i n, ∃ Φ θ ω, Realization P i b c (P.straighten i b c) Φ θ ω

theorem cells (hs : Start 1) (h : MarkedAt Q) :
    ∃ Q' ≥ Q, Cells Q' (WindowProducts.factor / 2) := by
  obtain ⟨R,_,hg⟩ := FirstPhaseDisks.uniform hs
  refine ⟨max Q (max R SheetTurns.threshold),le_max_left ..,?_⟩
  intro P n hσ hh i b j hi hb hj c hx
  obtain ⟨Φ,θ,ω,hr⟩ := h hσ (fun k hk =>
    lt_of_le_of_lt (le_max_left ..) (hh k hk)) hi (by omega : b+1 < n) c hx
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
  exact cell hr hx he hi hb hj hf hw

/-- Uniform over every finite height, all signs, every allowed block
and all lifts. No quantitative dilatation bound occurs among the inputs. -/
theorem comparison (hs : Start 1) (h : MarkedAt Q) :
    ∃ Q' ≥ Q, Across Q' (WindowProducts.factor ^ 2) := by
  obtain ⟨q,hq,hc⟩ := cells hs h
  obtain ⟨q',hq',ha⟩ := MarkedSheetEstimate.across hs
    (div_nonneg WindowProducts.factor_pos.le (by norm_num)) hc
  rw [show 4*(WindowProducts.factor / 2)^2 = WindowProducts.factor ^ 2 by ring] at ha
  exact ⟨q',hq.trans hq',ha⟩

end LeanLibrary.MarkedBlockSurgery
