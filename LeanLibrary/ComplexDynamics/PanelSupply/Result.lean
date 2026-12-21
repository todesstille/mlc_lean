module

public import LeanLibrary.ComplexDynamics.PanelSupply.Cost

/-! PanelSupply — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelSupply




open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PhysicalSheetOrbit LeanLibrary.PhysicalRayPanels LeanLibrary.PanelSeparation
open LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion LeanLibrary.PeriodTiles
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.ExternalSeries
open LeanLibrary.CanonicalRays LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.ExternalPotential LeanLibrary.TrappedReturn LeanLibrary.Tuning
open LeanLibrary.ExteriorPiece LeanLibrary.SideRectangles LeanLibrary.PhysicalSideBounds
open LeanLibrary.ExteriorPolygon LeanLibrary.ExteriorSheets LeanLibrary.PolygonCorrespondence
variable {c e M z w x : ℂ} {p : ℕ} {V : ℂ → ℂ}
variable {s t l u : ℝ} {K : Set ℂ} {B : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V)

open scoped Function

theorem squares {W : Set ℂ} {ι : Type*} [Countable ι] {D : ι → Set ℂ} {v : ι → ℝ} {C : ℝ}
    (hn : volume W ≠ ∞) (hd : Pairwise (Disjoint on D)) (hm : ∀ i, MeasurableSet (D i))
    (hs : ∀ i, D i ⊆ W) (hc : 0 ≤ C) (hv : ∀ i, v i^2 ≤ C*area (D i)) :
    Summable (fun i => v i^2) ∧ ∑' i, v i^2 ≤ C*area W := by
  have hh : (∑' i, volume (D i)) ≤ volume W := by
    rw [← measure_iUnion hd hm]
    exact measure_mono (iUnion_subset hs)
  have he := ne_top_of_le_ne_top hn hh
  have ht := ENNReal.toReal_mono hn hh
  rw [ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top he (le_tsum (fun i => volume (D i)) i))] at ht
  have ha : Summable (fun i => area (D i)) := ENNReal.summable_toReal he
  have hb := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hv (ha.mul_left C)
  exact ⟨hb,(hb.tsum_le_tsum hv (ha.mul_left C)).trans (by
    rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left ht hc)⟩

variable (d : Family e p M V (seriesAt e)) (hw : width R ≤ 1/2)
include hw

theorem single (h : Piece x t (rect x s l))
    (hd : 0 < s) (hl : 0 < l) (he : s+l = 5*t/8) (hs : rect x s l ⊆ strip (ratio R)) :
    ∃ r, Control code (panelMap R d ∘ read) (rect x s l) t r ∧
      r^2 ≤ PhysicalSideBounds.constant*area (PanelSeparation.patch R d) := by
  obtain ⟨r,E,hr,he,_,hh⟩ := cost R d hw h hd hl he hs
  have ha : E ⊆ PanelSeparation.patch R d := hh.trans (image_mono hs)
  exact ⟨r,hr,he.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (PanelSeparation.finite R d) (measure_mono ha))
    PhysicalSideBounds.constant_pos.le)⟩

theorem verticals (b : Bool) :
    ∃ r : ℕ → ℝ,
      (∀ n, Control code (panelMap R d ∘ read) (vertical (ratio R) b (tick n)) (tick n) (r n)) ∧
      Summable (fun n => r n^2) ∧
      ∑' n, r n^2 ≤ PhysicalSideBounds.constant*area (PanelSeparation.patch R d) := by
  have he := low R
  have he' : ratio R ≤ 1/4 := shoulder_small (wake_long R.data.wake)
  have hh (n : ℕ) := cost R d hw
    (vertical_piece (η := ratio R) (b₀ := b) (tick_pos n) (tick_half n))
    (by linarith [tick_pos n]) (by linarith [tick_pos n]) (by ring)
    (vertical_strip he he' (tick_half n))
  choose r E hc hr hm hs using hh
  have he'' (n) : vertical (ratio R) b (tick n) ⊆ strip (ratio R) :=
    vertical_strip he he' (tick_half n)
  refine ⟨r,hc,squares (PanelSeparation.finite R d) (D := E) ?_ hm
    (fun n => (hs n).trans (image_mono (he'' n))) PhysicalSideBounds.constant_pos.le hr⟩
  intro k n hkn
  apply Disjoint.mono (hs k) (hs n)
  apply disjoint_image_image
  intro x hx y hy hxy
  have h₁ := vertical_height (show x ∈ vertical (ratio R) b (tick k) from hx)
  have h₂ := vertical_height (show y ∈ vertical (ratio R) b (tick n) from hy)
  have heq := panel_inj R d (included (he'' _ hx)) (included (he'' _ hy)) hxy
  subst y
  rcases hkn.lt_or_gt with hh|hh
  · linarith [ordered hh]
  · linarith [ordered hh]

theorem bounds :
    ∃ r s t, Bounds (ratio R) code (panelMap R d ∘ read) (PanelSeparation.patch R d) r s t := by
  have he := low R
  have he' : ratio R ≤ 1/4 := shoulder_small (wake_long R.data.wake)
  choose r hr hm hb using verticals R d hw
  have hh (b) := single R d hw (shelf_piece (b₀ := b) he he')
    (by positivity) (by positivity) (by ring) (shelf_strip he')
  choose s hs hs' using hh
  obtain ⟨t,ht,ht'⟩ := single R d hw roof_piece (by norm_num) (by norm_num)
    (by norm_num) (roof_strip he')
  exact ⟨r,s,t,hr,hm,hb,hs,hs',ht,ht'⟩

end LeanLibrary.PanelSupply
