module

public import LeanLibrary.ComplexDynamics.PanelSeparation.Result

/-! Uniform Koebe costs on the physical panels, using only their finite area. -/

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

/-- Analytic extension to an entire disk around a side piece, including the
part beyond the panel. This only uses a finite hit on its connected core. -/
theorem continuation (d : 𝓕) (hw : width R ≤ 1/2) (h : Piece x t K)
    (hs : K ⊆ panel) :
    ∃ B, Disk B x (3*t/4) ∧ EqOn (panelMap R d) B K := by
  have hp : 0 < 3*t/4 := by linarith [h.positive]
  have hg := zone R.data.source R.a (width_pos R) hp h.height
    ((mul_le_of_le_one_right (width_pos R).le h.ceiling).trans hw)
  have hy : R.X ∈ filled c := cycle_filled (Nat.mul_pos (Nat.succ_pos _) R.A.positive)
    (show IsPeriodicPt (quadraticMap c) ((R.m+1)*p) R.X from returns R.linear)
  have hn : ∀ w ∈ ball x (3*t/4), targetAt R w ≠ (quadraticMap c)^[(R.m+1)*d.val.1] R.X := by
    intro w hh he
    exact escape R.data.source R.a (width_pos R) (in_upper h.height hh)
      (he.symm ▸ (filled_iter_iff c R.X _).mpr hy : targetAt R w ∈ filled c)
  obtain ⟨B,hB,he⟩ := StabilizedBranches.extend hg (h.small h.center) R.linear rfl hn
    (panel_hits R d (hs h.center))
  exact ⟨B,⟨hp,hB.analytic,hB.injective hg.injective⟩,
    agree hg h.small h.connected R.linear rfl ((panel_cont R d).mono hs)
      (hB.analytic.continuousOn.mono h.small) (fun _ hz => panel_hits R d (hs hz))
      (fun _ hz => hB.hit _ (h.small hz)) h.center he.symm⟩

theorem side_closed (hs : K ⊆ panel) (hz : z ∈ closure K) (hp : 0 < z.re) : z ∈ panel := by
  have hu : closure K ⊆ {w : ℂ | w.re ≤ 1 ∧ w.im ∈ Icc (0:ℝ) 1} :=
    closure_minimal (fun _ hw => (hs hw).2)
      ((isClosed_le continuous_re continuous_const).inter (isClosed_Icc.preimage continuous_im))
  exact ⟨hp,hu hz⟩

theorem boundary_eq (d : 𝓕) (h : Piece x t K) (hs : K ⊆ panel)
    (hB : Disk B x (3*t/4)) (he : EqOn (panelMap R d) B K)
    (hz : z ∈ closure K) (hh : z ∈ closedBall x (5*t/8)) : panelMap R d z = B z := by
  have hu : z ∈ ball x (3*t/4) := mem_ball.mpr
    ((mem_closedBall.mp hh).trans_lt (by linarith [h.positive]))
  have hp := side_closed hs hz (in_upper h.height hu)
  have h₀ : (𝓝[K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have ht := ((panel_cont R d) z hp).mono hs
  exact tendsto_nhds_unique (ht.tendsto.congr' (he.eventuallyEq_of_mem self_mem_nhdsWithin))
    (hB.analytic _ hu).continuousAt.continuousWithinAt

end LeanLibrary.PanelSupply
