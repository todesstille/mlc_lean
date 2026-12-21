module

public import LeanLibrary.ComplexDynamics.PanelSupply.Continue

/-! PanelSupply — Cost. -/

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

/-- Affine embedding used only to reuse the existing Control and Bounds
interfaces. Its values carry no dynamical marking information. -/
def code (w : ℂ) := loc w.re ((w.im+1)/3)
def read (z : ℂ) := loc z.re (3*z.im-1)

theorem read_code (w : ℂ) : read (code w) = w := by
  apply Complex.ext <;> simp [read,code]
  ring

theorem code_cont : Continuous code := by
  unfold code loc
  fun_prop

theorem boundary_code (hz : z ∈ closure K) (hp : z ∈ panel) :
    Boundary code K z (code z) := by
  refine ⟨hz,?_,code_cont.continuousAt.continuousWithinAt⟩
  rw [code]
  refine ⟨by simpa using hp.1,?_⟩
  rw [loc_im]
  constructor <;> linarith [hp.2.2.1,hp.2.2.2]

theorem get {S : ℂ → ℂ} (h : Control code (S ∘ read) K t s)
    (hz : z ∈ closure K) (hz' : z ∈ panel) (hw : w ∈ closure K) (hw' : w ∈ panel) :
    dist (S z) (S w) ≤ s/t*dist z w := by
  simpa only [comp_apply,read_code] using h.2 (boundary_code hz hz') (boundary_code hw hw')

theorem decoded {v : ℂ} {S : ℂ → ℂ} (hz : Boundary code K z v) : (S ∘ read) v = S z := by
  have hh : (𝓝[K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
  have hv := tendsto_nhds_unique hz.2.2 code_cont.continuousAt.continuousWithinAt
  rw [hv,comp_apply,read_code]

theorem cost (d : 𝓕) (hw : width R ≤ 1/2) (h : Piece x t (rect x s l))
    (hd : 0 < s) (hl : 0 < l) (hm : s+l = 5*t/8) (hs : rect x s l ⊆ strip (ratio R)) :
    ∃ (r : ℝ) (E : Set ℂ), Control code (panelMap R d ∘ read) (rect x s l) t r ∧
      r^2 ≤ PhysicalSideBounds.constant*area E ∧ MeasurableSet E ∧ E ⊆ panelMap R d '' rect x s l := by
  obtain ⟨B,hB,hk⟩ := continuation R d hw h (hs.trans included)
  refine ⟨variationBound B x t,interiorDisk B x t,⟨(variationBound_pos h.positive hB).le,?_⟩,
    variationBound_square h.positive hB,measurableSet_ball,?_⟩
  · intro y z ζ ξ hy hz
    have h₁ := SideRectangles.near hd hl hm hy.1
    have h₂ := SideRectangles.near hd hl hm hz.1
    rw [decoded hy,decoded hz,boundary_eq R d h (hs.trans included) hB hk hy.1 h₁,
      boundary_eq R d h (hs.trans included) hB hk hz.1 h₂,variationBound,
      mul_div_cancel_right₀ _ h.positive.ne']
    exact ExteriorPiece.local_bound h.positive hB h₂ h₁
  · have hh' := covered_by (R:=panelMap R d) (D:=id) h hB hk
    rw [image_id] at hh'
    exact hh'.trans (image_mono h.large)

end LeanLibrary.PanelSupply
