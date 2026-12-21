module

public import LeanLibrary.ComplexDynamics.PanelCancellation.Upper

/-! PanelCancellation — Match. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelCancellation











open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.DynamicalRays LeanLibrary.SlopeReindexing
open LeanLibrary.PhysicalSheetOrbit hiding level
open LeanLibrary.PhysicalRayPanels LeanLibrary.SideRectangles
open LeanLibrary.PolygonCorrespondence
variable {c e M z w : ℂ} {p n m k : ℕ} {V : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V) (b : Bool)
variable {K : Set ℂ}

open LeanLibrary.PanelCorrespondence
open LeanLibrary.WindowSlices
variable {E : ℂ → ℂ →L[ℝ] ℂ} {a s t : ℝ}

open LeanLibrary.PanelRoofs hiding paired
open LeanLibrary.DyadicContours LeanLibrary.ModelLayers LeanLibrary.PanelIntegrals
variable {x : ℝ}
open LeanLibrary.SheetRayFormula

open LeanLibrary.PanelSlopes
variable {β : ℂ}

def tail (d : 𝓕) := ∑' n : ℕ, side R b d (n+1)

theorem matched (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E)
    (hl : Lands (seriesAt e) 1 β) (hne : R.A.origin ≠ β) :
    Summable (fun x : 𝓕 × ℕ => side R (!b) x.1 (x.2+1)) ∧
    HasSum (fun d => side R b d 0 - tail R (!b) d) 0 := by
  obtain ⟨_,_,_,hr⟩ := roof_control R b he
  let σ := SlopeReindexing.slopes R.A b hl hne
  let g (d : 𝓕) := side R b d 0
  have hh : Summable (g ∘ σ) := σ.summable_iff.mpr hr
  have hf : (fun x : 𝓕 × ℕ => side R (!b) x.1 (x.2+1)) = g ∘ σ :=
    funext fun _ => PanelSlopes.paired ..
  refine ⟨hf.symm ▸ hh,?_⟩
  have hu := hh.prod.hasSum
  rw [← hh.tsum_prod,show ∑' x, (g ∘ σ) x = ∑' d, side R b d 0 from σ.tsum_eq g,← hf] at hu
  have hd := hr.hasSum.sub hu
  rw [sub_self] at hd
  exact hd

theorem tips (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : 𝓕, ∀ n : ℕ,
      ‖trace R b d (n+1) (level (n+1:ℕ))‖ ≤ B := by
  obtain ⟨B,hB,hr,_⟩ := roof_control R (!b) he
  refine ⟨B,hB,fun d n => ?_⟩
  simpa only [← PanelSlopes.tip,Bool.not_not] using hr (splice R.A (!b) d n)

end LeanLibrary.PanelCancellation
