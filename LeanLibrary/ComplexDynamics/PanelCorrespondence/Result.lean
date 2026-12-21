module

public import LeanLibrary.ComplexDynamics.PanelCorrespondence.Step

/-! PanelCorrespondence — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelCorrespondence











open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.DynamicalRays LeanLibrary.SlopeReindexing
open LeanLibrary.PhysicalSheetOrbit LeanLibrary.PhysicalRayPanels LeanLibrary.SideRectangles
open LeanLibrary.PolygonCorrespondence LeanLibrary.Tuning
variable {c e M z w : ℂ} {p n m k : ℕ} {V : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V) (b : Bool)
variable {K : Set ℂ}

open LeanLibrary.OrderedExteriorLift
variable {E : ℂ → ℂ →L[ℝ] ℂ}

theorem compact_band {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ half ∧
      ∀ (d : 𝓕), ∀ w ∈ panel, t ≤ w.re → model R d (argAt R w) (htAt R w) ∈ K := by
  have hp := width_pos R
  obtain ⟨K,hK,hs,hh⟩ := SheetProfiles.bounded R.A R.data R.log R.base
    (mul_pos hp ht) (mul_le_of_le_one_right hp.le ht')
  refine ⟨K,hK,hs,fun d w hw hl => ?_⟩
  have h := args R hw
  exact hh d _ h.1 _ ⟨mul_le_mul_of_nonneg_left hl hp.le,h.2.2⟩

theorem upper_bounds {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hk : IsCompact K) (hp : K ⊆ half)
    (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E) :
    ∃ (B : ℝ) (r : 𝓕 → ℝ), 0 ≤ B ∧ Summable r ∧ (∀ d, 0 ≤ r d) ∧
      ∀ (d : 𝓕), ∀ w ∈ panel, t ≤ w.re → ∀ z ∈ K,
        ‖err R d w z‖ ≤ B ∧ ‖coeff R d w z‖ ≤ r d := by
  obtain ⟨J,hJ,hj,hh⟩ := compact_band R ht ht'
  have hu := hk.union hJ
  have hs := union_subset hp hj
  obtain ⟨B,hB,hb⟩ := FullSheetOscillation.uniform R.A hu hs R.lift.forward
  obtain ⟨r,hr,hn,hc⟩ := CompactSheetCosts.majorant R.A hu hs R.lift.forward he
  refine ⟨B,r,hB,hr,hn,?_⟩
  intro d w hw ht z hz
  have hm : model R d (argAt R w) (htAt R w) ∈ K ∪ J := Or.inr (hh d w hw ht)
  have hz' : z ∈ K ∪ J := Or.inl hz
  rw [coeff,norm_mul,err,panelMap,entry,← dist_eq_norm]
  exact ⟨hb d _ hm _ hz',hc d _ hm _ hz' _ hz'⟩

end LeanLibrary.PanelCorrespondence
