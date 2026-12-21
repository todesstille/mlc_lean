module

public import LeanLibrary.ComplexDynamics.PanelCancellation.Match

/-! PanelCancellation — Result. -/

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

def discrepancy (d : 𝓕) (k : ℕ) :=
  side R false d k - side R true d k + if k = 0 then PanelRoofs.diff R d else 0

def total (d : 𝓕) :=
  side R false d 0 - tail R true d - (side R true d 0 - tail R false d) + PanelRoofs.diff R d

theorem cancels (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E)
    (hl : Lands (seriesAt e) 1 β) (hne : R.A.origin ≠ β) :
    (∀ d, HasSum (discrepancy R d) (total R d)) ∧ HasSum (total R) 0 := by
  obtain ⟨hu,hf⟩ := matched R false he hl hne
  obtain ⟨hv,ht⟩ := matched R true he hl hne
  refine ⟨fun d => ?_,?_⟩
  · have hh := (hv.prod_factor d).hasSum.sub (hu.prod_factor d).hasSum
    apply (hasSum_nat_add_iff' 1).mp
    have hg : total R d - ∑ i ∈ Finset.range 1, discrepancy R d i =
        tail R false d - tail R true d := by
      simp only [Finset.sum_range_one,total,discrepancy,ite_true]
      abel
    rw [hg]
    simpa only [discrepancy,tail,Nat.succ_ne_zero,ite_false,add_zero,Bool.not_true,
      Bool.not_false] using hh
  · have hh := (hf.sub ht).add (PanelRoofs.cancel R he)
    rw [sub_zero,add_zero] at hh
    exact hh

end LeanLibrary.PanelCancellation
