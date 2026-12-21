module

public import LeanLibrary.ComplexDynamics.PanelEndpoints.Roof

/-! PanelEndpoints — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelEndpoints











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

open LeanLibrary.PanelCancellation

open LeanLibrary.CorrectedIntegrals
open LeanLibrary.CorrectedContours hiding side
open LeanLibrary.PanelSlopes
variable {γ φ : ℝ → ℂ} {v u : ℂ}

open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.ModelSquareSum
variable {α : ℚ} {P Q : ℝ} {d : Family e p M V (seriesAt e)} {B : ℂ → ℂ}

theorem finite (d : 𝓕) (v : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), PanelSummation.row R d v k =
      sidesAt R.Y (branch d) v n + fixed R.Y (branch d) v +
        ∑ k ∈ Finset.range (n+1), discrepancy R d k + ends R d v (n+1) := by
  rw [SheetBoundaryIntegral.rows (sheet d).analytic R.Y.continuous]
  induction n with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one,PanelSummation.row,charge,row,discrepancy,ite_true]
    linear_combination lanes R d v 0 + stationary_eq R d v
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f:=row _ _ _),
      Finset.sum_range_succ (f:=discrepancy R d),ih]
    have hg : PanelSummation.row R d v (n+1) = pair (R.m+1) (panelMap R d) (branch d) v (n+1) := by
      simp [PanelSummation.row,charge]
    have hf : row R.Y (branch d) v (n+1) = turn R.Y (branch d) v (n+1) := by simp [row]
    have ht : discrepancy R d (n+1) = PanelSlopes.side R false d (n+1) -
        PanelSlopes.side R true d (n+1) := by simp [discrepancy]
    rw [hg,hf,ht]
    have hh := lanes R d v (n+1)
    rw [internal,internal] at hh
    unfold ends at *
    linear_combination hh

theorem lower_limit (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E)
    (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hb : Formula α z d B) :
    Tendsto (fun n : ℕ => lower R b d (B 0) (n+1)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := PanelCancellation.tips R b he
  obtain ⟨_,_,ht,hr⟩ := ModelSquareSum.estimate h R.data.target hp hb
  have hh := ((VanishingCrosscut.sum_limit ht (SheetTurns.length P)).comp
    (tendsto_add_atTop_nat 1)).const_mul C
  rw [mul_zero] at hh
  refine squeeze_zero_norm (fun n => ?_) hh
  rw [lower,endAt,endpoint,norm_mul,← dist_eq_norm]
  exact mul_le_mul (hc d n) (hr _ _ (track_layer _ (left_mem_Icc.mpr
    (by linarith [level_pos (n+1:ℕ)])))) dist_nonneg hC

theorem ends_limit (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E)
    (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hb : Formula α z d B) :
    Tendsto (fun n : ℕ => ends R d (B 0) (n+1)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hh := (lower_limit R false he h hp hb).sub (lower_limit R true he h hp hb)
  simpa only [internal,sub_zero,ends] using hh

end LeanLibrary.PanelEndpoints
