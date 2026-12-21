module

public import LeanLibrary.ComplexDynamics.MatchedPanelMean.Integral

/-! MatchedPanelMean — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MatchedPanelMean

open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.PhysicalSheetOrbit LeanLibrary.PhysicalRayPanels LeanLibrary.PanelSeparation
open LeanLibrary.CanonicalRays LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk
open LeanLibrary.ExteriorPolygon LeanLibrary.ExteriorSheets LeanLibrary.PeriodTiles
open LeanLibrary.SheetRayFormula LeanLibrary.PanelIntegrals LeanLibrary.PolygonCorrespondence
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.MarkedLogTransfer
open LeanLibrary.ModelSquareSum
variable {c e M z : ℂ} {p : ℕ} {V B : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V)
variable {α : ℚ} {P Q : ℝ} {d : Family e p M V (seriesAt e)}

open LeanLibrary.PanelCancellation LeanLibrary.BinarySheetShift
open LeanLibrary.LiftDifferentials LeanLibrary.CorrectedContours
variable {E : ℂ → ℂ →L[ℝ] ℂ} {β : ℂ}
open LeanLibrary.DynamicalRays LeanLibrary.TileMeans
open LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants LeanLibrary.TrappedReturn
open LeanLibrary.ExteriorLogarithm

theorem integral (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E)
    (hl : Lands (seriesAt e) 1 β) (hne : R.A.origin ≠ β)
    (hk : ∀ᵐ z : ℂ, z ∈ stays M V (filled e) → bar E z = 0)
    (hb : ∀ d : 𝓕, Bornology.IsBounded (domain d)) :
    HasSum (fun d : 𝓕 => ∫ z in domain d, bar E z) ((Real.pi:ℂ)*(R.P-M)) := by
  have hp := log_positive rfl R.A.linear.expands
  obtain ⟨hu,hg⟩ := exact_mean hp R.lift.forward he
  rw [← hg]
  let := ExteriorSheets.countable R.A.chart R.A.critical R.A.linear rfl
  exact PeriodIntegrals.integral_sum (ExteriorSheets.separate R.A.chart R.A.critical R.A.linear rfl)
    hp hu (local_on (bar_local he) (tile_bounded _))
    (fun d => (open_domain R.A.chart d).measurableSet)
    (fun d => local_on (bar_local he) (hb d))
    (ExteriorSheets.supported R.A.chart hl R.A.critical R.A.base hne R.A.positive R.A.linear rfl hk)

theorem mean (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hw : width R ≤ 1/2) {B : 𝓕 → ℂ → ℂ} (hb : ∀ d, Formula α z d (B d))
    (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E)
    (hl : Lands (seriesAt e) 1 β) (hne : R.A.origin ≠ β)
    (hk : ∀ᵐ z : ℂ, z ∈ stays M V (filled e) → bar E z = 0) :
    PanelSummation.Mean R B := by
  obtain ⟨hd,hc⟩ := cancels R he hl hne
  have hh := ((integral R he hl hne hk (fun d => (hb d).bounded)).mul_left (2*I)).add hc
  rw [add_zero] at hh
  exact hh.congr_fun (fun d => mass_eq R h hp hp' hw (hb d) he (hd d))

theorem comparison (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hw : width R ≤ 1/2) (hb : ∀ d : 𝓕, ∃ B, Formula α z d B)
    (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E)
    (hl : Lands (seriesAt e) 1 β) (hne : R.A.origin ≠ β)
    (hk : ∀ᵐ z : ℂ, z ∈ stays M V (filled e) → bar E z = 0) :
    Pair R.P M (4*(WindowProducts.factor / 2)^2*(PanelSummation.scale R P)^2) := by
  choose B hB using hb
  exact PanelSummation.comparison R h hp hp' hw hB (mean R h hp hp' hw hB he hl hne hk)

end LeanLibrary.MatchedPanelMean
