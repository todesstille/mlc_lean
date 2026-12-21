module

public import LeanLibrary.ComplexDynamics.PanelEndpoints.Result

/-! Global trace identity and the two-factor estimate on a lifted block. -/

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

/-- Local accounting retains the discrepancy, whose sum will be zero. -/
theorem mass_eq (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hw : width R ≤ 1/2) (hb : Formula α z d B)
    (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E) (hd : HasSum (discrepancy R d) (total R d)) :
    PanelSummation.mass R d (B 0) = (2*I*∫ z in domain d, bar E z) + total R d := by
  have ha := (sheet d).analytic
  have hi := (sheet d).injective (slit_injective R.A.chart)
  have hg : HasWeakConjWirtingerDerivOn volume ⊤ (⇑R.Y) (bar E) := by
    refine he.hasWeakConjWirtingerDerivOn.congr_ae_deriv (Eventually.of_forall (fun x => ?_))
    simp [bar,Complex.real_smul,mul_add]
  obtain ⟨_,_,ht,hr⟩ := ModelSquareSum.estimate h R.data.target hp hb
  have hl := VanishingCrosscut.limit ha hi R.Y.continuous hg (local_on (bar_local he) hb.bounded) ht hr
  have hh := (hl.add (hd.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).add
    (PanelEndpoints.ends_limit R he h hp hb)
  rw [add_zero] at hh
  have hs := (PanelSummation.rows R h hp hp' hw hb).1.of_norm
  refine tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) ?_
  exact hh.congr (fun n => (PanelEndpoints.finite R d (B 0) n).symm)

end LeanLibrary.MatchedPanelMean
