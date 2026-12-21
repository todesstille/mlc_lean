module

public import LeanLibrary.ComplexDynamics.SheetRayFormula.Result
public import LeanLibrary.ComplexDynamics.PhysicalCriterion.Result

/-! From one integral on each canonical sheet to the full multiplier comparison. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedSheetEstimate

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

/-- Model data actually available for the one-cell estimate. The two
sheet areas are those of the canonical domain and its lifted image. -/
def Each (P : Plane) (b j : ℕ) (e M : ℂ) (V : ℂ → ℂ) (A : ℂ ≃ₜ ℂ)
    (E : ℂ → ℂ →L[ℝ] ℂ) (C w : ℝ) :=
  ∀ d : Family e (period P b j) M V (seriesAt e), ∀ B,
    Formula ((P.drop b).angle 0) (tip P b b e) d B →
    ‖∫ z in domain d, bar E z‖ ≤ C*w*√(area (A '' domain d) * area (domain d))

theorem distinct (he : e ∈ P.X b n) (hb : b < j) (hj : j ≤ n) :
    e ∈ mandelbrotSet ∧ tip P b j e ≠ betaPoint e := by
  have hh := (P.drop b).main
  have hg := (SignedPhaseGeometry.marked hh he).2.2
  have hm : minimalPeriod (quadraticMap e) (tip P b j e) = period P b j :=
    ((P.drop b).sectors (j-b)).data.branch.exactPeriod e (copy_branch hh.2
      (Nat.sub_le_sub_right hj b) he)
  refine ⟨hg,fun hx => ?_⟩
  rw [hx,minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt (quadraticMap e) (betaPoint e) from
    (beta_lands hg).2)] at hm
  exact (period_large P hb).ne hm

theorem pair (he : e ∈ P.X b n) (hb : b < j) (hj : j ≤ n)
    (hf : Free (P.drop b).sectors (n-b) e) (hq : SheetRayFormula.minimum ≤ P.q b)
    (hv : Linear ((quadraticMap e)^[period P b j]) (tip P b j e) (P.mark b j e) U V)
    (hm : Complex.exp M = P.mark b j e)
    (ha : Deck A M L) (hL : 0 < L.re) (hw : HasWeakFDerivOn volume ⊤ (⇑A) E)
    (hk : ∀ᵐ z : ℂ, z ∈ stays M V (filled e) → bar E z = 0)
    (hc : 0 ≤ C) (ht : 0 ≤ w) (hd : Each P b j e M V A E C w) :
    Pair L M (4*C^2*w^2) := by
  obtain ⟨hg,hn⟩ := distinct he hb hj
  have hx := chosen_chart hg
  have hy := critical_value hg
  have hu := Tuning.cycle_filled (period_pos P b j) (show IsPeriodicPt (quadraticMap e)
    (period P b j) (tip P b j e) from StabilizedBranches.returns hv)
  have hp : SheetRayFormula.minimum ≤ ((P.drop b).angle 0).den := by
    rw [P.angle_drop,Nat.add_zero]
    exact hq
  have ht' (d : Family e (period P b j) M V (seriesAt e)) :
      ∃ B, Formula ((P.drop b).angle 0) (tip P b b e) d B := by
    rw [show tip P b b e = ((P.drop b).sectors 0).f e by rw [tip,Nat.sub_self]]
    exact formula hf.shape hg hp hf.orbit (hf.cycle (j-b) (Nat.sub_le_sub_right hj b)) hv hm d
  let := ExteriorSheets.countable hx hy hv hm
  refine sum_sheets ha (log_positive hm hv.expands) hL hw
    (ExteriorSheets.separate hx hy hv hm) (fun d => (open_domain hx d).measurableSet)
    (fun d => (ht' d).choose_spec.bounded)
    (ExteriorSheets.supported hx (beta_lands hg).1 hy hu hn (period_pos P b j) hv hm hk)
    hc ht ?_
  exact fun d => hd d _ (ht' d).choose_spec

end LeanLibrary.MarkedSheetEstimate
