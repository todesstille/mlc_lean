module

public import LeanLibrary.ComplexDynamics.DirichletLoss.Weighted

/-! DirichletLoss — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DirichletLoss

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

open LeanLibrary.PhysicalSheetOrbit LeanLibrary.PhysicalRayPanels LeanLibrary.BinarySheetShift
open LeanLibrary.SatelliteNesting LeanLibrary.SatelliteSector LeanLibrary.MarkedSheetEstimate

open LeanLibrary.PhysicalDirichlet LeanLibrary.LevelDebits LeanLibrary.TransferLoss
variable {d : ℕ} {α K : ℝ} {S : System}

def Energy (P : Plane) (n d : ℕ) (K C γ : ℝ) :=
  ∀ i j, i+1+d ≤ j → j < n → (j:ℝ)-(i+1:ℕ) < K*ell P.q i →
    Affordable P i (i+1) j n (C*(pairSum P.q i)^γ)

/-- The energy exponent is twice the near loss exponent. The constants
do not depend on the range K or the starting depth. -/
theorem near (hs : Start 1) (C : ℝ) :
    ∃ Q C' : ℝ, 0 < C' ∧ ∀ {P : Plane} {n d : ℕ} {K α : ℝ}, Signed P.angle n →
      High Q P.angle n → 1 ≤ d → 0 ≤ α → Energy P n d K C (2*α) →
      Near P.q (TransferLoss.U P n) n d K C' α := by
  obtain ⟨Q,C',hh,hw⟩ := weighted hs C
  refine ⟨Q,C',hh,?_⟩
  intro P n d K α hσ hg hd ha he i j hij hj hi
  have hp : 1 ≤ pairSum P.q i := by
    unfold pairSum
    linarith [P.q_one i,P.q_one (i+1)]
  refine hw hσ hg (Nat.lt_succ_self i) (by omega) hj (Real.one_le_rpow hp ha) ?_
  have hm := he i j hij hj hi
  rw [mul_comm (2:ℝ) α,← Nat.cast_ofNat (n:=2),Real.rpow_mul_natCast (zero_le_one.trans hp)] at hm
  exact hm

theorem corollary (hs : Start 1) (C : ℝ) :
    ∃ Q C' : ℝ, 0 < C' ∧ ∀ {P : Plane} {n d : ℕ} {K : ℝ}, Signed P.angle n →
      High Q P.angle n → 1 ≤ d → Energy P n d K C (3/2) →
      Near P.q (TransferLoss.U P n) n d K C' (3/4) := by
  obtain ⟨Q,C',hh,hw⟩ := near hs C
  refine ⟨Q,C',hh,?_⟩
  intro P n d K hσ hg hd he
  exact hw hσ hg hd (by norm_num) (by rwa [show 2*(3/4:ℝ)=3/2 by norm_num])

end LeanLibrary.DirichletLoss
