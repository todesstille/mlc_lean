module

public import LeanLibrary.ComplexDynamics.PhysicalDirichlet.Result

/-! Part II Corollary 5.3 with a free energy exponent. -/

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

/-- The extension is required only on the actual lifted cells.
The chart, coordinates and lift can depend on the chosen parameter. -/
def Affordable (P : Plane) (i b j n : ℕ) (D : ℝ) :=
  ∀ c ∈ P.X i n, let e := P.straighten i b c; ∀ M, Complex.exp M = P.mark b j e →
    ∃ (Φ : ℂ ≃ₜ ℂ) (u v U V : ℂ → ℂ) (A : ℂ ≃ₜ ℂ) (L : ℂ),
      Chart P i b c e Φ ∧
      Linear ((quadraticMap c)^[period P i j]) (tip P i j c) (P.mark i j c) u v ∧
      Linear ((quadraticMap e)^[period P b j]) (tip P b j e) (P.mark b j e) U V ∧
      Complex.exp L = P.mark i j c ∧
      Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L ∧
      Budget A.symm (PhysicalDirichlet.cells e (period P b j) M V A) (D*M.re)

theorem weighted (hs : Start 1) (C : ℝ) :
    ∃ Q C' : ℝ, 0 < C' ∧ ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n →
      ∀ {i b j w}, i < b → b < j → j < n → (1:ℝ) ≤ w →
      Affordable P i b j n (C*w^2) → TransferLoss.U P n b j - C'*w ≤ TransferLoss.U P n i j := by
  obtain ⟨R,_,hg⟩ := FirstPhaseDisks.uniform hs
  obtain ⟨S,hS,hC,_⟩ := systems (max R SheetRayFormula.minimum) (C/Real.pi) 0
  refine ⟨S.Q,(margin S.C S.t)⁻¹,(inv_pos.mpr (margin_control S.one S.small S.cap).1),?_⟩
  intro P n hσ hh i b j w hi hb hj hw h
  have hs' : Signed (P.drop b).angle 1 := by
    intro k hk
    rw [P.angle_drop]
    exact hσ _ (by omega)
  have hh' : High R (P.drop b).angle 1 := by
    intro k hk
    rw [P.angle_drop]
    exact lt_of_le_of_lt ((le_max_left ..).trans hS) (hh _ (by omega))
  have hq : SheetRayFormula.minimum ≤ P.q b :=
    ((le_max_right ..).trans hS).trans (hh b (by omega)).le
  have hv : Valid S P n := ⟨hσ,hh⟩
  apply hv.stay hi hb hj.le hw
  refine Cost.matching ?_ hi (hb.trans hj).le hC
  intro c hx M hm
  obtain ⟨Φ,u,v,U,V,A,L,hΦ,hv,hV,hl,ha,hc⟩ := h c hx M hm
  have he : P.straighten i b c ∈ P.X b n := by
    rw [← P.image hi (hb.trans hj).le]
    exact mem_image_of_mem _ hx
  have hf := hg (P.drop b).main hs' hh' (P.drop b).sectors (n-b) (by omega) _ he
  exact ⟨L,_,hl,PhysicalDirichlet.on_chart hΦ hx he hi hb hj hf hq hv hV hm hl ha hc,
    (show C*w^2/Real.pi = C/Real.pi*w^2 by ring).le⟩

end LeanLibrary.DirichletLoss
