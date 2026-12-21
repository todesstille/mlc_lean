module

public import LeanLibrary.ComplexDynamics.MarkedSheetEstimate.Pair

/-! MarkedSheetEstimate — Result. -/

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

/-- The choice of surgery can depend on the block and the parameter.
It is made before the choice of a logarithm of either multiplier. -/
def CellChart (P : Plane) (i b j : ℕ) (c e : ℂ) (C : ℝ) :=
  ∃ Φ, Chart P i b c e Φ ∧
    ∀ {u v U V A E M L},
      Linear ((quadraticMap c)^[period P i j]) (tip P i j c) (P.mark i j c) u v →
      Linear ((quadraticMap e)^[period P b j]) (tip P b j e) (P.mark b j e) U V →
      Complex.exp M = P.mark b j e → Complex.exp L = P.mark i j c →
      Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L →
      HasWeakFDerivOn volume ⊤ (⇑A) E →
      Each P b j e M V A E C (weight P i b)

def Cells (Q C : ℝ) :=
  ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n →
    ∀ {i b j}, i < b → b < j → j < n →
      ∀ c ∈ P.X i n, CellChart P i b j c (P.straighten i b c) C

theorem single (hc : 0 ≤ C) (hx : c ∈ P.X i n) (he : e ∈ P.X b n)
    (hi : i < b) (hb : b < j) (hj : j < n)
    (hf : Free (P.drop b).sectors (n-b) e) (hq : SheetRayFormula.minimum ≤ P.q b)
    (h : CellChart P i b j c e C) (hm : Complex.exp M = P.mark b j e) :
    Linked (P.mark i j c) M (4*C^2) (weight P i b) := by
  obtain ⟨Φ,hΦ,ha⟩ := h
  obtain ⟨u,v,U,V,d,A,E,h₀,h₁,hE,hl⟩ := LiftDifferentials.marked hΦ hx hi hb.le hj
  obtain ⟨hd,hA,hk,_⟩ := hl M hm
  have hw : 0 ≤ weight P i b := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (P.q_one b))
  exact ⟨M+d,_,hd,pair he hb hj.le hf hq h₁ hm hA.forward (log_positive hd h₀.expands) hE hk
    hc hw (ha h₀ h₁ hm hd hA hE),le_rfl⟩

/-- All multiplier comparisons, with a single threshold over all
planes, blocks and depths. Only the two-angle start is used here. -/
theorem across (hs : Start 1) (hc : 0 ≤ C) (h : Cells Q C) :
    ∃ Q' ≥ Q, Across Q' (4*C^2) := by
  obtain ⟨R,_,hg⟩ := FirstPhaseDisks.uniform hs
  refine ⟨max Q (max R SheetRayFormula.minimum),le_max_left ..,?_⟩
  intro P n hσ hh i b j hi hb hj c hx M hm
  have he : P.straighten i b c ∈ P.X b n := by
    rw [← P.image hi (hb.trans hj).le]
    exact mem_image_of_mem _ hx
  have hs' : Signed (P.drop b).angle 1 := by
    intro k hk
    rw [P.angle_drop]
    exact hσ _ (by omega)
  have hh' : High R (P.drop b).angle 1 := by
    intro k hk
    rw [P.angle_drop]
    exact lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) (hh _ (by omega))
  have hf := hg (P.drop b).main hs' hh' (P.drop b).sectors (n-b) (by omega) _ he
  have hw : SheetRayFormula.minimum ≤ P.q b :=
    ((le_max_right ..).trans (le_max_right ..)).trans (hh b (by omega)).le
  exact single hc hx he hi hb hj hf hw (h hσ
    (fun k hk => lt_of_le_of_lt (le_max_left ..) (hh k hk)) hi hb hj c hx) hm

end LeanLibrary.MarkedSheetEstimate
