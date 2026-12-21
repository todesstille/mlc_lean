module

public import LeanLibrary.ComplexDynamics.HybridBlockComparison.Supply

/-! HybridBlockComparison — Chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridBlockComparison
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

/-- The estimate is independent of the particular hybrid germ. -/
theorem on_chart (h : Chart P i b c e Φ) (hx : c ∈ P.X i n) (he : e ∈ P.X b n)
    (hi : i < b) (hb : b < j) (hj : j < n)
    (hf : Free (P.drop b).sectors (n-b) e) (hq : SheetTurns.threshold ≤ P.q b)
    (hm : Complex.exp M = P.mark b j e) :
    Linked (P.mark i j c) M (WindowProducts.factor ^ 2) (weight P i b) := by
  obtain ⟨u,v,U,V,d,A,E,h₀,h₁,hE,hl⟩ := LiftDifferentials.marked h hx hi hb.le hj
  obtain ⟨hd,hA,hk,_⟩ := hl M hm
  obtain ⟨R,ha,hr,ho,hp,hw⟩ := supply h hx he hi hb hj.le h₀ h₁ hm hd hA
  obtain ⟨hg,hn⟩ := MarkedSheetEstimate.distinct he hb hj.le
  have hh : (((P.drop b).angle 0).den:ℝ) = P.q b := by
    rw [P.angle_drop,Nat.add_zero]
    rfl
  have hshape := hf.shape
  rw [hh] at hshape
  have hp' : SheetRayFormula.minimum ≤ ((P.drop b).angle 0).den := by
    rw [hh]
    exact (le_max_left ..).trans hq
  have hB (x : Family e (period P b j) M V (seriesAt e)) :
      ∃ B, Formula ((P.drop b).angle 0) (((P.drop b).sectors 0).f e) x B :=
    formula hf.shape hg hp' hf.orbit (hf.cycle (j-b) (Nat.sub_le_sub_right hj.le b)) h₁ hm x
  have hy : HasWeakFDerivOn volume ⊤ (⇑R.Y) E := ha.symm ▸ hE
  have hu := MatchedPanelMean.comparison R hshape hq (P.q_one b) hw hB hy
    (beta_lands hg).1 (ho ▸ hn) hk
  have hw' : PanelSummation.scale R (P.q b) = weight P i b := by
    rw [PanelSummation.scale,hp,MarkedBlockSurgery.weight_eq P hi.le]
  rw [hr,hw',show 4*(WindowProducts.factor/2)^2=WindowProducts.factor^2 by ring] at hu
  exact ⟨M+d,_,hd,hu,le_rfl⟩

end LeanLibrary.HybridBlockComparison
