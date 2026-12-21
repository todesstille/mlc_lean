module

public import LeanLibrary.ComplexDynamics.MatchedPanelMean.Result

/-! Proposition 2.2 at arbitrary signed satellite depth. -/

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

/-- The wake and the old hybrid supply all of the exterior data.
The height in the panel is the whole block period. -/
theorem supply (h : Chart P i b c e Φ) (hx : c ∈ P.X i n) (he : e ∈ P.X b n)
    (hi : i < b) (hb : b < j) (hj : j ≤ n)
    (hv : Linear ((quadraticMap c)^[period P i j]) (tip P i j c) (P.mark i j c) u v)
    (hV : Linear ((quadraticMap e)^[period P b j]) (tip P b j e) (P.mark b j e) U V)
    (hm : Complex.exp M = P.mark b j e) (hl : Complex.exp L = P.mark i j c)
    (ha : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L) :
    ∃ R : TraceData c e (period P b j) M V, R.Y = A ∧ R.P = L ∧
      R.A.origin = tip P b j e ∧ R.m+1 = period P i b ∧ width R ≤ 1/2 := by
  obtain ⟨ht,hn⟩ := off_root hx hi (hb.le.trans hj)
  obtain ⟨_,y,D,J,W,hg,_⟩ := little_data ht hn
  let S := (P.drop i).sectors (b-i-1)
  have hc := (SignedPhaseGeometry.marked (P.drop i).main hx).2.2
  have hd := (SignedPhaseGeometry.marked (P.drop b).main he).2.2
  have hp : period P i b = S.m+1 := by
    have hh := S.length
    rw [show b-i-1+1 = b-i by omega] at hh
    exact hh
  have hd' : PhysicalRayClocks.Data c e S.a S.b S.m (S.f c) y
      ((P.drop i).root (b-i-1)) D J W Φ := by
    refine ⟨hc,hd,S.data.wake,hg,?_⟩
    have hh := (chart_iff hi).mp h
    rw [value_eq hg,S.length] at hh
    exact hh
  obtain ⟨Z,q,hZ,hq⟩ := hd'.exists_base
  have hu := Tuning.cycle_filled (period_pos P b j)
    (show IsPeriodicPt (quadraticMap e) (period P b j) (tip P b j e) from
      StabilizedBranches.returns hV)
  let T := atlas (chosen_chart hd) (critical_value hd) hu (period_pos P b j) hV hm
  have hw : Linear ((quadraticMap c)^[(S.m+1)*period P b j]) (tip P i j c)
      (Complex.exp L) u v := by
    rw [← hp,period_split P hi.le hb.le,hl]
    exact hv
  let R : TraceData c e (period P b j) M V :=
    ⟨T,Φ,S.a,S.b,S.m,S.f c,y,(P.drop i).root (b-i-1),D,J,W,hd',
      Z,q,hZ,hq,A,L,u,v,tip P i j c,hw,(h.matching hx hi hb.le hj).2,ha⟩
  exact ⟨R,rfl,rfl,rfl,hp.symm,S.data.narrow.le⟩

end LeanLibrary.HybridBlockComparison
