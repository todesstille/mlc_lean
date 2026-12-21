module

public import LeanLibrary.ComplexDynamics.SheetBoundaryIntegral.Result

/-! Deduce the block comparison from an exterior marking of one hybrid chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedBlockSurgery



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

open LeanLibrary.MarkedSheetEstimate LeanLibrary.PhysicalInversion LeanLibrary.ExteriorPiece
open LeanLibrary.PolygonCorrespondence LeanLibrary.SideRectangles
variable {θ ω : ℝ}
open LeanLibrary.RationalSatelliteChains

/-- Only boundary values from the escaping side are required. The
conjugacy is used up to the first exit, including the last transition
which remains on the permitted side. -/
structure Realization (P : Plane) (i b : ℕ) (c e : ℂ) (Φ : ℂ ≃ₜ ℂ)
    (θ ω : ℝ) : Prop where
  chart : Chart P i b c e Φ
  before : Before c e (period P i b) Φ (seriesAt e)
  positive : 0 < ω
  half : ω ≤ 1/2
  into : MapsTo (external c θ ω) (strip (shoulderLevel (period P i b))) (chamber Φ (seriesAt e))
  trace : PolygonCorrespondence.Mark (marking Φ (seriesAt e) ∘ external c θ ω) (period P i b)

theorem weight_eq (P : Plane) (hi : i ≤ b) :
    weight P i b = √(period P i b : ℝ)*P.q b := by
  have hh : (chainPeriod P.angle i:ℝ) ≠ 0 := by
    exact_mod_cast (all_positive P.main.2 i).ne'
  rw [weight,← period_scale P hi,Nat.cast_mul,mul_div_cancel_left₀ _ hh]

theorem cell (hr : Realization P i b c e Φ θ ω) (hx : c ∈ P.X i n) (he : e ∈ P.X b n)
    (hi : i < b) (hb : b < j) (hj : j < n)
    (hf : Free (P.drop b).sectors (n-b) e) (hq : SheetTurns.threshold ≤ P.q b) :
    CellChart P i b j c e (WindowProducts.factor / 2) := by
  refine ⟨Φ,hr.chart,?_⟩
  intro u v U V A E M L hv hV hm hl ha hw d B hB
  have hc := (SignedPhaseGeometry.marked (P.drop i).main hx).2.2
  have hg := (SignedPhaseGeometry.marked (P.drop b).main he).2.2
  have hs := PhysicalInversion.tower hr.chart hx hi hb.le hj hr.before hv hV hm hl ha d
  have hd : Bornology.IsBounded (A '' domain d) :=
    (hB.bounded.isCompact_closure.image A.continuous).isBounded.subset (image_mono subset_closure)
  have hy := PhysicalSideBounds.supply hc (chosen_chart hg) hr.positive hr.half hv hl hs hd hr.into
  have hn := period_large P hi
  obtain ⟨r,s,t,hp⟩ := PhysicalSideBounds.all_pieces hy (shoulder_pos _) (shoulder_small hn)
  have hshape := hf.shape
  rw [show tip P b b e = ((P.drop b).sectors 0).f e by rw [tip,Nat.sub_self]] at hB
  have hq' : (((P.drop b).angle 0).den:ℝ) = P.q b := by
    rw [P.angle_drop,Nat.add_zero]
    rfl
  rw [hq'] at hshape
  have hh := SheetBoundaryIntegral.estimate hshape hg hq (P.q_one b) hB A.continuous
    hw hn hr.trace hp
  rw [weight_eq P hi.le]
  linarith

end LeanLibrary.MarkedBlockSurgery
