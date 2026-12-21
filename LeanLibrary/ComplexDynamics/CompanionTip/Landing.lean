module

public import LeanLibrary.ComplexDynamics.CompanionTip.Motion

/-! CompanionTip — Landing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompanionTip

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

theorem Sheet.local_scale (hB : 0 < B) (hr : 0 < r) (hu : r ≤ ‖u‖)
    (hs : closedBall u (2*r) ⊆ interior K) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {P}, Sheet n B K P →
      ∀ w ∈ closedBall u r,
        c * dist w u ≤ (n:ℝ)^3 * dist (OuterBridge.plane n (P w)) (OuterBridge.plane n (P u)) ∧
        (n:ℝ)^3 * dist (OuterBridge.plane n (P w)) (OuterBridge.plane n (P u)) ≤ C * dist w u := by
  obtain ⟨A,hA,h⟩ := TransitBounds.distortion B
  refine ⟨r/A,by positivity,42*(B/r),by positivity,?_⟩
  filter_upwards [h,MeridianArc.scale B] with n hn hm
  intro P hp w hw
  have hi : closedBall u r ⊆ K :=
    (closedBall_subset_closedBall (by linarith)).trans (hs.trans interior_subset)
  have he : u ∈ closedBall u r := mem_closedBall_self hr.le
  have hw' := hp.small _ (hi hw)
  have hu' := hp.small _ (hi he)
  have hb := hm _ _ hw' hu'
  constructor
  · have hh := hn.2 _ (mem_closedBall_zero_iff.mpr hw') _ (mem_closedBall_zero_iff.mpr hu')
    rw [hp.hits _ (hi hw),hp.hits _ (hi he),dist_eq_norm,sq_sub_sq,norm_mul,← dist_eq_norm w u] at hh
    have hl : r ≤ ‖w+u‖ := by
      have hv := norm_sub_le (w+u) (w-u)
      rw [show (w+u)-(w-u) = (2:ℂ)*u by ring,norm_mul,norm_ofNat,← dist_eq_norm] at hv
      linarith [mem_closedBall.mp hw]
    rw [div_mul_eq_mul_div,div_le_iff₀ hA]
    have h' := (mul_le_mul_of_nonneg_right hl (dist_nonneg (x := w) (y := u))).trans hh
    rw [mul_comm _ A]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [hb.1,dist_nonneg (x := P w) (y := P u)]) hA.le)
  · rw [mul_assoc (42:ℝ)]
    exact hb.2.trans (mul_le_mul_of_nonneg_left (hp.slope hr hs hw he) (by norm_num))

/-- The other fixed point is first reached at the same time. -/
def Companion (a : ℂ) (N : ℕ) :=
  param a ∈ mandelbrotSet ∧ IsFixedPt (quadraticMap (param a)) (1-turn a/2) ∧
  (quadraticMap (param a))^[N+1] 0 = -(1-turn a/2) ∧
  (quadraticMap (param a))^[N+2] 0 = 1-turn a/2 ∧
  ∀ k ≤ N+1, (quadraticMap (param a))^[k] 0 ≠ 1-turn a/2

theorem companion_landing (ha : turn a ≠ 2)
    (he : turn a * orbit Qzero a n = (turn (-a/2)*axis tipMark)^2) :
    Companion a n := by
  let c := param a
  let y := 1-turn a/2
  have hf : IsFixedPt (quadraticMap c) y := by
    change quadraticMap c y = y
    unfold c y quadraticMap param cardioidParam;ring
  have hh : (quadraticMap c)^[n+1] 0 = -y := by
    rw [show (quadraticMap c)^[n+1] 0 = _ from affine_hit he,mul_pow,marks_sq.2.1]
    unfold y;linear_combination -(squared_turn a)
  have hh' : (quadraticMap c)^[n+2] 0 = y := by
    rw [iterate_succ_apply',hh,quadraticMap,neg_sq]
    exact hf
  have hm : c ∈ mandelbrotSet := by
    apply mem_mandelbrotSet_iff.mpr
    apply (filled_iter_iff c 0 (n+2)).mp
    rw [hh']
    exact Tuning.cycle_filled (n := 1) (by decide) hf
  refine ⟨hm,hf,hh,hh',?_⟩
  intro k hk hk'
  have hg : (quadraticMap c)^[n+1] 0 = y := by
    rw [← Nat.sub_add_cancel hk,iterate_add_apply,show (quadraticMap c)^[k] 0 = y from hk']
    exact hf.iterate _
  have hn : y = 0 := by linear_combination (hg.symm.trans hh) / 2
  exact ha (by unfold y at hn;linear_combination -2 * hn)

end LeanLibrary.CompanionTip
