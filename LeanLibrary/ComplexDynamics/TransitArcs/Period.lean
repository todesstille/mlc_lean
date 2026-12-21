module

public import LeanLibrary.ComplexDynamics.PhaseTargets.Result

/-! Arcs through centers of exact period and critical landings on the fixed point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitArcs

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

/-- The passage excludes early returns even when the time offset
from N is allowed to range over a prescribed compact disk. -/
theorem no_short_return (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B → ∀ f ∈ baseClass,
    ∀ p : ℕ, 0 < p → 2*p ≤ N+1 →
    ¬ IsPeriodicPt (twist f (turn (angle N t))) p criticalValue := by
  obtain ⟨D₀,r₀,R₀,η,D,R,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  obtain ⟨J,d,hd,_,hm⟩ := mark_uniform q
  obtain ⟨k,hk⟩ := exists_nat_gt (B+1+reserve R D)
  filter_upwards [angle_small B hd,eventually_ge_atTop (2*(J+k)+2),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B))] with N hN hn hB
  intro t ht f hf p hp hl hr
  let a := angle N t
  have ha := (hN t (mem_closedBall_zero_iff.mpr ht)).1
  have hh : |t.im| < (N:ℝ)-t.re := by linarith [abs_im_le_norm t,re_le_norm t]
  have hne : a ≠ 0 := by
    apply inv_ne_zero
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [sub_re,natCast_re];linarith [abs_nonneg t.im]
  have hs : |a.im| ≤ a.re := by
    rw [show a = ((N:ℂ)-t)⁻¹ from rfl,inv_im,inv_re,abs_div,abs_neg,
      abs_of_nonneg (normSq_nonneg _),sub_im,natCast_im,zero_sub,abs_neg,sub_re,natCast_re]
    exact div_le_div_of_nonneg_right hh.le (normSq_nonneg _)
  obtain ⟨_,_,hY⟩ := hm f hf a ha hne hs
  have hx : ((J+p:ℕ):ℝ)+1+reserve R D ≤ a⁻¹.re := by
    have hh' : ((J+p:ℕ):ℝ)+k ≤ N := by exact_mod_cast (show J+p+k ≤ N by omega)
    rw [show a⁻¹ = (N:ℂ)-t from inv_inv _,sub_re,natCast_re]
    linarith [re_le_norm t]
  obtain ⟨l,_,w,hw⟩ := hY (max (2*J) (J+p)) (le_max_left ..) (by
    rcases max_choice (2*J) (J+p) with e|e <;> rw [e]
    · have h₀ : ((2*J:ℕ):ℝ)+k ≤ N := by exact_mod_cast (show 2*J+k ≤ N by omega)
      rw [show a⁻¹ = (N:ℂ)-t from inv_inv _,sub_re,natCast_re]
      linarith [re_le_norm t]
    · exact hx)
  have he := long_sample l hw (le_max_right (2*J) (J+p))
  have hv : orbit f a (J+p) = orbit f a J := by
    unfold orbit CriticalOrbit.post
    rw [iterate_add_apply,show (twist f (turn a))^[p] criticalValue = criticalValue from hr]
  have hz : w+(p:ℂ) ∈ wide (max (2*J) (J+p)) :=
    OrbitComparison.inside hw (by simp) (by
      rw [natCast_re,← Nat.cast_add]
      linarith [Nat.cast_le (α := ℝ) |>.mpr (le_max_right (2*J) (J+p))])
  have he' := l.univalent hz hw.inside (he.trans (hv.trans hw.value.symm))
  exact (by exact_mod_cast (Nat.ne_of_gt hp) : (p:ℂ) ≠ 0) (add_left_cancel (he'.trans (add_zero _).symm))

end LeanLibrary.TransitArcs
