module

public import LeanLibrary.ComplexDynamics.LiftSeam.Ends

/-! One choice of the constants works for the entire near-parabolic class. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftSeam

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointFactor
open LeanLibrary.FixedPointSplitting
variable {r δ : ℝ}

structure Setup (h : ℂ → ℂ) (a : ℂ) (D ε : ℝ) : Prop where
  input : Input h a
  lift : IsLift h a (theta a D)
  valid : theta a D ⊆ liftDomain h a
  uniform : uniformError (liftMap h a) a D ε
  ends : ∀ w ∈ theta a D, EndEstimates h a w endBound

theorem Setup.distinct (hs : Setup h a D ε) : fixedPt h a ≠ 0 := by
  intro he
  have hn := hs.input.lower
  rw [he,norm_zero,mul_zero] at hn
  exact (norm_pos_iff.mpr hs.input.nonzero).not_ge hn

theorem setup_of_radius (hi : Input h a) (hd : 0 < δ) (hr : δ ≤ radius/8)
    (hc : endBound * δ ≤ 1/4) (he : endBound * δ ≤ ε/32) (hu : ‖a‖ ≤ δ/240) :
    Setup h a (exclusion δ) ε := by
  have hp := fun w hw => projection_small hi.nonzero hd hu hi.upper (w := w) hw
  obtain ⟨hl,ht⟩ := uniform_lift hi hd hr hc hu
  refine ⟨hi,hl,theta_domain (by linarith) hp,⟨hl.analytic,?_⟩,fun _ hw => (ht _ hw).1⟩
  intro w hw
  exact (ht w hw).1.top.trans
    ((mul_le_mul_of_nonneg_left (hp w hw).2.le end_constants.2.2.le).trans he)

theorem setup_uniform (he : 0 < ε) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) r, a ≠ 0 →
      Setup h a D ε := by
  obtain ⟨r,hr⟩ := angle_radius
  have hp := end_constants.2.2
  let δ := min (radius/8) (min ((1/4)/endBound) ((ε/32)/endBound))
  have hd : 0 < δ := by unfold δ radius; positivity
  have hc : endBound * δ ≤ 1/4 := by
    rw [mul_comm,← le_div_iff₀ hp]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have he' : endBound * δ ≤ ε/32 := by
    rw [mul_comm,← le_div_iff₀ hp]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min r (δ/240),exclusion δ,lt_min hr.pos (by positivity),
    div_pos (by norm_num) hd,?_⟩
  intro f hf b hb hn
  obtain ⟨hl,hu⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hb)
  exact setup_of_radius (from_angles hr hf (mem_ball_zero_iff.mpr hl) hn)
    hd (min_le_left _ _) hc he' hu.le

structure Window (D r R ε ρ : ℝ) : Prop where
  size : 0 < D
  radius : 0 < r
  offset : 4*(D+2) ≤ R
  step : 0 < ε
  budget : cost*ε ≤ ρ
  slope : ρ ≤ 1/32
  provides : ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) r, a ≠ 0 → Setup h a D ε
  space : ∀ a ∈ ball (0:ℂ) r, sector a → 2*R ≤ |a⁻¹.re|

theorem uniform_window (hp : 0 < ρ) (hr : ρ ≤ 1/32) :
    ∃ D r R ε : ℝ, Window D r R ε ρ := by
  have he := div_pos hp cost_pos
  obtain ⟨r,D,hr',hd,hs⟩ := setup_uniform he
  let R := 4*(D+2)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨D,min r (1/(4*R)),R,ρ/cost,hd,lt_min hr' (by positivity),le_rfl,he,
    (mul_div_cancel₀ _ cost_pos.ne').le,hr,?_,?_⟩
  · intro f hf a ha hn
    exact hs f hf a (ball_subset_ball (min_le_left _ _) ha) hn
  · intro a ha hi
    exact hi.spacing hR (lt_min_iff.mp (mem_ball_zero_iff.mp ha)).2.le

end LeanLibrary.LiftSeam
