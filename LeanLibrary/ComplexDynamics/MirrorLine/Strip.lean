module

public import LeanLibrary.ComplexDynamics.MirrorLine.Moving

/-! MirrorLine — Strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MirrorLine

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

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

theorem central_strip (B : ℝ) :
    ∃ δ > 0, ∃ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, |t.re| ≤ B →
      |t.im + Real.pi| ≤ δ → ∃ j ≤ J,
      2 < ‖(quadraticMap (param (angle n t)))^[j+(n+1)] 0‖ := by
  by_contra hn
  have hh (k : ℕ) : ∃ n ≥ k, ∃ t : ℂ, |t.re| ≤ B ∧
      |t.im + Real.pi| ≤ 1/((k:ℝ)+1) ∧ ∀ j ≤ k,
      ‖(quadraticMap (param (angle n t)))^[j+(n+1)] 0‖ ≤ 2 := by
    by_contra! h
    exact hn ⟨1/((k:ℝ)+1),by positivity,k,eventually_atTop.mpr ⟨k,h⟩⟩
  choose d hd U hu h₁ h₂ using hh
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hb (n : ℕ) : U n ∈ closedBall (0:ℂ) (B+Real.pi+1) := by
    apply mem_closedBall_zero_iff.mpr
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    have h₃ : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α := ℝ) n]
    have h₄ : |(U n).im| ≤ Real.pi+1 := by
      obtain ⟨ha,hb⟩ := abs_le.mp (h₁ n)
      exact abs_le.mpr ⟨by linarith,by linarith [Real.pi_pos]⟩
    linarith [hu n]
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) (B+Real.pi+1)).ultrafilter_le_nhds (L.map U)
    (by rw [Ultrafilter.coe_map,le_principal_iff,mem_map];exact Eventually.of_forall hb)
  have ht : Tendsto U (L : Filter ℕ) (𝓝 z) := by rw [Ultrafilter.coe_map] at hz;exact hz
  have h₀ : Tendsto (fun n => (U n).im) atTop (𝓝 (-Real.pi)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    simpa only [Real.norm_eq_abs,sub_neg_eq_add] using h₁ n
  have he := tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht)
    (h₀.mono_left hl)
  have hD : Tendsto d (L : Filter ℕ) atTop :=
    (tendsto_atTop_mono hd tendsto_id).mono_left hl
  obtain ⟨j,hj⟩ := moving_escape hD ht he
  obtain ⟨k,hk,hk'⟩ := (hj.and ((eventually_ge_atTop j).filter_mono hl)).exists
  exact not_lt.mpr (h₂ k j hk') hk

theorem strip_avoids (B : ℝ) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, |t.re| ≤ B →
      |t.im + Real.pi| ≤ δ → param (angle n t) ∉ mandelbrotSet := by
  obtain ⟨δ,hδ,_,h⟩ := central_strip B
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with n hn
  intro t ht hb hm
  obtain ⟨j,_,hj⟩ := hn t ht hb
  have hu := stays hm n j
  rw [iterate_add_apply,iterate_succ_apply,show quadraticMap (param (angle n t)) 0 =
    param (angle n t) by simp [quadraticMap],← start_shot] at hj
  exact not_lt.mpr hu hj

end LeanLibrary.MirrorLine
