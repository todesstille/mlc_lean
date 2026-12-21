module

public import LeanLibrary.ComplexDynamics.MirrorLine.Positive

/-! MirrorLine — Moving. -/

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

variable {d : ℕ → ℕ}

theorem moving_angle (hd : Tendsto d (L : Filter ℕ) atTop)
    (hu : Tendsto U (L : Filter ℕ) (𝓝 z)) :
    Tendsto (fun n => angle (d n) (U n)) (L : Filter ℕ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [hd.eventually (PhaseTargets.angle_small (‖z‖+1) hr),
    hu.norm.eventually (gt_mem_nhds (lt_add_one _))] with n hn hh
  exact (hn _ (mem_closedBall_zero_iff.mpr hh.le)).1

theorem moving_orbit (hd : Tendsto d (L : Filter ℕ) atTop)
    (hu : Tendsto U (L : Filter ℕ) (𝓝 z)) (j : ℕ) :
    Tendsto (fun n => (quadraticMap (param (angle (d n) (U n))))^[j+(d n+1)] 0)
      (L : Filter ℕ) (𝓝 ((quadraticMap (param 0))^[j] (target (clock (L.map d) 0 z)))) := by
  have ha := moving_angle hd hu
  induction j with
  | zero =>
    have hh : clock (L.map d) 0 z = profile L d z := by
      simp only [clock,Nat.cast_zero,sub_zero,Nat.sub_zero,profile,limUnder,Ultrafilter.coe_map,
        Filter.map_map,Function.comp_def]
    simp only [hh,zero_add,iterate_zero_apply]
    have ht := turn_jet.2.2.continuousAt.tendsto.comp ha
    have hp := (profile_uniform hd).tendsto_comp (profile_entire hd).continuous.continuousAt hu
    have h := ht.mul (tendsto_const_nhds (x := (1:ℂ)/2) |>.add (hp.const_mul (27/16)))
    rw [turn_jet.2.1,one_mul] at h
    exact h.congr (fun n => (orbit_picture (d n) _).symm)
  | succ j ih =>
    have hc : Continuous param := by unfold param CardioidPortrait.cardioidParam turn;fun_prop
    simp only [Nat.succ_add,iterate_succ_apply']
    exact (ih.pow 2).add (hc.continuousAt.tendsto.comp ha)

/-- For phases approaching the mirror line along any ultrafilter,
a fixed number of further iterates witnesses escape. -/
theorem moving_escape (hd : Tendsto d (L : Filter ℕ) atTop)
    (hu : Tendsto U (L : Filter ℕ) (𝓝 z)) (hz : z.im = -Real.pi) :
    ∃ j : ℕ, ∀ᶠ n in (L : Filter ℕ),
      2 < ‖(quadraticMap (param (angle (d n) (U n))))^[j+(d n+1)] 0‖ := by
  have hl : (L.map d : Filter ℕ) ≤ atTop := by rw [Ultrafilter.coe_map];exact hd
  obtain ⟨j,hj⟩ := escapes_line hl hz
  exact ⟨j,(moving_orbit hd hu j).norm.eventually (lt_mem_nhds hj)⟩

end LeanLibrary.MirrorLine
