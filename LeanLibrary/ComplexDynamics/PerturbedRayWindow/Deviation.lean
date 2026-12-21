module

public import LeanLibrary.ComplexDynamics.SatelliteReadback.Result

/-! Uniform angular neighbourhoods for second-level dynamic targets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PerturbedRayWindow

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

open LeanLibrary.ForwardSatelliteTime

open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.PrimaryRayPeriod
open LeanLibrary.UnitFractionOrbit LeanLibrary.RayDescent LeanLibrary.SuccessiveCharts
open LeanLibrary.TunedRayProximity LeanLibrary.PeriodicParameterPair
variable {i j q d η : ℕ} {a : ℝ}

open LeanLibrary.FiniteRayCuts LeanLibrary.CharacteristicGap

open LeanLibrary.SatelliteResidue

open LeanLibrary.PrimaryFlightWindow

open LeanLibrary.SecondPhysicalWindow

open LeanLibrary.SatelliteReadback

open LeanLibrary.BottcherWindow LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.SmallAngularAccess LeanLibrary.CuspChart
variable {T : Set ℂ} {ε θ : ℝ}

/-- The angular Schwarz estimate at any central direction, not
necessarily the positive real direction. -/
theorem off_axis (a θ : ℝ) (c v : ℂ) {b : ℝ} (hb : 0 < b) :
    chart c v b (((b*(a-potential c 0):ℝ):ℂ) - CuspChart.offset (b*θ)) =
      upperRay c (v * direction θ) a := by
  rw [← real_point _ _ hb,chart,chart,BottcherWindow.input,BottcherWindow.input,
    mul_assoc,direction,← Complex.exp_add]
  unfold CuspChart.offset
  have hn := ofReal_ne_zero.mpr hb.ne'
  rw [ofReal_mul b θ]
  congr 3
  field_simp
  ring

theorem deviation (hv : ‖v‖ = 1) {c : ℂ} {a θ : ℝ} (ha : 0 < a) (hh : a ≤ 1)
    (hg : potential c 0 < a/2) (hs : |θ| * (2*Real.pi) < a/2) :
    dist (upperRay c (v * direction θ) a) (upperRay c v a) ≤
      (16 * Real.exp 2 * (2*Real.pi)) * |θ/a| := by
  let z : ℂ := ((1*(a-potential c 0):ℝ):ℂ)
  have hz : z.re = a - potential c 0 := by simp [z]
  have hd {w : ℂ} (hw : w ∈ ball z (a/2)) :
      w ∈ half ∧ potential c 0 + w.re/1 ≤ 2 := by
    have h := abs_re_le_norm (w-z)
    rw [sub_re,hz,← dist_eq_norm] at h
    obtain ⟨hl,hu⟩ := abs_lt.mp (h.trans_lt (mem_ball.mp hw))
    exact ⟨show 0 < w.re by linarith, by linarith⟩
  let f := chart c v 1
  have hf {w : ℂ} (hw : w ∈ ball z (a/2)) : ‖f w‖ ≤ 4 * Real.exp 2 :=
    (growth (c := c) hv one_pos (hd hw).1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hd hw).2) (by norm_num))
  have hm : MapsTo f (ball z (a/2)) (closedBall (f z) (4*Real.exp 2 + 4*Real.exp 2)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact norm_sub_le_of_le (hf hw) (hf (mem_ball_self (half_pos ha)))
  have he : dist (z - CuspChart.offset (1*θ)) z = |θ| * (2*Real.pi) := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,one_mul,SmallAngularAccess.shift_size]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((regular hv one_pos c).differentiableOn.mono (fun _ hw => (hd hw).1)) hm
      (mem_ball.mpr (he.trans_lt hs))
  rw [he] at h
  change dist (chart c v 1 (z - CuspChart.offset (1*θ))) (chart c v 1 z) ≤ _ at h
  unfold z at h
  rw [off_axis _ _ _ _ one_pos,real_point _ _ one_pos] at h
  rw [abs_div,abs_of_pos ha]
  exact h.trans_eq (by ring)

end LeanLibrary.PerturbedRayWindow
