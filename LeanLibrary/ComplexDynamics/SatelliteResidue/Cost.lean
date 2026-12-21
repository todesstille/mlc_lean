module

public import LeanLibrary.ComplexDynamics.SatelliteResidue.Rays

/-! SatelliteResidue — Cost. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteResidue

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

theorem integer_time {c y : ℂ} (h : 0 < parameterHeight c)
    (hf : (quadraticMap c)^[d] c = (quadraticMap c)^[m] y)
    (hg : (quadraticMap c)^[i] ((quadraticMap c)^[M*q] 0) = (quadraticMap c)^[j] y) :
    d+j+1 = i+M*q+m := by
  have hh : (quadraticMap c)^[d+1] 0 = (quadraticMap c)^[m] y := by
    rw [iterate_add_apply,iterate_one,show quadraticMap c 0 = c by simp [quadraticMap],hf]
  rw [← iterate_add_apply] at hg
  have he : (quadraticMap c)^[d+j+1] 0 = (quadraticMap c)^[i+M*q+m] 0 := by
    rw [show d+j+1 = j+(d+1) by omega,iterate_add_apply,hh,add_comm (i+M*q),
      iterate_add_apply _ m (i+M*q),hg,← iterate_add_apply,← iterate_add_apply,add_comm j]
  have hl := congrArg (potential c) he
  rw [quadratic_height,quadratic_height] at hl
  have hp : 0 < potential c 0 := by rw [(critical_height _).1] at h;linarith
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (mul_right_cancel₀ hp.ne' hl)

def room (n l N : ℕ) (C R : ℝ) :=
  N*(C+l+4)+2*R+4 < n

theorem eventual_room (l N : ℕ) (C R : ℝ) : ∀ᶠ n in atTop, room n l N C R :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)

theorem initial_cost (g : Frame n l m M C δ Y G v h ρ K D R)
    (hu : u ∈ ball (-1:ℂ) ρ) (hr : room n l N C R)
    (hη : η ≤ 1) (hp : 0 < parameterHeight (plane n u))
    (hf : (quadraticMap (plane n u))^[d] (plane n u) =
      (quadraticMap (plane n u))^[m] (goal n v u h))
    (hc : crosses G u (input n m M C δ Y u) (output n m C δ Y v u h) N) :
    (M+N)*(n+1)+m < d+η+(n+1) ∧ d+η < (M+N)*(n+1)+m+(n+1) := by
  have hx := g.x _ hu
  have hy := g.y _ hu h (left_mem_Icc.mpr (order n g.ht))
  have ha := ball_subset_ball g.fits hu
  obtain ⟨hl,hh⟩ := g.data.width_bound ha
  have hb : 2+(l:ℝ) ≤ width n C u+1 :=
    by linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨i,j,h₁,h₂,he⟩ := FullTurnLift.lift g.data ha hb (g.data.read hx.1)
    (g.data.read hy.1) hc
  have hi := integer_time (M := M) (q := n+1) hp hf he
  have hi' := congrArg (Nat.cast (R := ℝ)) hi
  push_cast at hi'
  have hg := abs_le.mp ((abs_re_le_norm _).trans hx.2.1)
  have hg' := abs_le.mp ((abs_re_le_norm _).trans hy.2.1)
  have hk : (η:ℝ) ≤ 1 := by exact_mod_cast hη
  have h₃ := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α := ℝ) N)
  have h₄ := mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α := ℝ) N)
  have h₅ := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) l)
  have h₆ := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) g.positive.le
  unfold room at hr
  constructor <;> apply (Nat.cast_lt (α := ℝ)).mp <;> push_cast <;>
    linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) η]

end LeanLibrary.SatelliteResidue
