module

public import LeanLibrary.ComplexDynamics.SatelliteTimeBound.Result

/-! Physical forward time at the terminal lifted mark. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ForwardSatelliteTime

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

theorem unique (hx : 1 ≤ x.re) (hx' : x.re ≤ 2) (hy : 1 < y.re) (hy' : y.re < 2)
    (he : turn x = turn y) : x = y := by
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  change kappa*x = kappa*y + (j:ℂ)*kappa at hj
  rw [mul_comm (j:ℂ),← mul_add] at hj
  have ha := mul_left_cancel₀ kappa_size.2.2 hj
  have hr := congrArg Complex.re ha
  rw [Complex.add_re,Complex.intCast_re] at hr
  have h₁ : (-1:ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have h₂ : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  simpa [show j = 0 by omega] using ha

variable (d : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ)
include d hu

theorem single (hx : Reading n l C Y u x z)
    (hr : turn z ∈ ball (0:ℂ) (3/2)) :
    ∃ w : ℂ, 1 ≤ w.re ∧ w.re ≤ 2 ∧ horn G u (turn z) = turn w ∧
      ∃ j : ℕ, (quadraticMap (plane n u))^[j] x = row n Y u w := by
  obtain ⟨i,h₁,h₂,he⟩ := hx
  obtain ⟨w,j,hw,hw',_,_,hh,hf⟩ := flight (d.panel hu) h₁ h₂
    (by rw [turn_shift,multiplier_eq];exact d.domain hu hr)
  rw [turn_shift,multiplier_eq] at hh
  refine ⟨w,hw,hw',hh,j+i,?_⟩
  rw [iterate_add_apply,plane,he]
  exact hf

/-- At each step the old sheet is replaced by a representative in
the closed unit strip. The last representative is uniquely prescribed
if the target lies in the open strip. -/
theorem through (hb : 2+(l:ℝ) ≤ width n C u+1)
    (hx : Reading n l C Y u x z) (hp : 0 < k)
    (hh : ∀ i < k, (horn G u)^[i] (turn z) ∈ ball (0:ℂ) (3/2)) :
    ∃ w : ℂ, 1 ≤ w.re ∧ w.re ≤ 2 ∧ (horn G u)^[k] (turn z) = turn w ∧
      ∃ j : ℕ, (quadraticMap (plane n u))^[j] x = row n Y u w := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact single d hu hx (hh 0 one_pos)
    obtain ⟨b,hb₁,hb₂,he,i,hi⟩ := ih (by omega) (fun j hj => hh _ (by omega))
    have hr : Reading n l C Y u (row n Y u b) b := by
      refine ⟨0,by simpa using hb₁,?_,by simp [row]⟩
      simp only [Nat.cast_zero,add_zero]
      linarith
    obtain ⟨a,ha,ha',hf,j,hj⟩ := single d hu hr (by rw [← he]; exact hh _ (by omega))
    exact ⟨a,ha,ha',by rw [iterate_succ_apply',he,hf],j+i,by rw [iterate_add_apply,hi,hj]⟩

end LeanLibrary.ForwardSatelliteTime
