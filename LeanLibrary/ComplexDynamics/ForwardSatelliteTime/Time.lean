module

public import LeanLibrary.ComplexDynamics.ForwardSatelliteTime.Common

/-! ForwardSatelliteTime — Time. -/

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

theorem calibrated_time (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (r : ℕ) (hM : 0 < M) :
    ∃ i : ℕ, r*(n+1) ≤ i+(n+1)+1 ∧ i ≤ (r+2*N+2+M)*(n+1) ∧
      ∀ s ∈ disc D,
      let c := plane n (phase e (N+r) s)
      (quadraticMap c)^[i] c = finalPoint n m M C δ Y G e (N+r) s := by
  obtain ⟨i,hi⟩ := time_exists g b he (Nat.le_add_right N r) hM
  let F := problem n m M C δ Y G v e
  let w := root D (F (N+r)) h
  let c := plane n (phase e (N+r) w)
  let y := finalPoint n m M C δ Y G e (N+r) w
  have ht : h ∈ interval n h := left_mem_Icc.mpr (order n g.ht)
  obtain ⟨hw,_,_⟩ := match_height g b he (show F = _ from rfl) (Nat.le_add_right N r)
  have hc : 0 < parameterHeight c := by
    have hh := anchor_bounds g b he (show F = _ from rfl)
    have hd : 2^(r*(n+1)) * parameterHeight c = FlightClock.height n D e F N h :=
      mul_right_cancel₀ g.ht.ne' (exact_height g b he (show F = _ from rfl) r ht)
    exact pos_of_mul_pos_right (hd.trans_gt ((div_pos g.ht (by positivity)).trans_le hh.1))
      (by positivity)
  have hx : potential c y = 2^i * parameterHeight c := by
    rw [show y = (quadraticMap c)^[i] c from (hi w hw).symm,quadratic_height]
    rfl
  have ha := SatelliteTimeBound.compare g b he r hw
  change 2^(r*(n+1)) * parameterHeight c ≤ 2*2^(n+1)*potential c y ∧
    potential c y ≤ 2^((2*N+2+M)*(n+1)) * (2^(r*(n+1))*parameterHeight c) at ha
  rw [hx] at ha
  refine ⟨i,?_,?_,hi⟩
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    apply le_of_mul_le_mul_right _ hc
    rw [pow_succ,pow_add]
    linarith [ha.1]
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  apply le_of_mul_le_mul_right _ hc
  rw [show (r+2*N+2+M)*(n+1) = (2*N+2+M)*(n+1)+r*(n+1) by ring,pow_add]
  rw [mul_assoc]
  exact ha.2

end LeanLibrary.ForwardSatelliteTime
