module

public import LeanLibrary.ComplexDynamics.SatelliteTimeBound.Calibration

/-! SatelliteTimeBound — Compare. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteTimeBound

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

theorem compare (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (r : ℕ) (hs : s ∈ disc D) :
    let a := phase e (N+r) s
    let T := 2^(r*(n+1)) * parameterHeight (plane n a)
    let H := potential (plane n a) (finalPoint n m M C δ Y G e (N+r) s)
    T ≤ 2 * 2^(n+1) * H ∧ H ≤ 2^((2*N+2+M)*(n+1)) * T := by
  intro a T H
  let F := problem n m M C δ Y G v e
  let w := root D (F (N+r)) h
  let c := plane n (phase e (N+r) w)
  let U := potential c (finalPoint n m M C δ Y G e (N+r) w)
  have ht : h ∈ interval n h := left_mem_Icc.mpr (order n g.ht)
  obtain ⟨hw,hl,hr⟩ := match_height g b he (show F = _ from rfl) (Nat.le_add_right N r)
  have hd : 2^(r*(n+1)) * parameterHeight c = FlightClock.height n D e F N h :=
    mul_right_cancel₀ g.ht.ne' (exact_height g b he (show F = _ from rfl) r ht)
  let A := FlightClock.height n D e F N h
  have ha : T * U = A * H := by
    change 2^(r*(n+1)) * parameterHeight (plane n a) * U = _
    rw [mul_assoc,show parameterHeight (plane n a) * U = parameterHeight c * H from
      proportion g b he (Nat.le_add_right N r) hs hw,← mul_assoc,hd]
  obtain ⟨hb,hc⟩ := anchor_bounds g b he (show F = _ from rfl)
  have hp : 0 ≤ T := mul_nonneg (by positivity)
    (show 0 ≤ parameterHeight (plane n a) from Polynomial.dynamicalGreen_nonneg (by simp) _)
  have hg : 0 ≤ H := Polynomial.dynamicalGreen_nonneg (by simp) _
  constructor
  · apply le_of_mul_le_mul_right _ g.ht
    calc
      T*h ≤ T*(2^(n+1)*U) := mul_le_mul_of_nonneg_left hl hp
      _ = 2^(n+1)*(A*H) := by rw [← ha];ring
      _ ≤ 2^(n+1)*(2*h*H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc.le hg)
        (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ g.ht
  have hb' : h ≤ A * 2^((2*N+1+M)*(n+1)) := (div_le_iff₀ (by positivity)).mp hb
  calc
    H*h ≤ H*(A * 2^((2*N+1+M)*(n+1))) := mul_le_mul_of_nonneg_left hb' hg
    _ = T*U * 2^((2*N+1+M)*(n+1)) := by rw [ha];ring
    _ ≤ T*(2^(n+1)*h) * 2^((2*N+1+M)*(n+1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hp) (by positivity)
    _ = _ := by
      rw [show (2*N+2+M)*(n+1) = (2*N+1+M)*(n+1)+(n+1) by ring,pow_add]
      ring

end LeanLibrary.SatelliteTimeBound
