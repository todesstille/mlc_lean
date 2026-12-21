module

public import LeanLibrary.ComplexDynamics.ForwardSatelliteTime.Delay

/-! ForwardSatelliteTime — Aligned. -/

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

theorem calibrated_ray (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) (hM : 0 < M) (r : ℕ) :
    ∃ d j : ℕ, (j:ℝ) < R+m ∧ 2^d * FlightClock.height n D e F (N+r) h = 2^m*h ∧
      (∀ s ∈ disc D,
        let c := plane n (phase e (N+r) s)
        (quadraticMap c)^[d] c =
          (quadraticMap c)^[j] (finalPoint n m M C δ Y G e (N+r) s)) ∧
      ∀ t ∈ interval n h,
        let a := FlightClock.step D e F (N+r) t
        let c := plane n a
        (quadraticMap c)^[d] c = (quadraticMap c)^[m] (goal n v a t) := by
  have hk := Nat.le_add_right N r
  obtain ⟨i,hi⟩ := time_exists g b he hk hM
  have h₀ (t : ℝ) (ht : t ∈ interval n h) :
      let a := FlightClock.step D e F (N+r) t
      let c := plane n a
      ∃ j : ℕ, (j:ℝ) < R+m ∧
        (quadraticMap c)^[j+i] c = (quadraticMap c)^[m] (goal n v a t) ∧
        2^(j+i) * FlightClock.height n D e F (N+r) t = 2^m*t := by
    intro a c
    obtain ⟨hs,j,hj,he'⟩ := at_solution g b he hf hk ht
    have hu := (FlightClock.motion g b he hf hk ht).1
    have hj' : (quadraticMap c)^[j+i] c = (quadraticMap c)^[m] (goal n v a t) := by
      rw [iterate_add_apply,show (quadraticMap c)^[i] c = _ from hi _ hs]
      exact he'
    refine ⟨j,hj,hj',?_⟩
    have ht' : potential c (goal n v a t) = t :=
      upper_height g.angle.1 ((g.free _ hu).trans_le ht.1)
    have h₁ := congrArg (potential c) hj'
    rw [quadratic_height,quadratic_height,ht'] at h₁
    exact h₁
  have hh : h ∈ interval n h := left_mem_Icc.mpr (order n g.ht)
  obtain ⟨j,hj,_,ha⟩ := h₀ h hh
  refine ⟨j+i,j,hj,ha,fun s hs => ?_,?_⟩
  · dsimp only
    rw [iterate_add_apply,hi s hs]
  intro t ht a c
  obtain ⟨k,_,hu,hk'⟩ := h₀ t ht
  have hw : FlightClock.height n D e F (N+r) t * h =
      FlightClock.height n D e F (N+r) h * t := by
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^(r*(n+1)) ≠ 0)
    rw [← mul_assoc,exact_height g b he hf r ht,← mul_assoc,
      mul_right_cancel₀ g.ht.ne' (exact_height g b he hf r hh)]
  have hp := g.ht.trans_le ht.1
  have h₁ : 0 < FlightClock.height n D e F (N+r) t :=
    pos_of_mul_pos_right (hk'.trans_gt (by positivity)) (by positivity)
  have heq : j+i = k+i := by
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    apply mul_right_cancel₀ (mul_pos h₁ g.ht).ne'
    rw [← mul_assoc (2^(k+i):ℝ),hk',hw,← mul_assoc,ha]
    ring
  rw [heq]
  exact hu

end LeanLibrary.ForwardSatelliteTime
