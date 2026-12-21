module

public import LeanLibrary.ComplexDynamics.ForwardSatelliteTime.Aligned

/-! ForwardSatelliteTime — Result. -/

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

/-- The full window, including its two ends, is read after exactly
d + r q physical iterations. Off the ray the same time works on the
entire disc with a delay strictly less than R+m. -/
theorem exact (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) (hM : 0 < M) :
    ∃ d : ℕ, d ≤ m+(2*N+1+M)*(n+1) ∧
      2^d * FlightClock.height n D e F N h = 2^m*h ∧
      ∀ r : ℕ, ∃ j : ℕ, (j:ℝ) < R+m ∧
        (∀ s ∈ disc D,
          let c := plane n (phase e (N+r) s)
          (quadraticMap c)^[d+r*(n+1)] c =
            (quadraticMap c)^[j] (finalPoint n m M C δ Y G e (N+r) s)) ∧
        ∀ t ∈ interval n h,
          let a := FlightClock.step D e F (N+r) t
          let c := plane n a
          (quadraticMap c)^[d+r*(n+1)] c = (quadraticMap c)^[m] (goal n v a t) := by
  obtain ⟨d,_,_,hd,_⟩ := calibrated_ray g b he hf hM 0
  rw [Nat.add_zero] at hd
  have hh := g.ht
  have hx := (div_le_iff₀ (by positivity)).mp (anchor_bounds g b he hf).1
  have ha : 0 < FlightClock.height n D e F N h := pos_of_mul_pos_left (hh.trans_le hx)
    (by positivity)
  refine ⟨d,?_,hd,?_⟩
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    apply le_of_mul_le_mul_right _ ha
    rw [hd,pow_add,mul_assoc,mul_comm (2^((2*N+1+M)*(n+1)):ℝ)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  intro r
  obtain ⟨p,j,hj,hp,hp',ht⟩ := calibrated_ray g b he hf hM r
  have heq : d+r*(n+1) = p := by
    have hu := mul_right_cancel₀ hh.ne' (exact_height g b he hf r (left_mem_Icc.mpr
      (order n g.ht)))
    have hh' := pos_of_mul_pos_right (hu.trans_gt ha) (by positivity)
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    apply mul_right_cancel₀ hh'.ne'
    dsimp only
    rw [pow_add,mul_assoc,hu,hd,hp]
  rw [heq]
  exact ⟨j,hj,hp',ht⟩

end LeanLibrary.ForwardSatelliteTime
