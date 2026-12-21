module

public import LeanLibrary.ComplexDynamics.SatelliteTimeBound.Compare

/-! SatelliteTimeBound — Result. -/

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

theorem disk (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hn : ∀ u ∈ ball (-1:ℂ) δ, ∀ z : ℂ, 1 < z.re → z.re < 2 →
        potential (plane n u) (row n Y u z) ≤ 2^(n+1))
    (r : ℕ) (hs : s ∈ disc D) :
    2^(r*(n+1))*parameterHeight (plane (n+1) (detune e (N+r) s)) ≤ 2^(3*(n+1)) := by
  let a := phase e (N+r) s
  have ha : a ∈ ball (-1:ℂ) δ :=
    ball_subset_ball g.fits (centered.mpr (b.offset he (Nat.le_add_right N r) hs))
  obtain ⟨hl,hr,_⟩ := (aligned g b he (Nat.le_add_right N r)).2.2 s hs
  have ht := hn _ ha _ hl hr
  have hf : plane n a = plane (n+1) (detune e (N+r) s) := by
    rw [PrimaryRayTails.translate]
    simp [a,phase,phaseOf,add_comm]
  rw [← hf]
  refine (compare g b he r hs).1.trans ?_
  have h₁ : (2:ℝ) ≤ 2^(n+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n+1 by omega)
  calc
    _ ≤ 2^(n+1) * 2^(n+1) * (2:ℝ)^(n+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) ht
        (Polynomial.dynamicalGreen_nonneg (by simp) _) (by positivity)
    _ = _ := by rw [← pow_add,← pow_add];congr 1;omega

open LeanLibrary.PrimaryFlightWindow

/-- Uniform in the relative sizes of the two periods. The loss is
a bounded number of parent returns on each fixed phase disc. -/
theorem translated (A : ℝ) :
    ∃ d : ℕ, ∀ᶠ q : ℕ in atTop, ∀ p ≥ d, ∀ e : ℂ, (e = 1 ∨ e = -1) →
    ∀ z : ℂ, ‖z‖ ≤ A →
      2^(q*p) * parameterHeight (plane q (e/((p:ℂ)-z))) ≤ 2^(q*d) := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hh := frames (zero_lt_one.trans_le h.unit)
  obtain ⟨j,hj,hj',hl⟩ := (hh.and ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max 8 (4*A)))).and (tendsto_natCast_atTop_atTop.eventually
      h.levels))).exists
  obtain ⟨l,m,C,δ,ρ,R,hρ,_,h₀⟩ := hj
  obtain ⟨N,hN⟩ := (starts hl ((le_max_left _ _).trans hj') hρ).exists
  obtain ⟨L,hL⟩ := eventually_atTop.mp (h₀.and uniform)
  refine ⟨N+2*j+3,eventually_atTop.mpr ⟨L+1,?_⟩⟩
  rintro (_|n) hn
  · omega
  obtain ⟨⟨Y,G,hg⟩,hi⟩ := hL n (by omega)
  intro p hp e he z hz
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, p = N+r+2*j := ⟨p-N-2*j,by omega⟩
  have hs : z-2*j ∈ disc (j:ℝ) := by
    rw [disc,mem_closedBall,dist_eq_norm]
    push_cast
    rw [neg_mul,sub_neg_eq_add,sub_add_cancel]
    linarith [(le_max_right _ _).trans hj']
  have hu := disk hg hN he (hi hg.data) r hs
  have ht : detune e (N+r) (z-2*j) = e/(((N+r+2*j:ℕ):ℂ)-z) := by
    unfold detune
    push_cast
    congr 1
    ring
  rw [ht] at hu
  rw [show (n+1)*(N+r+2*j) = (N+2*j)*(n+1)+r*(n+1) by ring,pow_add,mul_assoc,
    show (n+1)*(N+2*j+3) = (N+2*j)*(n+1)+3*(n+1) by ring,pow_add]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end LeanLibrary.SatelliteTimeBound
