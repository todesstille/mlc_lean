module

public import LeanLibrary.ComplexDynamics.FlightClock.Tracks

/-! FlightClock — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightClock

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.UnitFractionOrbit LeanLibrary.PrimaryFlightWindow

/-- At every sufficiently large period the initial height may depend
on the chosen edge. Its logarithmic cost, measured in whole periods,
and the error in the reciprocal variable are uniformly bounded. -/
theorem primary :
    ∃ j N : ℕ, 8 ≤ j ∧ 0 < N ∧ ∀ᶠ q : ℕ in atTop,
      ∀ b ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
      ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∃ A : ℝ,
        ((2:ℝ)^(q*(2*j+2*N+4)))⁻¹ ≤ A ∧ A ≤ 1 ∧ Tracks q N j (direction b) e A := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hh := frames (zero_lt_one.trans_le h.unit)
  obtain ⟨j,hj,hj',hl⟩ := (hh.and ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8:ℝ))).and (tendsto_natCast_atTop_atTop.eventually h.levels))).exists
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',h₀⟩ := hj
  obtain ⟨N,hN⟩ := (starts hl hj' hρ).exists
  refine ⟨j,N,by exact_mod_cast hj',hN.pos,?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (h₀.and ((OuterBridge.physical 2).and (eventually_gt_atTop 0)))
  refine eventually_atTop.mpr ⟨L+1,?_⟩
  rintro (_|n) hn
  · omega
  obtain ⟨⟨Y,G,hg⟩,hi,hn'⟩ := hL n (by omega)
  intro b hb
  have hs : ball (-1:ℂ) ρ ⊆ closedBall (0:ℂ) 2 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have ha := dist_triangle z (-1) 0
    rw [dist_zero_right,dist_zero_right,norm_neg,norm_one] at ha
    linarith [mem_ball.mp hz]
  obtain ⟨e,he,A,hA,hA',ha⟩ := tracks_pair hg hN hn' (PrimaryRayTails.formal hn')
    (hi.1.mono hs) _ (PrimaryRayTails.belongs hn' hb)
  rw [PrimaryRayTails.height_eq] at hA
  refine ⟨e,he,A,hA,hA'.le.trans ?_,ha⟩
  rw [startHeight,TransitWindow.factor,← div_eq_mul_inv,div_le_one (by positivity)]
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 1 ≤ (n+1)*(j+3) from Nat.one_le_iff_ne_zero.mpr (by positivity))

end LeanLibrary.FlightClock
