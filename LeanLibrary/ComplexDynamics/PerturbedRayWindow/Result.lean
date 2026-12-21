module

public import LeanLibrary.ComplexDynamics.PerturbedRayWindow.Compact

/-! PerturbedRayWindow — Result. -/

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

def Wide (n l m : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (h ρ K D τ : ℝ) :=
  ∀ t ∈ interval n h, ∀ θ : ℝ, |θ| ≤ τ*t →
    Allowed n l m C δ Y G ρ K D (label id 1 n * direction θ) t

/-- The angular aperture is chosen before the first period and the
length of the second flight. The original periodic frame and all
perturbed single readings use exactly the same data. -/
theorem wide_frames (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∃ l m C δ ρ R, 0 < ρ ∧ ρ ≤ 1/4 ∧ ∃ τ > (0:ℝ),
      ∀ᶠ n in atTop, ∃ Y G, Frame n l m j C δ Y G
        (label id 1 n) (startHeight n j) ρ K j R ∧
          Wide n l m C δ Y G (startHeight n j) ρ K j τ := by
  obtain ⟨δ,hδ,C,hC,h⟩ := RootPetal.data
  obtain ⟨l,hl⟩ := h.exists
  have hh : ∀ n : ℕ, ∃ Y G, (∃ Y G, Data n l C δ Y G) → Data n l C δ Y G := by
    intro n
    by_cases hn : ∃ Y G, Data n l C δ Y G
    · obtain ⟨Y,G,hg⟩ := hn
      exact ⟨Y,G,fun _ => hg⟩
    exact ⟨0,0,fun h => (hn h).elim⟩
  choose P Q hp using hh
  have hd : ∀ᶠ n in atTop, Data n l C δ (P n) (Q n) := hl.mono hp
  have hs := hd.exists.choose_spec.size
  filter_upwards [wide_compacts hK,eventually_gt_atTop 0] with j hj hj'
  obtain ⟨S,T,hS,hT,hs',ht',r,hr,τ,hτ,hst⟩ := hj
  obtain ⟨m,R,hR,r',hr',hδ',h₂⟩ := readings hK (Nat.cast_pos.mpr hj') hS hT hs' ht' hC hδ hd
  refine ⟨l,m,C,δ,min r r',R,lt_min hr hr',(min_le_right _ _).trans (hδ'.trans hs),τ,hτ,?_⟩
  filter_upwards [hd,hst,h₂,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C+2*R+m+l+10))]
    with n hn hv hw hn' hn''
  have ha {u : ℂ} (hu : u ∈ ball (-1:ℂ) (min r r')) :=
    hv u (ball_subset_ball (min_le_left _ _) hu)
  have hy {u : ℂ} (hu : u ∈ ball (-1:ℂ) (min r r')) {t : ℝ}
      (ht : t ∈ interval n (startHeight n j)) {θ : ℝ} (hθ : |θ| ≤ τ*t) :=
    (hw u (ball_subset_ball (min_le_right _ _) hu)).2 _ ((ha hu).2.2 _ ht _ hθ)
  refine ⟨P n,Q n,⟨hn,hC,lt_min hr hr',(min_le_right _ _).trans hδ',hn'',hR,
    first_period hn',height_pos _ _,fun _ hu => (ha hu).2.1,?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨h₁,h₂,_,h₃⟩ := (hw u (ball_subset_ball (min_le_right _ _) hu)).1 _ (ha hu).1
    exact ⟨h₁,h₂,h₃⟩
  · intro u hu t ht
    have hp := (height_pos n j).trans_le ht.1
    have hh := hy hu ht (θ := 0) (by rw [abs_zero];positivity)
    rw [show direction 0 = 1 by simp [direction],mul_one] at hh
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
    rw [sub_neg_eq_add] at h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro t ht θ hθ u hu
  obtain ⟨h₁,_,_,h₄⟩ := hy hu ht hθ
  rw [sub_neg_eq_add] at h₄
  exact ⟨h₁,h₄⟩

end LeanLibrary.PerturbedRayWindow
