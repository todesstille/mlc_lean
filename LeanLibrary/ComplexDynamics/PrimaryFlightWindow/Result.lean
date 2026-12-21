module

public import LeanLibrary.ComplexDynamics.PrimaryFlightWindow.Readings

/-! PrimaryFlightWindow — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryFlightWindow

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal

open LeanLibrary.PathLimits LeanLibrary.PeriodicAnchor LeanLibrary.RepellingAccess
open LeanLibrary.FirstAccess

open LeanLibrary.PhysicalFlightMarks LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.RayExceptions LeanLibrary.UnitFractionOrbit LeanLibrary.SuccessiveCharts
open LeanLibrary.ParameterRays
variable {S T : Set ℂ} {i j : ℕ} {R : ℝ}

theorem frames (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∃ l m C δ ρ R, 0 < ρ ∧ ρ ≤ 1/4 ∧
      ∀ᶠ n in atTop, ∃ Y G, Frame n l m j C δ Y G
        (label id 1 n) (startHeight n j) ρ K j R := by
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
  filter_upwards [both_compacts hK,eventually_gt_atTop 0] with j hj hj'
  obtain ⟨S,T,hS,hT,hs',ht',r,hr,hst⟩ := hj
  obtain ⟨m,R,hR,r',hr',hδ',h₂⟩ := readings hK (Nat.cast_pos.mpr hj') hS hT hs' ht' hC hδ hd
  refine ⟨l,m,C,δ,min r r',R,lt_min hr hr',(min_le_right _ _).trans (hδ'.trans hs),?_⟩
  filter_upwards [hd,hst,h₂,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C+2*R+m+l+10))]
    with n hn hv hw hn' hn''
  refine ⟨P n,Q n,hn,hC,lt_min hr hr',(min_le_right _ _).trans hδ',hn'',hR,
    first_period hn',height_pos _ _,?_,?_,?_⟩
  · intro u hu
    exact (endpoints (hv _ (ball_subset_ball (min_le_left _ _) hu)).2
      (left_mem_Icc.mpr (PhysicalFlightMarks.order n (height_pos n j)))).1
  · intro u hu
    obtain ⟨h₁,h₂,_,h₃⟩ := (hw u (ball_subset_ball (min_le_right _ _) hu)).1 _
      (hv u (ball_subset_ball (min_le_left _ _) hu)).1
    exact ⟨h₁,h₂,h₃⟩
  intro u hu t ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (hw u (ball_subset_ball (min_le_right _ _) hu)).2 _
    (endpoints (hv _ (ball_subset_ball (min_le_left _ _) hu)).2 ht).2
  rw [sub_neg_eq_add] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end LeanLibrary.PrimaryFlightWindow
