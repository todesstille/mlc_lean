module

public import LeanLibrary.ComplexDynamics.PerturbedRayWindow.Buffer

/-! PerturbedRayWindow — Compact. -/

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

theorem wide_compacts (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∃ S T : Set ℂ, IsCompact S ∧ IsCompact T ∧
      S ⊆ zone K j j ∧ T ⊆ zone K j (-j) ∧ ∃ r > (0:ℝ), ∃ τ > (0:ℝ),
      ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) r, PhysicalFlightMarks.initial n j u ∈ S ∧
        potential (plane n u) 0 < startHeight n j ∧
        ∀ t ∈ interval n (startHeight n j), ∀ θ : ℝ, |θ| ≤ τ*t →
          goal n (label id 1 n * direction θ) u t ∈ T := by
  filter_upwards [both_compacts hK,(tendsto_add_atTop_nat 1).eventually
    (OppositeDepths.exit hK)] with j hj hj'
  obtain ⟨S,T,hS,hT,hs,ht,r,hr,hst⟩ := hj
  obtain ⟨U,_,_,r',hr',hu⟩ := hj'
  obtain ⟨ε,hε,hε'⟩ := hT.exists_cthickening_subset_open (zone_open _ _ _) ht
  obtain ⟨τ,hτ,hτ'⟩ := tolerance hε
  refine ⟨S,cthickening ε T,hS,hT.cthickening,hs,hε',min r r',lt_min hr hr',τ,hτ,?_⟩
  filter_upwards [hst,hu,eventually_gt_atTop 0] with n hn hn' hn₀ u hu'
  obtain ⟨ha,hb⟩ := hn _ (ball_subset_ball (min_le_left _ _) hu')
  have hc := hn' _ (ball_subset_ball (min_le_right _ _) hu')
  refine ⟨ha,(endpoints hb (left_mem_Icc.mpr
    (PhysicalFlightMarks.order n (height_pos n j)))).1,?_⟩
  intro t ht θ hθ
  have hp := (height_pos n j).trans_le ht.1
  obtain ⟨hf,h₁⟩ := buffer hc ht
  obtain ⟨h₂,h₃⟩ := hτ' t hp θ hθ
  have hd := (deviation (first_period hn₀).1 hp h₁ hf h₂).trans h₃
  exact mem_cthickening_of_dist_le _ _ _ _ (endpoints hb ht).2 hd

end LeanLibrary.PerturbedRayWindow
