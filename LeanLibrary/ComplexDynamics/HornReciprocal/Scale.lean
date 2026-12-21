module

public import LeanLibrary.ComplexDynamics.HornReciprocal.Limit

/-! HornReciprocal — Scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornReciprocal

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
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

def scale (G : ℂ → ℂ → ℂ) (u : ℂ) := coeff (restriction (G u)) * criticalValue

theorem readout_eq (G : ℂ → ℂ → ℂ) (u z : ℂ) :
    readout G u z = invertAt (scale G u) z := by
  simp [readout,ParabolicInfinity.transit,invertAt,scale,mul_assoc]

theorem proj_slope (d₀ : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ) :
    slopeMap (horn G u) =
    fun z => turn u * slopeMap (restriction (G u)) ((turn u * criticalValue)*z) := by
  have hh := (d₀.motion.normal.normal _ hu).based.base
  have hb := base_data hh
  funext z
  by_cases hz : z = 0
  · rw [hz,mul_zero,slopeMap,dslope_same,(d₀.multiplier hu).2.deriv,
      (slope_analytic hb).2,mul_one]
  have ht := turns_nz u
  have hv := cv_ne
  rw [slopeMap,dslope_of_ne _ hz,slope_def_field,(d₀.multiplier hu).1,sub_zero,sub_zero,
    slopeMap,dslope_of_ne _ (mul_ne_zero (mul_ne_zero ht hv) hz),slope_def_field,
    hb.zero,sub_zero,sub_zero,horn,project,mul_assoc]
  field_simp

theorem proj_jet (d₀ : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ) :
    deriv (deriv (horn G u)) 0 = 2 * scale G u * turn u ^ 2 := by
  have hh := (d₀.motion.normal.normal _ hu).based.base
  have ha := (slope_analytic (base_data hh)).1 0 (mem_ball_self (by norm_num))
  have hr := ((HornLimit.slice d₀ hu) 0 (mem_ball_self (by norm_num)))
  rw [jet _ hr (d₀.multiplier hu).1,coeff,proj_slope d₀ hu]
  have hi := hasDerivAt_const_mul (turn u * criticalValue) (x := (0:ℂ))
  have hg := (show HasDerivAt (slopeMap (restriction (G u)))
      (coeff (restriction (G u))) (turn u*criticalValue*0) by
        rw [mul_zero]; exact ha.differentiableAt.hasDerivAt)
  have he := (hg.comp 0 hi).const_mul (turn u)
  rw [show (fun z => turn u * slopeMap (restriction (G u)) (turn u*criticalValue*z)) =
      (fun z => turn u * (slopeMap (restriction (G u)) ∘ (fun w => turn u*criticalValue*w)) z)
      from rfl,he.deriv,scale]
  ring

end LeanLibrary.HornReciprocal
