module

public import LeanLibrary.ComplexDynamics.SecondPhysicalWindow.Rays

/-! SecondPhysicalWindow — Green. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhysicalWindow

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

variable {p : ℕ} {A : ℝ}

theorem exact_section (h : sections q p η e A) :
    ∀ b' ∈ Icc (1:ℝ) (2^q), ∃ z : ℂ, ‖z‖ ≤ A ∧
      2^((p+3)*q) * parameterHeight (point q p e z) = 2^η * b' := by
  intro b' hb
  obtain ⟨z,hz,he⟩ := h _ hb
  have hh := zero_lt_one.trans_le hb.1
  refine ⟨z,hz,?_⟩
  rw [← he,parameter_ray_height (direction_norm _) (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem lower (h : sections q p η e A) :
    ∃ z : ℂ, ‖z‖ ≤ A ∧ 1 ≤ 2^(q*(p+2)) * parameterHeight (point q p e z) := by
  obtain ⟨z,hz,he⟩ := exact_section h _ (right_mem_Icc.mpr
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  refine ⟨z,hz,?_⟩
  rw [show (p+3)*q = q+q*(p+2) by ring,pow_add,mul_assoc,mul_comm ((2:ℝ)^η)] at he
  rw [mul_left_cancel₀ (by positivity : (2:ℝ)^q ≠ 0) he]
  exact one_le_pow₀ (by norm_num)

theorem green_window :
    ∃ A₀ > (0:ℝ), ∀ A ≥ A₀, ∃ d : ℕ, ∀ᶠ q : ℕ in atTop,
    ∀ e : ℂ, (e = 1 ∨ e = -1) → ∃ η : ℕ, η ≤ 1 ∧
    ∀ p ≥ d, sections q p η e A₀ ∧
      (∃ z : ℂ, ‖z‖ ≤ A ∧ 1 ≤ 2^(q*(p+2)) * parameterHeight (point q p e z)) ∧
      ∀ z : ℂ, ‖z‖ ≤ A → 2^(q*p) * parameterHeight (point q p e z) ≤ 2^(q*d) := by
  obtain ⟨A₀,hA,N,h⟩ := rays
  refine ⟨A₀,hA,?_⟩
  intro A h₀
  obtain ⟨d,hd⟩ := translated A
  refine ⟨max d N,?_⟩
  filter_upwards [h,hd] with q hq hq'
  intro e he
  obtain ⟨η,hη,hh⟩ := hq _ he
  refine ⟨η,hη,?_⟩
  intro p hp
  obtain ⟨hp',hp''⟩ := max_le_iff.mp hp
  obtain ⟨z,hz,hl⟩ := lower (hh _ hp'')
  exact ⟨hh _ hp'',⟨z,hz.trans h₀,hl⟩,fun w hw => (hq' p hp' e he w hw).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left q (le_max_left ..)))⟩

end LeanLibrary.SecondPhysicalWindow
