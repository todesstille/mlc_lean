module

public import LeanLibrary.ComplexDynamics.AngularReadback.Pin

/-! AngularReadback — Sector. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AngularReadback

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

open LeanLibrary.PerturbedRayWindow

open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterLevels
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {τ α β : ℝ} {r : ℕ}

variable {p : ℕ}

def bandHeight (q p η : ℕ) (t : ℝ) :=
  2^((p+3)*q)*t ∈ Icc ((2:ℝ)^η) (2^η*2^q)

theorem to_interval (hi : i+η = (M+k)*(n+1)) (ht : bandHeight (n+1) (k+2*M) η t) :
    0 < t ∧ 2^i*t ∈ interval n (startHeight n M) := by
  have he : (k+2*M+3)*(n+1) = η+(n+1)*(M+3)+i := by
    rw [show (k+2*M+3)*(n+1) = (M+k)*(n+1)+(n+1)*(M+3) by ring]
    omega
  unfold bandHeight at ht
  rw [he,pow_add _ _ i,pow_add _ η,mul_assoc,mul_assoc] at ht
  have hp : (0:ℝ) < 2^η := by positivity
  have hl := (le_mul_iff_one_le_right hp).mp ht.1
  have hu := (mul_le_mul_iff_right₀ hp).mp ht.2
  have hh : 0 < (2:ℝ)^((n+1)*(M+3)) := by positivity
  have hx : 0 < 2^i*t := pos_of_mul_pos_right (zero_lt_one.trans_le hl) hh.le
  refine ⟨pos_of_mul_pos_right hx (by positivity),?_,?_⟩
  · rw [startHeight,factor,← one_div,div_le_iff₀' hh]
    exact hl
  rw [startHeight,factor,← div_eq_mul_inv,le_div_iff₀' hh]
  exact hu

theorem shift_chart :
    point (n+1) (k+2*M) e z = plane n (phase e k (z-2*M)) := by
  rw [reindex,point]
  push_cast
  ring_nf

theorem inner (hz : ‖z‖ ≤ (M:ℝ)/4) : z-2*M ∈ disc (M:ℝ) := by
  rw [disc_iff,Complex.ofReal_natCast,sub_add_cancel]
  exact hz

/-- At fixed entry depth M, the choice of parent edge η works
simultaneously for all second denominators. -/
def Sector (q p M η : ℕ) (τ : ℝ) (e : ℂ) :=
  ∃ i : ℕ, i+η = (p-M)*q ∧
    ∀ t : ℝ, bandHeight q p η t →
      (∃ z : ℂ, ‖z‖ ≤ (M:ℝ)/4 ∧
        parameterRay (direction (2^η*firstAngle q)) t = point q p e z) ∧
      ∀ z : ℂ, ‖z‖ ≤ (M:ℝ)/4 → Branch q η i τ t (point q p e z)

theorem sectors (g : Frame n l m M C δ Y G (label id 1 n) (startHeight n M) ρ K M R)
    (b : Start B K M ρ N) (he : e = 1 ∨ e = -1)
    (hM : 0 < M) (hn : 0 < n)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) (hr : room n l N C R)
    (hw : Wide n l m C δ Y G (startHeight n M) ρ K M τ) :
    ∃ η : ℕ, η ≤ 1 ∧ ∀ p ≥ N+2*M, Sector (n+1) p M η τ e := by
  obtain ⟨η,hη,_,ha⟩ := clocks g b he rfl hM hn hi hr
  refine ⟨η,hη,?_⟩
  intro p hp
  obtain ⟨r,rfl⟩ : ∃ r, p = N+r+2*M := ⟨p-N-2*M,by omega⟩
  obtain ⟨i,hi',hc,hp'⟩ := ha r
  refine ⟨i,by rw [hi',show N+r+2*M-M = M+N+r by omega],?_⟩
  intro t ht
  have hh : i+η = (M+(N+r))*(n+1) := by rw [← add_assoc,hi']
  obtain ⟨ht',hf⟩ := to_interval hh ht
  have hy := hp' t hf
  constructor
  · obtain ⟨s,hs,hs'⟩ := hy
    refine ⟨s+2*M,by simpa using (disc_iff.mp hs),?_⟩
    rw [shift_chart,add_sub_cancel_right]
    simpa [label,← angle_power,angleAfter] using hs'
  intro z hz
  rw [shift_chart]
  exact read_branch g b he (by omega) hi hc hw hh ht' hf hy (inner hz)

end LeanLibrary.AngularReadback
