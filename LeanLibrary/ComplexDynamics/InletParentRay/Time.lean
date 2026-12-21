module

public import LeanLibrary.ComplexDynamics.InletParentRay.Access

/-! InletParentRay — Time. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletParentRay

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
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
variable {M : ℕ} {a : ℕ → ℂ} {B R h : ℝ} {e s : ℂ} {j i k N η : ℕ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

open LeanLibrary.TerminalTimeLimit

open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.SuccessiveCharts LeanLibrary.ParameterHeight LeanLibrary.SatelliteReadback
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SatelliteResidue LeanLibrary.TransitWindow

open LeanLibrary.TerminalHeightTransfer

open LeanLibrary.ForwardSatelliteTime LeanLibrary.FullTurnLift
open LeanLibrary.RepellingFatou LeanLibrary.ReciprocalFlight LeanLibrary.InfinityJet
variable {y : ℂ} {S T : Set ℂ}

open LeanLibrary.LavaursFibers

open LeanLibrary.InletOrbitClock

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

open LeanLibrary.InletHeightGap

open LeanLibrary.DoublePassageDelay

open LeanLibrary.SymmetricDrift LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow
variable {v : ℂ}

open LeanLibrary.InletReversal

open LeanLibrary.InletRayBranch

open LeanLibrary.DynamicalRays LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ExternalEscape LeanLibrary.ParameterRays LeanLibrary.RayExceptions
open LeanLibrary.PeriodicDirections LeanLibrary.RayDescent LeanLibrary.FlightClock
variable {c₀ x₀ y₀ : ℂ → ℂ} {b₁ : ℂ} {q : ℕ}

open LeanLibrary.InletRayIdentity

open LeanLibrary.PrimaryFlightWindow
variable {W₀ : ℂ → ℝ → ℂ}

/-- For a continuous family of points a fixed power of two in the
potential determines the same iteration time throughout the interval. -/
theorem one_time {F : ℝ → ℝ} {a : ℝ → ℕ}
    (hh : 0 < h) (hf : ContinuousOn F (interval n h))
    (ha : ∀ t ∈ interval n h, (2:ℝ)^(i+a t) * F t = t) :
    ∀ t ∈ interval n h, a t = a h := by
  have hh' : h ∈ interval n h := left_mem_Icc.mpr (order n hh)
  have he := ha h hh'
  intro t ht
  have ht' := hh.trans_le ht.1
  have he' := ha t ht
  have hr := constant_ratio hh hf (fun z hz => ⟨i+a z,0,by simpa using ha z hz⟩) ht
  have hp : F t ≠ 0 := by intro hf;rw [hf,mul_zero] at he';linarith
  apply Nat.add_left_cancel (n := i)
  apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
  apply mul_right_cancel₀ (mul_ne_zero hp hh.ne')
  dsimp only
  rw [← mul_assoc,he',hr,← mul_assoc,he,mul_comm]

/-- At one phase the physical adjustment is within a bounded distance
of eight short periods, with no error proportional to k. -/
theorem cost {y : ℂ} {H : ℕ} (ht : 0 < t) (hv : ‖v‖ = 1)
    (hH : potential c 0 < t / 2^((k-8)*(n+1)))
    (ha : (quadraticMap c)^[H] y = upperRay c v (t / 2^((k-8)*(n+1))))
    (hk : 8 ≤ k) (hR : |(r':ℝ) - ↑(k*(n+1))| ≤ 2*R+m+4)
    (hR₀ : 0 ≤ R) (hj : (j:ℝ) < R+m)
    (hf : (quadraticMap c)^[j+r'] y = (quadraticMap c)^[m] (upperRay c v t)) :
    |(H:ℝ)-8*(n+1:ℝ)| ≤ 3*R+2*m+4 := by
  have hh : potential c 0 < t :=
    hH.trans_le (div_le_self ht.le (one_le_pow₀ (by norm_num)))
  have he : (2:ℝ)^H * potential c y = t/2^((k-8)*(n+1)) := by
    rw [← quadratic_height,ha,upper_height hv hH]
  have he' : (2:ℝ)^(j+r') * potential c y = 2^m * t := by
    rw [← quadratic_height,hf,quadratic_height,upper_height hv hh]
  have hn : potential c y ≠ 0 := by
    intro hz; rw [hz,mul_zero] at he';exact (by positivity : 0 < 2^m*t).ne he'
  have ha' : m+((k-8)*(n+1)+H) = j+r' := by
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    apply mul_right_cancel₀ hn
    dsimp only
    rw [he',pow_add,pow_add,mul_assoc,mul_assoc,he,mul_div_cancel₀ _ (by positivity)]
  have heq : m+(k*(n+1))+H = j+r'+8*(n+1) := by
    rw [show k*(n+1) = (k-8)*(n+1)+8*(n+1) by rw [← Nat.add_mul,Nat.sub_add_cancel hk]]
    omega
  have hy : (m:ℝ)+↑(k*(n+1)) + H = j+r'+8*(n+1:ℝ) := by exact_mod_cast heq
  rw [abs_le] at hR ⊢
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) m]

end LeanLibrary.InletParentRay
