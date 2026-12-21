module

public import LeanLibrary.ComplexDynamics.InletOrbitClock.Result

/-! Calibrate the inlet clock against a single escaping critical value. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletCalibration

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
variable {M : ℕ} {a : ℕ → ℂ} {B R h : ℝ} {e s : ℂ} {j i k N η : ℕ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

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

/-- Compute the number of physical iterates of the common inlet clock at
one escaping parameter. The integer logarithm adjustment appears only once. -/
theorem count {x y c u z w : ℂ} {i j η m k q M r a b : ℕ}
    (ht : 0 < parameterHeight c) (hη : η ≤ 1) (hi : i+η = (M+k)*q)
    (hj : (j:ℝ) < R+m)
    (hc : (quadraticMap c)^[i+m] c = (quadraticMap c)^[j] y)
    (hx : x = (quadraticMap c)^[M*q] 0)
    (hz : ‖z‖ ≤ R) (hw : 1 < w.re) (hw' : w.re < 3)
    (hh : z.re+a = w.re+b)
    (he : (quadraticMap c)^[a] x = (quadraticMap c)^[b] u)
    (hf : (quadraticMap c)^[r] u = y) :
    |(r:ℝ) - ↑(k*q)| ≤ 2*R+m+4 := by
  have heq : (quadraticMap c)^[b+(i+m+1)] 0 = (quadraticMap c)^[j+(r+(a+M*q))] 0 := by
    rw [iterate_add_apply,iterate_add_apply _ (i+m) 1,iterate_one,
      show quadraticMap c 0 = c by simp [quadraticMap],hc,← iterate_add_apply,
      add_comm b j,iterate_add_apply,iterate_add_apply _ j (r+_),iterate_add_apply _ r,iterate_add_apply _ a,← hx,he,
      ← iterate_add_apply _ r,add_comm r b,iterate_add_apply _ b,hf]
  have hp : 0 < potential c 0 := by
    change 0 < potential c c at ht
    have hc' := quadratic_height c 0 1
    rw [iterate_one,show quadraticMap c 0 = c by simp [quadraticMap]] at hc'
    rw [hc'] at ht
    exact pos_of_mul_pos_right ht (by norm_num)
  have he' := congrArg (potential c) heq
  rw [quadratic_height,quadratic_height] at he'
  have hn := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (mul_right_cancel₀ hp.ne' he')
  rw [Nat.add_mul] at hi
  have ht' : b+(k*q)+m+1 = j+r+a+η := by omega
  have ha : (b:ℝ)+↑(k*q)+m+1 = j+r+a+η := by exact_mod_cast ht'
  have hη' : (η:ℝ) ≤ 1 := by exact_mod_cast hη
  rw [abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp ((abs_re_le_norm z).trans hz)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) m,
    Nat.cast_nonneg (α := ℝ) η]

end LeanLibrary.InletCalibration
