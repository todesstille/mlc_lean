module

public import LeanLibrary.ComplexDynamics.TerminalTimeLimit.Result

/-! Use the exact phase clock to transfer every low-height test. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalHeightTransfer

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

theorem compare (hc : Clocked n m M C δ Y G M R e k i) (hi : i+η = (M+k)*(n+1))
    (hm : m ≤ n+1) (hM : 0 < M) (hs : s ∈ disc M) (j : ℕ) :
    let a := phase e k s
    let x := finalPoint n m M C δ Y G e k s
    height n a j x ≤ 2^((k+2*M+j)*(n+1)) * parameterHeight (plane n a) := by
  intro a x
  obtain ⟨d,_,hd⟩ := hc
  have he : 2^(i+m)*parameterHeight (plane n a) = 2^d * potential (plane n a) x := by
    rw [parameterHeight,← quadratic_height,← quadratic_height]
    exact congrArg (potential (plane n a)) (hd s hs)
  have hp : potential (plane n a) x ≤ 2^(i+m)*parameterHeight (plane n a) := by
    rw [he]
    exact le_mul_of_one_le_left (Polynomial.dynamicalGreen_nonneg (by simp) _)
      (one_le_pow₀ (by norm_num))
  have hl : n+1 ≤ M*(n+1) := Nat.le_mul_of_pos_left _ hM
  have hh : (n+1)*j+(i+m) ≤ (k+2*M+j)*(n+1) := by
    rw [show (k+2*M+j)*(n+1) = (M+k)*(n+1)+M*(n+1)+(n+1)*j by ring]
    omega
  apply (mul_le_mul_of_nonneg_left hp (by unfold factor; positivity : 0 ≤ factor n j)).trans
  rw [factor,← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hh)
    (Polynomial.dynamicalGreen_nonneg (by simp) _)

theorem power_bound (g : Frame n l m M C δ Y G (label id 1 n) h ρ K M R)
    (b : Start B K M ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hM : 0 < M) (hn : 0 < n) (hi : InjOn (plane n) (ball (-1:ℂ) ρ))
    (hr : room n l N C R) (hs : s ∈ disc M) (j : ℕ) :
    let a := phase e k s
    let x := finalPoint n m M C δ Y G e k s
    height n a j x ≤ 2^((k+2*M+j)*(n+1)) * parameterHeight (plane n a) := by
  obtain ⟨η,_,_,hh⟩ := clocks g b he rfl hM hn hi hr
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨i,hi',hc,_⟩ := hh r
  have hm : (m:ℝ) ≤ n := by linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) l]
  exact compare (η := η) hc (by rw [← add_assoc,hi']) (Nat.le_succ_of_le (by exact_mod_cast hm))
    hM hs j

end LeanLibrary.TerminalHeightTransfer
