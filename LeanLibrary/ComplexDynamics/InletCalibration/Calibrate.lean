module

public import LeanLibrary.ComplexDynamics.InletCalibration.Critical

/-! InletCalibration — Calibrate. -/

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

open LeanLibrary.PeriodicDirections LeanLibrary.ParameterRays

/-- The error is bounded in individual physical iterates. There is no
factor k multiplying either of the chart constants R and m. -/
theorem calibrated (g : Frame n l m M C δ Y G (label id 1 n) h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hM : 0 < M) (hn : 0 < n) (hi : InjOn (plane n) (ball (-1:ℂ) ρ))
    (hr : room n l N C R) :
    ∃ r : ℕ, |(r:ℝ) - ↑(k*(n+1))| ≤ 2*R+m+4 ∧ Transports n D Y G e k r K := by
  obtain ⟨r,hf⟩ := simultaneous g b he hk
  refine ⟨r,?_,hf⟩
  obtain ⟨η,hη,_,hh⟩ := clocks g b he rfl hM hn hi hr
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨i,hi',⟨j,hj,hc⟩,ht⟩ := hh z
  have hp : 0 < h / 2^i := div_pos g.ht (by positivity)
  have he' : (2:ℝ)^i * (h / 2^i) = h := mul_div_cancel₀ _ (by positivity)
  have hb : h ≤ 2^(n+1)*h := le_mul_of_one_le_left g.ht.le (one_le_pow₀ (by norm_num))
  obtain ⟨s,hs,hs'⟩ := ht _ (by rw [he'];exact left_mem_Icc.mpr hb)
  have hg : 0 < parameterHeight (plane n (phase e (N+z) s)) := by
    rw [← hs',parameter_ray_height (iterated_direction (first_edge hn).1 η).1 hp]
    exact hp
  obtain ⟨u,x,w,p,d,hx,hw,hw',hd,hg',hu⟩ := critical g b he hk hs (r := r) hf
  exact count (k := N+z) (M := M) (q := n+1) hg hη (by rw [← add_assoc];exact hi') hj (hc s hs) rfl hx hw hw' hd hg' hu

end LeanLibrary.InletCalibration
