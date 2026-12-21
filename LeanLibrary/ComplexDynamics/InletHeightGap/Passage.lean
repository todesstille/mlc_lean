module

public import LeanLibrary.ComplexDynamics.InletHeightGap.Entry

/-! InletHeightGap — Passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletHeightGap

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

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

variable {P₀ : ℕ → ℕ} {E W V₀ : ℕ → ℂ}

def zone (K : ℝ) (M : ℕ) :=
  {x : ℂ | x ∈ basin ∧ time (MarkedProjection.mark x) ∈ interior (inlet K M)}

/-- This estimate does not require the physical points to be marked,
nor does it require that they lie on escaping dynamical rays. -/
theorem long_delay :
    ∃ K > (0:ℝ), ∀ᶠ M : ℕ in atTop, ∀ {d P₀ : ℕ → ℕ} {E W V₀ : ℕ → ℂ} {x : ℂ} {Z : ℂ → ℂ},
      Reference Qzero Z → Tendsto d atTop atTop → Tendsto P₀ atTop atTop →
      (∀ᶠ i in atTop, E i = 1 ∨ E i = -1) →
      (∀ᶠ i in atTop, ‖W i‖ ≤ (M:ℝ)/4) →
      Tendsto V₀ atTop (𝓝 x) → x ∈ zone K M →
      ∀ᶠ i in atTop, 2^(P₀ i*(d i+1)) *
        potential (point (d i+1) (P₀ i) (E i) (W i)) (V₀ i) ≤ 2^((2*M+2)*(d i+1)) := by
  obtain ⟨K,hK,hs⟩ := InletCalibration.windows
  refine ⟨K,hK,?_⟩
  filter_upwards [hs] with M hm d P₀ E W V₀ x Z hZ hd hp he hw hv hx
  obtain ⟨l,C,δ,L,N,hC,_,hf⟩ := hm
  let S₀ := fun i => W i - 2*(M:ℂ)
  have hc (i : ℕ) : center M (S₀ i) = W i := sub_add_cancel _ _
  have hh : ∀ᶠ i in atTop, S₀ i ∈ disc M := by
    filter_upwards [hw] with i hi
    apply disc_iff.mpr
    simpa [S₀] using hi
  let a := fun i => first (P₀ i) (E i) (W i)
  let k₀ := fun i => P₀ i - 2*M
  have ha : Tendsto a atTop (𝓝 (-1)) :=
    (first_limit hp hh he).congr (fun i => by rw [hc])
  have hf' : ∀ᶠ i in atTop, ∃ Y G u₀ r,
      InletCalibration.Window (d i) l M (k₀ i) C δ K L Y G (E i) u₀ r := by
    filter_upwards [hd.eventually hf,he,hp.eventually (eventually_ge_atTop (N+2*M))]
      with i hi he' hp'
    obtain ⟨Y,G,hY⟩ := hi
    exact ⟨Y,G,hY _ (by unfold k₀;omega) _ he'⟩
  obtain ⟨T,hT,hobj⟩ := eventually_iff_exists_mem.mp hf'
  choose! P Q U r hsel using hobj
  have hr : ∀ᶠ i in atTop, InletCalibration.Window (d i) l M (k₀ i) C δ K L (P i) (Q i)
      (E i) (U i) (r i) := eventually_iff_exists_mem.mpr ⟨T,hT,hsel⟩
  have hu : ∀ᶠ i in atTop, P₀ i = k₀ i+2*M := by
    filter_upwards [hp.eventually (eventually_ge_atTop (2*M))] with i hi
    unfold k₀;omega
  have hrun : Run d a l C δ P Q := by
    refine ⟨hd,ha,hr.mono (fun _ hi => hi.chart.data),?_⟩
    filter_upwards [hu,hh,hr] with i hi hs hr'
    have h := hr'.chart.member _ hs
    rw [hc,← hi] at h
    exact h
  filter_upwards [enter hrun hC hZ hx.1 hv hx.2 L,hr,hu,hh,hd.eventually SatelliteTimeBound.uniform]
    with i hi hwin hp' hs hbound
  have had : a i = phase (E i) (k₀ i) (S₀ i) := by
    unfold a
    rw [hp',← first_shift,hc]
  obtain ⟨z,hz,h₁,h₂⟩ := hi
  rw [had] at hz h₂
  have hg := suppression hwin hs hz h₁ h₂ (hbound hwin.chart.data)
  rw [point_eq,show first (P₀ i) (E i) (W i) = _ from had,hp',
    Nat.add_mul,Nat.add_mul (2*M) 2,pow_add,pow_add (2:ℝ) (2*M*(d i+1))]
  rw [mul_comm ((2:ℝ)^(k₀ i*(d i+1))),mul_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

end LeanLibrary.InletHeightGap
