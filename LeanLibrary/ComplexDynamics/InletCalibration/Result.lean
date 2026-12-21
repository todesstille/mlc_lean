module

public import LeanLibrary.ComplexDynamics.InletCalibration.Transfer

/-! InletCalibration — Result. -/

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

/-- The calibrated flight and critical chart use the very same sheets. -/
structure Window (n l M k : ℕ) (C δ K L : ℝ) (Y G : ℂ → ℂ → ℂ) (e : ℂ)
    (u₀ : ℂ → ℂ) (r : ℕ) : Prop where
  chart : Patch n l M (k+2*M) C δ Y G e u₀
  cost : |(r:ℝ) - ↑(k*(n+1))| ≤ L
  whole : Transports n M Y G e k r K
  arrival : ∀ s ∈ disc M, ∀ w ∈ inlet K M,
    (endpointMark G e k s w).re < 0 ∧
      ‖readout G (phase e k s) (endpointMark G e k s w) - ((M:ℂ)+s)‖ ≤ (M:ℝ)/1024
  match_reading : ∀ s ∈ disc M, ∀ x z, Reading n l C Y (phase e k s) x z →
    readout G (phase e k s) (turn z) ∈ inlet K M →
    let a := phase e k s
    let w := readout G a (turn z)
    let L' := (incomingLog (turn z)).re
    1 < L' ∧ L' < 3 ∧ ∃ i j : ℕ, z.re+i = L'+j+(r:ℝ) ∧
      (quadraticMap (plane n a))^[i] x =
        (quadraticMap (plane n a))^[j] (sectionPoint n Y G e k s w)

/-- Both periods are unrestricted past their independent thresholds.
The clock error L is fixed before either period is selected. -/
theorem windows :
    ∃ K > (0:ℝ), ∀ᶠ M : ℕ in atTop, ∃ l C δ L N, 0 < C ∧ 0 < δ ∧
      ∀ᶠ n in atTop, ∃ Y G, ∀ k ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) →
        ∃ u₀ r, Window n l M k C δ K L Y G e u₀ r := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hh := PrimaryFlightWindow.frames (zero_lt_one.trans_le h.unit)
  refine ⟨K,zero_lt_one.trans_le h.unit,?_⟩
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8:ℝ)),
    tendsto_natCast_atTop_atTop.eventually h.levels] with M hM hM' hl
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',h₀⟩ := hM
  obtain ⟨N,hN⟩ := (starts hl hM' hρ).exists
  have hj : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith)
  obtain ⟨Y,G,hg⟩ := h₀.exists.choose_spec
  refine ⟨l,C,δ,2*R+m+4,N,hg.positive,hρ.trans_le hg.fits,?_⟩
  filter_upwards [h₀,OuterBridge.physical 2,eventual_room l N C R,
    eventually_gt_atTop 0] with n hn hi hr hn'
  obtain ⟨U,V,hf⟩ := hn
  have hs : ball (-1:ℂ) ρ ⊆ closedBall (0:ℂ) 2 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have ha := dist_triangle z (-1) 0
    rw [dist_zero_right,dist_zero_right,norm_neg,norm_one] at ha
    linarith [mem_ball.mp hz]
  refine ⟨U,V,?_⟩
  intro k hk e he
  obtain ⟨r,hc,hw⟩ := calibrated hf hN he hk hj hn' (hi.1.mono hs) hr
  refine ⟨_,r,patch hf hN he hk hj hn' (hi.1.mono hs) hr,hc,hw,?_,?_⟩
  · intro s hs w hh
    simpa only [ofReal_natCast] using aim hf hN he hk hs hh
  intro s hs x z hx hz
  exact transfer hf hN he hk hs hw hx hz

end LeanLibrary.InletCalibration
