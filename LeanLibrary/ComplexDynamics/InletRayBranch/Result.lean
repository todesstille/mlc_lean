module

public import LeanLibrary.ComplexDynamics.InletRayBranch.Physical

/-! InletRayBranch — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletRayBranch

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

/-- The outgoing interval covers a full factor 2^q in physical height.
Its pullback is continuous in the height and analytic in the phase.
No identification of a particular incoming external angle is assumed. -/
theorem branches :
    ∃ K > (0:ℝ), ∀ᶠ M : ℕ in atTop, ∃ l m C δ ρ R N, 0 < ρ ∧ ρ ≤ 1/4 ∧
      ∀ᶠ n in atTop, ∃ Y G,
      Frame n l m M C δ Y G (label id 1 n) (PrimaryFlightWindow.startHeight n M) ρ (64*K) M R ∧
      ∀ k ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) →
        let v := label id 1 n
        let h := PrimaryFlightWindow.startHeight n M
        ∃ W, ∃ r : ℕ, Lift n m C δ Y G v e k K M h W ∧
          |(r:ℝ) - ↑(k*(n+1))| ≤ 2*R+m+4 ∧
          Transports n M Y G e k r K ∧
          ∀ s ∈ slab K M, ∀ t ∈ interval n h,
            let a := detune e k s
            let u := phaseOf a
            let c := plane n u
            let x := inletPoint n Y G a (W s t)
            ∃ j : ℕ, (j:ℝ) < R+m ∧
              (quadraticMap c)^[j+r] x = (quadraticMap c)^[m] (goal n v u t) := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hp := zero_lt_one.trans_le h.unit
  have hh := PrimaryFlightWindow.frames (by positivity : 0 < 64*K)
  refine ⟨K,hp,?_⟩
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8:ℝ)),
    tendsto_natCast_atTop_atTop.eventually h.levels,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((9*loss K+2)*8*(8*K)))]
    with M hM hM' hl hd
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',h₀⟩ := hM
  obtain ⟨N,hN⟩ := (starts hl hM' hρ).exists
  have hj : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith)
  have hD : 9*loss K+2 ≤ (M:ℝ)/(8*K)/8 := by
    rwa [le_div_iff₀ (by norm_num : (0:ℝ) < 8),le_div_iff₀ (by positivity)]
  obtain ⟨N',ht⟩ := eventually_atTop.mp (eventually_late B M)
  refine ⟨l,m,C,δ,ρ,R,max N N',hρ,hρ',?_⟩
  filter_upwards [h₀,OuterBridge.physical 2,eventual_room l N C R,
    eventually_gt_atTop 0] with n hn hi hr hn'
  obtain ⟨U,V,hf⟩ := hn
  have hs : ball (-1:ℂ) ρ ⊆ closedBall (0:ℂ) 2 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have ha := dist_triangle z (-1) 0
    rw [dist_zero_right,dist_zero_right,norm_neg,norm_one] at ha
    linarith [mem_ball.mp hz]
  refine ⟨U,V,hf,?_⟩
  intro k hk' e he v h₁
  obtain ⟨hk,ht'⟩ := max_le_iff.mp hk'
  obtain ⟨r,hc,hw⟩ := InletCalibration.calibrated (relax (by positivity) hf) hN he hk hj hn' (hi.1.mono hs) hr
  obtain ⟨W,hW⟩ := lift_interval hf hN he hk (ht k ht') hD
  exact ⟨W,r,hW,hc,hw,fun s hs t hmem => hW.physical hf hN he hk hw hs hmem⟩

end LeanLibrary.InletRayBranch
