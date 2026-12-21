module

public import LeanLibrary.ComplexDynamics.SectorIdentification.Identification

/-! SectorIdentification — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorIdentification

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

open LeanLibrary.ExternalBand
open LeanLibrary.ProjectedBand
variable {τ : ℝ}

variable {φ ψ χ : ℂ → ℂ}

open LeanLibrary.ClockPullback

/-- Complex sector and genuine physical direction with the same
time adjustment for both the central ray and the angular perturbations. -/
theorem lifted_sectors :
    ∃ K > (0:ℝ), ∀ᶠ M : ℕ in atTop, ∃ l m C δ ρ R N, 0 < ρ ∧ ρ ≤ 1/4 ∧
      ∃ τ > (0:ℝ), ∀ᶠ n in atTop, ∃ Y G,
      Frame n l m M C δ Y G (label id 1 n) (PrimaryFlightWindow.startHeight n M) ρ (1024*K) M R ∧
      ProjectedBand.Window n l m C δ Y G (label id 1 n) (startHeight n M) ρ (1024*K) M R
        (ProjectedBand.sector n (startHeight n M) τ) ∧
      ∀ k ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) →
        let v := label id 1 n
        let h := PrimaryFlightWindow.startHeight n M
        ∃ W, ∃ r : ℕ, Lift n m C δ Y G v e k K M h W ∧
          |(r:ℝ) - ↑(k*(n+1))| ≤ 2*R+m+4 ∧
          Transports n M Y G e k r K ∧
          ∃ H : ℕ, |(H:ℝ)-8*(n+1:ℝ)| ≤ 3*R+2*m+4 ∧
            ∀ s ∈ interior (slab K M),
              let c := plane n (phase e k s)
              potential c 0 < h / 2^((k-8)*(n+1)) ∧
              ∃ χ, Pulled G (phase e k s) k M K (ProjectedBand.factor n)
                (ProjectedBand.sector n h τ) (ProjectedBand.chart n m C δ Y v (phase e k s)) χ ∧
                ∀ z ∈ ProjectedBand.sector n h τ,
                  (quadraticMap c)^[H] (representative n Y (phase e k s) (χ z)) =
                    stripRay v c (z / (2:ℂ)^((k-8)*(n+1))) := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hp := zero_lt_one.trans_le h.unit
  have hh := ProjectedBand.wide (by positivity : 0 < 1024*K)
  refine ⟨K,hp,?_⟩
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8:ℝ)),
    tendsto_natCast_atTop_atTop.eventually h.levels,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((9*loss K+2)*(1024*K))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ClockPullback.budget B*(8*K)))]
    with M hM hM' hl hd hB
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',τ,hτ,h₀⟩ := hM
  obtain ⟨N,hN⟩ := (starts hl hM' hρ).exists
  have hj : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith)
  have hD : 9*loss K+2 ≤ (M:ℝ)/(1024*K) := by
    rwa [le_div_iff₀ (by positivity)]
  have hD' : 9*loss K+2 ≤ (M:ℝ)/(8*K)/8 := by
    rw [div_div]
    exact hD.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  obtain ⟨N',ht⟩ := eventually_atTop.mp (eventually_late B M)
  refine ⟨l,m,C,δ,ρ,R,max 8 (max N N'),hρ,hρ',τ,hτ,?_⟩
  filter_upwards [SatelliteTimeBound.uniform,h₀,OuterBridge.physical 2,eventual_room l N C R,
    eventually_gt_atTop 0] with n hb hn hi hr hn'
  obtain ⟨U,V,hf,hS⟩ := hn
  have hs : ball (-1:ℂ) ρ ⊆ closedBall (0:ℂ) 2 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have ha := dist_triangle z (-1) 0
    rw [dist_zero_right,dist_zero_right,norm_neg,norm_one] at ha
    linarith [mem_ball.mp hz]
  refine ⟨U,V,hf,hS,?_⟩
  intro k hk' e he v h₁
  obtain ⟨h₈,hk,ht'⟩ := (show 8 ≤ k ∧ N ≤ k ∧ N' ≤ k by simpa [max_le_iff] using hk')

  have gg := InletParentRay.shrink (by positivity) hf
  have g₀ := relax (by positivity) gg
  obtain ⟨r,hc,hw⟩ := InletCalibration.calibrated g₀ hN he hk hj hn' (hi.1.mono hs) hr
  obtain ⟨W,hW⟩ := lift_interval gg hN he hk (ht k ht') hD'
  obtain ⟨η,hη,_,ha⟩ := SatelliteReadback.clocks g₀ hN he rfl hj hn' (hi.1.mono hs) hr
  obtain ⟨j,hj'⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨i,hi',hj'',hsol⟩ := ha j
  rw [add_assoc,← hj'] at hi'
  rw [← hj'] at hj'' hsol
  have h₃ (s) (hz : s ∈ interior (slab K M)) :
      potential (plane n (phase e k s)) 0 < h₁ / 2^((k-8)*(n+1)) :=
    InletParentRay.clear g₀ hN he hk hj'' hi' hη h₈ (hb g₀.data) (reserve hN (interior_subset hz)).1 le_rfl
  obtain ⟨H,h₄,h₅⟩ := InletParentRay.match_interval hf hN he hk hj'' hi' hη h₈
    (fun t hz => hsol _ (by rw [mul_div_cancel₀ _ (by positivity)];exact hz))
    (ht k ht') hD hW hc hw h₃
  refine ⟨W,r,hW,hc,hw,H,h₄,?_⟩
  intro s hz c
  obtain ⟨χ,hχ⟩ := ClockPullback.pull gg (shrink (by positivity) hS) hN he hk
    (ht k ht') ((le_div_iff₀ (by positivity : 0 < 8*K)).mpr hB) hD' (interior_subset hz)
  exact ⟨h₃ _ hz,χ,hχ,full g₀ hN he hk (interior_subset hz) hτ hχ hW (h₃ s hz) (h₅ s hz)⟩

end LeanLibrary.SectorIdentification
