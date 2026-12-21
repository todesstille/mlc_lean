module

public import LeanLibrary.ComplexDynamics.DoublePassageDelay.Reverse

/-! DoublePassageDelay — Charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DoublePassageDelay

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

open LeanLibrary.InletHeightGap

theorem strong_patches :
    ∀ᶠ M : ℕ in atTop, ∃ l C δ N, 0 < C ∧ 0 < δ ∧
      ∀ᶠ n in atTop, ∃ Y G, ∀ p₀ ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) →
        ∃ u₀, Strong n l M p₀ C δ Y G e u₀ := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hh := PrimaryFlightWindow.frames (zero_lt_one.trans_le h.unit)
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8:ℝ)),
    tendsto_natCast_atTop_atTop.eventually h.levels] with M hM hM' hl
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',h₀⟩ := hM
  obtain ⟨N,hN⟩ := (starts hl hM' hρ).exists
  have hj : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith)
  obtain ⟨Y,G,hg⟩ := h₀.exists.choose_spec
  refine ⟨l,C,δ,N+2*M,hg.positive,hρ.trans_le hg.fits,?_⟩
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
  intro p₀ hp e he
  obtain ⟨k,hk,rfl⟩ : ∃ k ≥ N, p₀ = k+2*M := ⟨p₀-2*M,by omega,by omega⟩
  refine ⟨_,patch hf hN he hk hj hn' (hi.1.mono hs) hr,?_⟩
  obtain ⟨η,hη,_,hc⟩ := clocks hf hN he rfl hj hn' (hi.1.mono hs) hr
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨i,hi',hw,_⟩ := hc r
  have hm : R+m ≤ n+1 := by linarith [hf.room,hf.positive,hf.norm,Nat.cast_nonneg (α := ℝ) l]
  intro s ht
  dsimp only
  rw [point_eq,terminal,first_shift]
  exact lower hw (by rw [← add_assoc,hi']) hη hm ht

end LeanLibrary.DoublePassageDelay
