module

public import LeanLibrary.ComplexDynamics.TerminalHeightTransfer.Patch

/-! TerminalHeightTransfer — Window. -/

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

theorem patches :
    ∀ᶠ M : ℕ in atTop, ∃ l C δ N, 0 < C ∧ 0 < δ ∧
      ∀ᶠ n in atTop, ∃ Y G, ∀ p₀ ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) →
        ∃ u₀, Patch n l M p₀ C δ Y G e u₀ := by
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
  exact ⟨_,patch hf hN he hk hj hn' (hi.1.mono hs) hr⟩

variable {p₀ : ℕ} {u₀ : ℂ → ℂ}

theorem Patch.range_bound (g : Patch n l M p₀ C δ Y G e u₀)
    (hs : s ∈ disc M) :
    ‖readout G (first p₀ e (center M s)) (u₀ s) + M‖ ≤ (M:ℝ)/2 := by
  have hh := norm_le_norm_sub_add (clockMap M p₀ e G u₀ s) (s+2*(M:ℂ))
  have ha := g.chart.close s hs
  have hb := disc_iff.mp hs
  rw [ofReal_natCast] at ha hb
  unfold clockMap at hh ha
  linarith [Nat.cast_nonneg (α := ℝ) M]

end LeanLibrary.TerminalHeightTransfer
