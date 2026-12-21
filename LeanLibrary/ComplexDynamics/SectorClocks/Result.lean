module

public import LeanLibrary.ComplexDynamics.SectorClocks.Swept

/-! SectorClocks — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorClocks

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

open LeanLibrary.SectorIdentification

open LeanLibrary.DilationChain

/-- The angular aperture is chosen before q and k. The height range
has ratio 2^((k+1)q), with quantitative containment throughout. -/
theorem growing_sectors :
    ∃ K > (0:ℝ), ∀ᶠ M : ℕ in atTop, ∃ l m C δ ρ R N, 0 < ρ ∧ ρ ≤ 1/4 ∧
      ∃ τ > (0:ℝ), ∀ᶠ n in atTop, ∃ Y G,
      let v := label id 1 n
      let h := startHeight n M
      let S := ProjectedBand.sector n h τ
      Frame n l m M C δ Y G v h ρ (64*K) M R ∧
      ProjectedBand.Window n l m C δ Y G v h ρ (64*K) M R S ∧
      ∀ k ≥ N, ∀ e : ℂ, (e = 1 ∨ e = -1) → ∀ s ∈ slab K M,
        let u := phase e k s
        let ψ := ProjectedBand.chart n m C δ Y v u
        ∃ χ f T, Pulled G u k M K (ProjectedBand.factor n) S ψ χ ∧ Swept G u n k h τ χ ψ f T := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hp := zero_lt_one.trans_le h.unit
  refine ⟨K,hp,?_⟩
  filter_upwards [ProjectedBand.wide (by positivity : 0 < 64*K),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8:ℝ)),
    tendsto_natCast_atTop_atTop.eventually h.levels,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((9*loss K+2)*8*(8*K))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ClockPullback.budget B*(8*K)))]
    with M hM hM' hl hd hb
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',τ,hτ,h₀⟩ := hM
  obtain ⟨N,hN⟩ := (starts hl hM' hρ).exists
  have hD : 9*loss K+2 ≤ (M:ℝ)/(8*K)/8 := by
    rwa [le_div_iff₀ (by norm_num : (0:ℝ) < 8),le_div_iff₀ (by positivity)]
  have hB := (le_div_iff₀ (by positivity : 0 < 8*K)).mpr hb
  obtain ⟨N',ht⟩ := eventually_atTop.mp (eventually_late B M)
  refine ⟨l,m,C,δ,ρ,R,max N N',hρ,hρ',τ,hτ,?_⟩
  filter_upwards [h₀] with n hn
  obtain ⟨U,V,hf,hS⟩ := hn
  refine ⟨U,V,hf,hS,?_⟩
  intro k hk' e he s hs
  obtain ⟨hk,ht'⟩ := max_le_iff.mp hk'
  have ha := (reserve hN hs).1
  have hu : phase e k s ∈ ball (-1:ℂ) ρ := centered.mpr (hN.offset he hk ha)
  obtain ⟨χ,hχ⟩ := ClockPullback.pull hf hS hN he hk (ht k ht') hB hD hs
  obtain ⟨f,T,hf'⟩ := construct (relax (by positivity) hf) hN he hk ha hτ hχ
    ((ProjectedBand.cylinder hf hS).slice hu).analytic
  exact ⟨χ,f,T,hχ,hf'⟩

end LeanLibrary.SectorClocks
