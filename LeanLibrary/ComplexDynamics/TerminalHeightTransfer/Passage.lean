module

public import LeanLibrary.ComplexDynamics.TerminalHeightTransfer.Window

/-! TerminalHeightTransfer — Passage. -/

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

variable {k₀ : ℕ → ℕ} {E S₀ : ℕ → ℂ}

theorem first_limit (hk : Tendsto k₀ atTop atTop)
    (hs : ∀ᶠ i in atTop, S₀ i ∈ disc M)
    (he : ∀ᶠ i in atTop, E i = 1 ∨ E i = -1) :
    Tendsto (fun i => first (k₀ i) (E i) (center M (S₀ i))) atTop (𝓝 (-1)) := by
  let f := fun i => E i / ((k₀ i:ℂ)-center M (S₀ i))
  have hu : Tendsto (fun i => ‖(k₀ i:ℂ)-center M (S₀ i)‖) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [hs,((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk).eventually
      (eventually_ge_atTop (A+M/4))] with i hi hx
    have hh : ‖center M (S₀ i)‖ ≤ (M:ℝ)/4 := by simpa [center] using disc_iff.mp hi
    have ha := norm_sub_norm_le (k₀ i:ℂ) (center M (S₀ i))
    rw [norm_natCast] at ha
    simp only [comp_apply] at hx
    linarith
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_inv_atTop_zero.comp hu).congr' ?_
    filter_upwards [he] with i hi
    have hh : ‖E i‖ = 1 := by rcases hi with h|h <;> simp [h]
    simp [f,hh]
  simpa only [add_zero,first,phaseOf,f] using hf.const_add (-1)

structure Passage (d k₀ : ℕ → ℕ) (l M : ℕ) (C δ : ℝ)
    (P Q : ℕ → ℂ → ℂ → ℂ) (E : ℕ → ℂ) (U : ℕ → ℂ → ℂ) : Prop where
  large : Tendsto d atTop atTop
  long : Tendsto k₀ atTop atTop
  pos : 0 < C
  depth : 0 < M
  patch : ∀ᶠ i in atTop, Patch (d i) l M (k₀ i) C δ (P i) (Q i) (E i) (U i)

def phases (k₀ : ℕ → ℕ) (M : ℕ) (E S₀ : ℕ → ℂ) :=
  fun i => first (k₀ i) (E i) (center M (S₀ i))

theorem Passage.run (b : Passage d k₀ l M C δ P Q E U) (hs : ∀ᶠ i in atTop, S₀ i ∈ disc M) :
    Run d (phases k₀ M E S₀) l C δ P Q :=
  ⟨b.large,first_limit b.long hs (b.patch.mono fun _ hi => hi.sign),
    b.patch.mono fun _ hi => hi.data,(b.patch.and hs).mono fun _ hi => hi.1.member _ hi.2⟩

end LeanLibrary.TerminalHeightTransfer
