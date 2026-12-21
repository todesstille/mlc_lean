module

public import LeanLibrary.ComplexDynamics.ExitPhase.Extract

/-! ExitPhase — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExitPhase

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

open LeanLibrary.JointTransit

open LeanLibrary.LavaursCapture LeanLibrary.ClosedWake LeanLibrary.UnitFractionOrbit
open LeanLibrary.PeriodicEdges LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.RayWindow LeanLibrary.LeftRay LeanLibrary.DyadicOrientation

variable {p : ℕ → ℕ}

/-- The gap from the real escape line is independent of the radius and ε.
The potential bound on the second visit depends on ε fixed *before* R. -/
theorem obstruction :
    ∃ δ > 0, ∀ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ R > B, (∃ᶠ q in atTop, oversized R q) →
      ∃ t : ℂ, 2*Real.pi^2*‖t‖ = R ∧ t.im ∈ Ioc (-Real.pi+δ) 0 ∧
        green t = 0 ∧ trace t ∈ (quadraticPoly (1/4)).filledJuliaSet ∧
        (t ∈ domain 2 → potential (1/4) (visit 2 t) ≤ 2*ε) ∧
        untrapped t ∧ (∀ l : ℤ, ∀ k : ℕ, 0 < k → t+l ∈ domain k → visit k (t+l) ≠ 0) ∧
        ∃ (p : ℕ → ℕ) (u : ℕ → ℂ), StrictMono p ∧ Tendsto u atTop (𝓝 t) ∧
          ∀ n, crossing ε R (p n) (u n) := by
  obtain ⟨δ,hδ,d,hd,hh⟩ := TransitGreen.lower
  refine ⟨δ,hδ,fun ε hε => ?_⟩
  obtain ⟨B,hB,hb⟩ := extraction hε
  refine ⟨B,hB,fun R hR hf => ?_⟩
  obtain ⟨t,p,u,hp,hu,h⟩ := hb R hR hf
  have he := fun n => (h n).1
  have hn := hp.tendsto_atTop
  obtain ⟨h0,h1,h2⟩ := low hn hu (fun n => (h n).2.2.2.1)
  have ht := strip hn hu he (fun n => (h n).2.1)
  obtain ⟨ha,hc⟩ := no_capture hn hu he
  refine ⟨t,?_,⟨?_,ht.2⟩,h0,h1,h2,ha,hc,p,u,hp,hu,h⟩
  · exact tendsto_nhds_unique (radius_limit hn hu)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h n).2.2.1.symm))
  by_contra! hle
  have hl := hh t (abs_le.mpr ⟨by linarith [ht.1],by linarith⟩)
  rw [envelope,h0,mul_zero] at hl
  exact hd.not_ge hl.le

end LeanLibrary.ExitPhase
