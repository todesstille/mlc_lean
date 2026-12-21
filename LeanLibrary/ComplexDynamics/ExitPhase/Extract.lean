module

public import LeanLibrary.ComplexDynamics.ExitPhase.Low

/-! ExitPhase — Extract. -/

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

/-- Retain the actual ray, its low potential and the entire outward arc. -/
def crossing (ε R : ℝ) (q : ℕ) (z : ℂ) : Prop :=
  (plane q z ∉ mandelbrotSet) ∧ 0 < (plane q z).im ∧
  (q:ℝ)^3 * dist (plane q z) (plane q 0) = R ∧
  parameterHeight (plane q z) ∈ Ioo (0:ℝ) (ε/4^q) ∧
  ∃ x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ s ∈ Ioc (0:ℝ) (height q),
    plane q z = parameterRay (direction x) s ∧
    ∀ v ∈ Ioc s (height q), (q:ℝ)^3 * dist (parameterRay (direction x) v) (plane q 0) < R

def oversized (R : ℝ) (q : ℕ) : Prop :=
  ∃ c ∈ closedWake (firstAngle q) (2*firstAngle q) (plane q 0),
    R < (q:ℝ)^3 * dist c (plane q 0)

theorem extraction (hε : 0 < ε) :
    ∃ B > (0:ℝ), ∀ R > B, (∃ᶠ q in atTop, oversized R q) →
      ∃ (t : ℂ) (p : ℕ → ℕ) (u : ℕ → ℂ), StrictMono p ∧ Tendsto u atTop (𝓝 t) ∧
        ∀ n, crossing ε R (p n) (u n) := by
  obtain ⟨B,hB,hb⟩ := TruncatedWake.first_exit hε
  refine ⟨B,hB,fun R hR hf => ?_⟩
  have ha : ∃ᶠ q in atTop, ∃ z, ‖z‖ ≤ R ∧ crossing ε R q z := by
    refine (hf.and_eventually (hb.and (upper_edges.and (covers (hB.trans hR))))).mono ?_
    rintro q ⟨⟨c,hc,h⟩,ht,hi,hp⟩
    obtain ⟨x,hx,s,hs,hh,he,hu⟩ := ht R hR c hc h
    obtain ⟨z,hz,hz'⟩ := hp _ he.le
    refine ⟨z,hz,?_⟩
    unfold crossing
    rw [hz',parameter_ray_height (direction_norm x) hs.1]
    exact ⟨(parameter_ray_coord (direction_norm x) hs.1).1,hi x hx s hs.1,he,⟨hs.1,hh⟩,
      x,hx,s,hs,rfl,hu⟩
  obtain ⟨p,hp,h⟩ := extraction_of_frequently_atTop ha
  choose v hv hh using h
  obtain ⟨t,_,g,hg,ht⟩ := (isCompact_closedBall (0:ℂ) R).tendsto_subseq
    (x := v) (fun n => mem_closedBall_zero_iff.mpr (hv n))
  exact ⟨t,p ∘ g,v ∘ g,hp.comp hg,ht,fun n => hh (g n)⟩

end LeanLibrary.ExitPhase
