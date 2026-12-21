module

public import LeanLibrary.ComplexDynamics.ExitPhase.Radius

/-! ExitPhase — Shift. -/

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

/-- Exterior approximation survives every fixed integer change of clock. -/
theorem exterior_shift (hp : Tendsto p atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (he : ∀ n, plane (p n) (u n) ∉ mandelbrotSet) (l : ℤ) :
    ∃ (d : ℕ → ℕ) (v : ℕ → ℂ), Tendsto d atTop atTop ∧ Tendsto v atTop (𝓝 (t+l)) ∧
      ∀ᶠ n in atTop, plane (d n) (v n) ∉ mandelbrotSet := by
  let d := fun n => ((p n:ℤ)+l).toNat
  have hd : Tendsto d atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hp.eventually (eventually_ge_atTop (b+l.natAbs))] with n hn
    unfold d
    omega
  refine ⟨d,fun n => u n + l,hd,hu.add_const _,?_⟩
  filter_upwards [hp.eventually (eventually_ge_atTop l.natAbs)] with n hn
  have hf : (d n:ℂ) = (p n:ℂ) + l := by
    have hh : (d n:ℤ) = (p n:ℤ) + l := by unfold d; omega
    exact_mod_cast hh
  rw [plane,angle,hf,add_sub_add_right_eq_sub]
  exact he n

def untrapped (t : ℂ) : Prop :=
  ∀ l : ℤ, ∀ K : Set ℂ, ∀ k j : ℕ, ¬LavaursCapture.trap (t+l) K k j

theorem no_capture (hp : Tendsto p atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (he : ∀ n, plane (p n) (u n) ∉ mandelbrotSet) :
    untrapped t ∧ ∀ l : ℤ, ∀ k : ℕ, 0 < k → t+l ∈ domain k → visit k (t+l) ≠ 0 := by
  constructor
  · intro l K k j h
    obtain ⟨d,v,hd,hv,hh⟩ := exterior_shift hp hu he l
    obtain ⟨n,ha,hb⟩ := (hh.and ((hd.prodMk hv).eventually (neighborhood h))).exists
    exact ha hb
  intro l k hk ht h
  obtain ⟨d,v,hd,hv,hh⟩ := exterior_shift hp hu he l
  obtain ⟨r,hr,hb⟩ := critical_return hk ht h
  obtain ⟨n,hn,ha,hc⟩ := (hh.and ((hd.eventually hb).and
    (hv.eventually (ball_mem_nhds _ hr)))).exists
  exact hn (ha hc)

end LeanLibrary.ExitPhase
