module

public import LeanLibrary.ComplexDynamics.PathLimits.Result

/-! From the Julia-set case to Kapiamba (v1), Lemma 3.4 on all finite levels. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JuliaLevels

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)
variable {x y z t w : ℂ} {m k : ℕ} {S : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.LiftedFamily

open LeanLibrary.JuliaPassage LeanLibrary.PathLimits
open LeanLibrary.RaySheet LeanLibrary.RayAgreement
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {u : ℕ → ℂ} {A : J → ℂ} {c : ℂ}

/-- Only use marked angles where a single-valued high chart exists. -/
def along (c : ℂ) (A : J → ℂ) : Prop :=
  ∀ i : ℕ, oneAngle c (fun s => (quadraticMap c)^[i] (A s))

theorem along.compose (ha : along c A) (g : J → J) : along c (A ∘ g) :=
  fun i => reparametrize (ha i) g

theorem along.forward (ha : along c A) (k : ℕ) :
    along c (fun s => (quadraticMap c)^[k] (A s)) := by
  intro i
  simpa only [iterate_add_apply] using ha (i+k)

theorem shift {r : ℝ} (h : RepresentsRay c x r y) :
    RepresentsRay c (x^2) (2*r) (quadraticMap c y) := by
  obtain ⟨U,B,a,F,hs,hf,ha,hc,hx,hr,rfl⟩ := h
  exact ⟨U,B,a,F,hs,hf,ha,hc,hs.2 hx,by linarith,(hf.2 x hx c hc r hr).symm⟩

theorem represented (x : ℂ) (hr : ∀ s, ∃ r, RepresentsRay c x r (A s)) : along c A := by
  have he (k : ℕ) : ∃ v, ∀ s, ∃ r, RepresentsRay c v r ((quadraticMap c)^[k] (A s)) := by
    induction k with
    | zero => exact ⟨x,hr⟩
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨v^2,fun s => ?_⟩
      obtain ⟨r,h⟩ := hv s
      rw [iterate_succ_apply']
      exact ⟨_,shift h⟩
  intro k
  obtain ⟨v,hv⟩ := he k
  have hn : ‖v‖ = 1 := by
    obtain ⟨_,_,_,_,_,hh,_,_,_,h,_⟩ := hv 0
    exact hh.1 v h
  refine ⟨v,hn,?_⟩
  intro s
  obtain ⟨r,U,B,a,F,hs,hf,ha,hc,hv',hr,hw⟩ := hv s
  have hh := hf.1 v hv'
  simp only [← hw,hh.height c hc r hr]
  exact hh.matchHigh c hc r hr

end LeanLibrary.JuliaLevels
