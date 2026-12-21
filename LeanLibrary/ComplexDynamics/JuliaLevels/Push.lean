module

public import LeanLibrary.ComplexDynamics.JuliaLevels.Paths

/-! JuliaLevels — Push. -/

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

def level (t : ℂ) (k : ℕ) : Set ℂ :=
  {z | ready t k z ∧ (lavaurs t)^[k] z ∈ frontier K}

def tower (t : ℂ) (k : ℕ) : Set ℂ := {z | ∃ i ≤ k, z ∈ level t i}

def pushed (P : ℕ → J → ℂ) (d : ℕ → ℕ) (u : ℕ → ℂ) (k : ℕ) (n : ℕ) (s : J) :=
  (pass (d n) (u n))^[k] (P n s)

theorem pushed_near (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (h : Limit P S) (hs : S ⊆ level t k) :
    near (pushed P d u k) (frontier K) := by
  intro b hb r
  obtain ⟨l,z,hl,hz,he⟩ := h.outer b hb r
  exact ⟨l,_,hl,(hs hz).2,LavaursCapture.iterates (hd.comp (hb.comp hl))
    (hu.comp (hb.comp hl)) he (hs hz).1⟩

theorem pushed_along {n : ℕ} (h : along (plane (d n) (u n)) (P n)) :
    along (plane (d n) (u n)) (pushed P d u k n) := by
  unfold pushed pass
  simpa only [iterate_mul] using h.forward ((d n+1)*k)

theorem pushed_cont {n : ℕ} (h : Continuous (P n)) :
    Continuous (pushed P d u k n) :=
  (((differentiable_quadraticMap _).continuous.iterate (d n+1)).iterate k).comp h

end LeanLibrary.JuliaLevels
