module

public import LeanLibrary.ComplexDynamics.TransitWindow.Window

/-! TransitWindow — Density. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitWindow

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

open LeanLibrary.JuliaLevels

variable {m M i : ℕ} {a b : ℝ} {v : ℕ → ℂ}

theorem Window.closure_or_point (h : Window d u P m M a b) (hd : Tendsto d atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) (hl : Limit P S)
    (hc : ∀ᶠ n in atTop, Continuous (P n))
    (ha : ∀ᶠ n in atTop, along (plane (d n) (u n)) (P n)) :
    S ⊆ closure (S ∩ visible t m M a b) ∨ ∃ x ∈ tower t M, S = {x} := by
  by_cases hh : S ⊆ closure (S ∩ visible t m M a b)
  · exact Or.inl hh
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hh
  let V := (closure (S ∩ visible t m M a b))ᶜ
  have hev : V ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx'
  have he : S ∩ V ⊆ tower t M := fun y hy =>
    (h.classify hd hu hl hy.1).resolve_right (fun hv =>
      hy.2 (subset_closure ⟨hy.1,hv⟩))
  exact Or.inr ⟨x,he ⟨hx,hx'⟩,local_collapse hd hu hl hc ha hx hev he⟩

theorem Window.closure (h : Window d u P m M a b) (hd : Tendsto d atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) (hl : Limit P S)
    (hc : ∀ᶠ n in atTop, Continuous (P n))
    (ha : ∀ᶠ n in atTop, along (plane (d n) (u n)) (P n))
    (hn : S.Nontrivial ∨ (S ∩ visible t m M a b).Nonempty) :
    S ⊆ closure (S ∩ visible t m M a b) := by
  rcases h.closure_or_point hd hu hl hc ha with he | ⟨x,_,he⟩
  · exact he
  subst S
  rcases hn with hn|⟨y,hx,hy⟩
  · exact False.elim (hn.not_subsingleton (subsingleton_singleton))
  · have hh : y = x := hx
    subst y
    exact singleton_subset_iff.mpr (subset_closure ⟨mem_singleton _,hy⟩)

end LeanLibrary.TransitWindow
