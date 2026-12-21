module

public import LeanLibrary.ComplexDynamics.JuliaPassage.Samples

/-! JuliaPassage — Tip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JuliaPassage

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
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {u v w : ℕ → ℂ} {x y z : ℂ}
variable {R B : ℝ} {j : ℕ} {S : Set ℂ}

structure Setup (j : ℕ) (R B : ℝ) : Prop where
  hb : ‖base‖ < R
  hr : R < B
  cut : ∀ᶠ n in atTop, free B n (start j n)

theorem Setup.inner (h : Setup j R B) (hd : Tendsto d atTop atTop)
    (hu : Tendsto u atTop (𝓝 x)) (hx : x ∈ frontier K) :
    ∀ᶠ i in atTop, ∀ z : ℂ, ‖z‖ ≤ R → u i ≠ point (d i) (start j (d i)) z := by
  apply on_disk
  intro l hl z hz v hv
  by_contra hn
  obtain ⟨s,hs,he⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at he
  apply hx.2
  exact inner_tip h.cut ((hd.comp hl).comp hs.tendsto_atTop)
    (hv.comp hs.tendsto_atTop) (hz.trans_lt h.hr) (h.hb.trans h.hr)
    (((hu.comp hl).comp hs.tendsto_atTop).congr he)

theorem Setup.endpt (h : Setup j R B) (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 x))
    (hx : x ∈ frontier K) (hi : x.im ≠ 0) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ∀ r, start j (d n) ≤ r → u n ≠ point (d n) r z := by
  apply on_disk
  intro l hl z hz v hv
  by_contra hn
  obtain ⟨s,hs,he⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at he
  choose r hr he' using he
  exact hi (real_contact h.cut ((hd.comp hl).comp hs.tendsto_atTop)
    (hv.comp hs.tendsto_atTop) (hz.trans_lt h.hr) (h.hb.trans h.hr)
    (Eventually.of_forall hr) ((hu.comp (hl.comp hs.tendsto_atTop)).congr he') hx)

theorem Setup.tip (h : Setup j R B) (hd : Tendsto d atTop atTop) (hp : near P (frontier K)) :
    ∀ᶠ n in atTop, ∀ t, ∀ z : ℂ, ‖z‖ ≤ R → misses (P n t) (point (d n) (start j (d n)) z) := by
  apply hp.uniform (F := fun n x => ∀ z : ℂ, ‖z‖ ≤ R → misses x (point (d n) (start j (d n)) z))
  intro e he x hx u hu
  filter_upwards [h.inner (hd.comp he) hu hx,h.inner (hd.comp he) hu.neg (flip hx)] with i hi hi'
  intro z hz
  exact ⟨hi _ hz,fun e => hi' _ hz (by simp [e])⟩

theorem Setup.edge (h : Setup j R B) (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 x))
    (hx : x ∈ frontier K) (hi : x.im ≠ 0) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ∀ r, start j (d n) ≤ r → misses (u n) (point (d n) r z) := by
  filter_upwards [h.endpt hd hu hx hi,h.endpt hd hu.neg (flip hx) (by simpa using hi)] with i he he'
  intro z hz r hr
  exact ⟨he _ hz _ hr,fun e => he' _ hz _ hr (by simp [e])⟩

end LeanLibrary.JuliaPassage
