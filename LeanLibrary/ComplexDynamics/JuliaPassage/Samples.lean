module

public import LeanLibrary.ComplexDynamics.RayCutTest.Result

/-! Moving-cut test for paths approaching the cusp Julia set. -/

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

/-- Upper compact convergence. A subsequence of every sample converges
to a point of the prescribed set. -/
def near (P : ℕ → J → ℂ) (S : Set ℂ) : Prop :=
  ∀ d : ℕ → ℕ, Tendsto d atTop atTop → ∀ t : ℕ → J,
    ∃ (l : ℕ → ℕ) (z : ℂ), Tendsto l atTop atTop ∧ z ∈ S ∧
      Tendsto (fun n => P (d (l n)) (t (l n))) atTop (𝓝 z)

theorem near.uniform (hp : near P S) {F : ℕ → ℂ → Prop}
    (h : ∀ (d : ℕ → ℕ), Tendsto d atTop atTop → ∀ z ∈ S, ∀ v : ℕ → ℂ,
      Tendsto v atTop (𝓝 z) → ∀ᶠ i in atTop, F (d i) (v i)) :
    ∀ᶠ n in atTop, ∀ t, F n (P n t) := by
  by_contra hn
  obtain ⟨d,hd,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hf
  choose t ht using hf
  obtain ⟨l,z,hl,hz,hv⟩ := hp d hd.tendsto_atTop t
  obtain ⟨i,hi⟩ := (h _ (hd.tendsto_atTop.comp hl) z hz _ hv).exists
  exact ht _ hi

theorem on_disk {F : ℕ → ℂ → Prop}
    (h : ∀ l : ℕ → ℕ, Tendsto l atTop atTop → ∀ z : ℂ, ‖z‖ ≤ R → ∀ v : ℕ → ℂ,
      Tendsto v atTop (𝓝 z) → ∀ᶠ n in atTop, F (l n) (v n)) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R → F n z := by
  by_contra hn
  obtain ⟨d,hd,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hf
  choose v hv he using hf
  obtain ⟨z,hz,l,hl,ht⟩ := (isCompact_closedBall (0:ℂ) R).tendsto_subseq
    (x := v) (fun n => mem_closedBall_zero_iff.mpr (hv n))
  obtain ⟨i,hi⟩ := (h _ (hd.comp hl).tendsto_atTop z (mem_closedBall_zero_iff.mp hz) _ ht).exists
  exact he _ hi

theorem flip (hz : z ∈ frontier K) : -z ∈ frontier K := by
  have hh := filled_reflected (1/4) ((filled_compact _).isClosed.closure_subset hz.1)
  refine ⟨subset_closure hh,fun h => hz.2 ?_⟩
  have he := interior_reflected (filled_reflected (1/4)) h
  simpa using he

end LeanLibrary.JuliaPassage
