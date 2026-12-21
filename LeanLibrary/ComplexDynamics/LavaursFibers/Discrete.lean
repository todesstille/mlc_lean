module

public import LeanLibrary.ComplexDynamics.JuliaPassage.Result

/-! Countable fibers on individual domains in Kapiamba (v1), Lemma 3.4. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursFibers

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

/-- A countable inverse image is enough even at a ramified value. -/
def countableFibers (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ y, {x ∈ S | f x = y}.Countable

theorem countableFibers.preimage (hf : countableFibers f S) {A : Set ℂ} (ha : A.Countable) :
    {x ∈ S | f x ∈ A}.Countable := by
  have hh : (⋃ y ∈ A, {x ∈ S | f x = y}).Countable := ha.biUnion (fun y _ => hf y)
  apply hh.mono
  intro x hx
  exact mem_iUnion.mpr ⟨f x,mem_iUnion.mpr ⟨hx.2,hx.1,rfl⟩⟩

theorem isolated (ha : AnalyticOnNhd ℂ f S) (hs : IsPreconnected S)
    (hn : ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y) : countableFibers f S := by
  intro b
  apply IsLindelof.of_coe.countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  rcases (ha x hx.1).eventually_eq_or_eventually_ne
      (analyticAt_const (v := b)) with he|he
  · have hh := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hs hx.1 he
    obtain ⟨u,hu,v,hv,hn'⟩ := hn
    exact False.elim (hn' ((hh hu).trans (hh hv).symm))
  · obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
    refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hm,hx⟩)⟩
    intro y hy
    by_contra hh
    exact hU hy.1 hh hy.2.2

theorem first_entire : AnalyticOnNhd ℂ trace univ := by
  have he : trace = visit 1 := funext fun t => (critical_value t).symm
  rw [he]
  exact (holomorphic 1).mono (fun t _ => initial t)

theorem varies : trace base ≠ trace (base+1) := by
  intro h
  have h₀ : green base = green (base+1) := congrArg (potential (param 0)) h
  linarith [positive_shift base,positive_line on_real_line]

theorem trace_countableFibers : countableFibers trace univ :=
  isolated first_entire isPreconnected_univ ⟨_,mem_univ _,_,mem_univ _,varies⟩

theorem quad_countableFibers : countableFibers Q univ := by
  apply isolated ((differentiable_quadraticMap _).differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ
  exact ⟨0,mem_univ _,1,mem_univ _,by norm_num [quadraticMap]⟩

end LeanLibrary.LavaursFibers
