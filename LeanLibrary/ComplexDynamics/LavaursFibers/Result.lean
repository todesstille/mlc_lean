module

public import LeanLibrary.ComplexDynamics.LavaursFibers.Incoming

/-! LavaursFibers — Result. -/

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

theorem single (t : ℂ) : countableFibers (lavaurs t) basin := by
  intro b
  let A := {z ∈ (univ : Set ℂ) | trace z = b}
  have hh : A.Countable := trace_countableFibers b
  have hc := incoming_fibers.preimage (hh.preimage (add_right_injective t))
  apply hc.mono
  intro w hw
  exact ⟨hw.1,mem_univ _,hw.2⟩

theorem repeated (t : ℂ) (k : ℕ) :
    countableFibers ((lavaurs t)^[k]) {z | ready t k z} := by
  induction k with
  | zero =>
    intro y
    exact (countable_singleton y).mono (fun z hz => hz.2)
  | succ k ih =>
    intro y
    refine (ih.preimage (single t y)).mono ?_
    intro z hz
    refine ⟨fun i hi => hz.1 i (by omega),hz.1 k (by omega),?_⟩
    exact (iterate_succ_apply' (lavaurs t) k z).symm.trans hz.2

theorem discrete (t : ℂ) (k : ℕ) (b : ℂ) :
    IsDiscrete {z | ready t k z ∧ (lavaurs t)^[k] z = b} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨ho,hd⟩ := ready_open t k
  rcases (hd.analyticOnNhd ho x hx.1).eventually_eq_or_eventually_ne
      (analyticAt_const (v := b)) with he|he
  · have hm := ho.mem_nhds (show x ∈ {z | ready t k z} from hx.1)
    have h := (repeated t k b).dense_compl ℂ
    obtain ⟨z,⟨hz,hz'⟩,hne⟩ := mem_closure_iff_nhds.mp (h x) _ (inter_mem hm he)
    exact False.elim (hne ⟨hz,hz'⟩)
  · obtain ⟨U,hU,ho',hm⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
    refine ⟨U,ho',Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hm,hx⟩)⟩
    intro y hy
    by_contra hh
    exact hU hy.1 hh hy.2.2

end LeanLibrary.LavaursFibers
