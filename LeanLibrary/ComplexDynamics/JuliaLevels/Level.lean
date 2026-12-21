module

public import LeanLibrary.ComplexDynamics.JuliaLevels.Push

/-! JuliaLevels — Level. -/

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

theorem single_level (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (h : Limit P S) (hc : ∀ᶠ n in atTop, Continuous (P n))
    (ha : ∀ᶠ n in atTop, along (plane (d n) (u n)) (P n))
    (hs : S ⊆ level t k) : S.Subsingleton := by
  let L := (lavaurs t)^[k]
  have hl : ContinuousOn L S :=
    (ready_open t k).2.continuousOn.mono (fun _ hx => (hs hx).1)
  have he : (L '' S).Subsingleton := by
    refine JuliaPassage.collapse hd hu (pushed_near hd hu h hs)
      (hc.mono fun _ hc' => pushed_cont hc') ?_ (h.connected.image _ hl) ?_ ?_
    · intro i
      exact ha.mono fun _ h' => pushed_along h' i
    · rintro _ ⟨w,hw,rfl⟩
      exact (hs hw).2
    · rintro _ ⟨w,hw,rfl⟩
      obtain ⟨r,hr⟩ := h.attain w hw
      exact ⟨r,LavaursCapture.iterates hd hu hr (hs hw).1⟩
  intro x hx y hy
  have hd' : IsDiscrete S := by
    refine (LavaursFibers.discrete t k (L x)).mono ?_
    intro z hz
    exact ⟨(hs hz).1,he (mem_image_of_mem L hz) (mem_image_of_mem L hx)⟩
  exact h.connected.isDiscrete_iff_subsingleton.mp hd' hx hy

theorem maximal_level {V : Set ℂ} (hv : IsOpen V) (hne : (S ∩ V).Nonempty)
    (ht : S ∩ V ⊆ tower t k) :
    ∃ (i : ℕ) (x : ℂ), x ∈ S ∧ ∃ r > (0:ℝ), S ∩ closedBall x r ⊆ level t i := by
  classical
  let p (i : ℕ) := ∃ x ∈ S ∩ V, x ∈ level t i
  obtain ⟨a,ha⟩ := hne
  obtain ⟨m,hm,ha'⟩ := ht ha
  let i := Nat.findGreatest p k
  obtain ⟨x,hx,h⟩ := Nat.findGreatest_spec hm (show p m from ⟨a,ha,ha'⟩)
  have ho := hv.inter (ready_open t i).1
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (x := x) ⟨hx.2,h.1⟩)
  refine ⟨i,x,hx.1,r,hr,?_⟩
  intro z hz
  have hu := he hz.2
  obtain ⟨j,hj,hz'⟩ := ht ⟨hz.1,hu.1⟩
  have hji : j ≤ i := Nat.le_findGreatest hj (show p j from ⟨z,⟨hz.1,hu.1⟩,hz'⟩)
  rcases hji.eq_or_lt with he'|hlt
  · exact he' ▸ hz'
  · exfalso
    apply hz'.2.2
    rw [interior_basin]
    exact hu.2 j hlt

end LeanLibrary.JuliaLevels
