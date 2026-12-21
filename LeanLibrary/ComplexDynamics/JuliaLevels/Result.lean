module

public import LeanLibrary.ComplexDynamics.JuliaLevels.Level

/-! JuliaLevels — Result. -/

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

/-- Kapiamba (v1), Lemma 3.4, for continuous path images. The one-angle
condition on the high parts of iterates suffices. No prescribed convergence
rate of the phases or critical escape heights is used. -/
theorem local_collapse {V : Set ℂ}
    (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (h : Limit P S) (hc : ∀ᶠ n in atTop, Continuous (P n))
    (ha : ∀ᶠ n in atTop, along (plane (d n) (u n)) (P n))
    (hx : x ∈ S) (hv : V ∈ 𝓝 x) (ht : S ∩ V ⊆ tower t k) : S = {x} := by
  suffices hh : S.Subsingleton from hh.eq_singleton_of_mem hx
  obtain ⟨i,z,hz,r,hr,hi⟩ := maximal_level isOpen_interior
    (show (S ∩ interior V).Nonempty from ⟨x,hx,mem_interior_iff_mem_nhds.mpr hv⟩)
    ((inter_subset_inter_right S interior_subset).trans ht)
  by_contra hn
  obtain ⟨a,ha',b,hb,hne⟩ := Set.not_subsingleton_iff.mp hn
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ S, y ≠ z := by
    by_cases e : b = z
    · exact ⟨a,ha',e ▸ hne⟩
    exact ⟨b,hb,e⟩
  let R := min (dist y z / 2) r
  have hd' := dist_pos.mpr hy'
  obtain ⟨l,g,T,hl,hg,hT,hnt,hlim⟩ := h.clip_limit hc hz hy (r := R)
    (lt_min (half_pos hd') hr) ((min_le_left _ _).trans_lt (half_lt_self hd'))
  apply hnt.not_subsingleton
  refine single_level (k := i) (hd.comp hl) (hu.comp hl) hlim ?_ ?_ ?_
  · exact (hl.eventually hc).mono (fun n h' => h'.comp (hg n))
  · exact (hl.eventually ha).mono (fun n h' => along.compose h' (g n))
  · exact hT.trans ((inter_subset_inter_right S (closedBall_subset_closedBall
      (min_le_right _ _))).trans hi)

theorem ray_collapse {V : Set ℂ}
    (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (h : Limit P S) (hc : ∀ᶠ n in atTop, Continuous (P n))
    (ha : ∀ᶠ n in atTop, ∃ v, ∀ s, ∃ r, RepresentsRay (plane (d n) (u n)) v r (P n s))
    (hx : x ∈ S) (hv : V ∈ 𝓝 x) (ht : S ∩ V ⊆ tower t k) : S = {x} :=
  local_collapse hd hu h hc (ha.mono fun _ he => he.elim represented) hx hv ht

end LeanLibrary.JuliaLevels
