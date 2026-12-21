module

public import LeanLibrary.ComplexDynamics.LavaursBoundary.Horizontal

/-! LavaursBoundary — Cluster. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursBoundary

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

/-- Interior data, with no assertion about local connectivity. -/
structure Sheet (t : ℂ) (k : ℕ) (F : ℂ → ℂ) : Prop where
  pos : 0 < k
  one : InjOn F half
  label : ∃ e, Lift ∅ t k 0 F e

theorem sheet (H : Profile d u θ k t 0 F) (hk : 0 < k)
    (hw : w ∈ half) (hr : ready t k (F w))
    (hθ : Tendsto (fun n => outAngle (d n) k (θ n)) atTop (𝓝 e)) : Sheet t k F := by
  obtain ⟨ha,hv⟩ := H.carries hw hr
  have he : ‖e‖ = 1 := tendsto_nhds_unique hθ.norm
    (tendsto_const_nhds.congr fun i => (norm_angle (H.unit i) _ _).symm)
  exact ⟨hk,injective H hk hw hr,e,he,H.analytic,fun _ hz => False.elim hz.1,
    ha,hv,fun _ h => outgoing H hr hw hθ h⟩

theorem Sheet.inside (H : Sheet t k F) (hw : w ∈ half) : F w ∈ basin := by
  obtain ⟨_,hl⟩ := H.label
  exact (hl.carries hw).1 0 H.pos

theorem Sheet.inverse (H : Sheet t k F) (hw : w ∈ half) (hv : ∀ i, v i ∈ half)
    (hf : Tendsto (F ∘ v) atTop (𝓝 (F w))) : Tendsto v atTop (𝓝 w) := by
  obtain ⟨_,hl⟩ := H.label
  have hn := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hl.analytic w hw)).mp
    ⟨half,half_open.mem_nhds hw,H.one⟩
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hu
  have hm : F '' (U ∩ half) ∈ 𝓝 (F w) := by
    rw [← (hl.analytic w hw).hasStrictDerivAt.map_nhds_eq hn]
    exact mem_map.mpr (mem_of_superset (inter_mem hu (half_open.mem_nhds hw))
      (subset_preimage_image F _))
  filter_upwards [hf.eventually hm] with i hi
  obtain ⟨z,hz,he⟩ := hi
  exact H.one hz.2 (hv i) he ▸ hz.1

theorem Sheet.classify (H : Sheet t k F) (hv : ∀ i, v i ∈ half)
    (hf : Tendsto (F ∘ v) atTop (𝓝 x))
    (he : ∀ z ∈ half, ¬ Tendsto v atTop (𝓝 z)) : x ∈ tower t k := by
  obtain ⟨_,hl⟩ := H.label
  have hbad : x ∉ escaping t k := by
    intro hx
    obtain ⟨z,hz,rfl⟩ := closed_above hl H.one le_rfl hx
      (mem_closure_of_tendsto hf (Eventually.of_forall fun i => mem_image_of_mem _ (hv i)))
    exact he z hz (H.inverse hz hv hf)
  classical
  have hn : ∃ j, (lavaurs t)^[j] x ∉ basin ∧ j ≤ k := by
    by_contra! h
    have hr : ready t k x := fun i hi => by_contra fun a => (h i a).not_ge hi.le
    have h₁ : (lavaurs t)^[k] x ∉ basin := by
      intro hx
      have hh := (ready_open t k).2.continuousOn.continuousAt
        ((ready_open t k).1.mem_nhds hr)
      obtain ⟨i,hi⟩ := ((hh.tendsto.comp hf).eventually
        (show ∀ᶠ z in 𝓝 ((lavaurs t)^[k] x), z ∈ basin from
          interior_basin ▸ isOpen_interior.mem_nhds (interior_basin.symm ▸ hx))).exists
      exact (hl.carries (hv i)).2.ne' (potential_zero.mpr (stays_filled hi))
    exact (h k h₁).false
  let j := Nat.find hn
  obtain ⟨hb,hk⟩ := Nat.find_spec hn
  have hr : ready t j x := fun i hi => by_contra fun a => Nat.find_min hn hi ⟨a,hi.le.trans hk⟩
  refine ⟨j,hk,hr,?_,by rw [interior_basin];exact hb⟩
  rcases hk.eq_or_lt with h|h
  · have hr' : ready t k x := h ▸ hr
    have hp : 0 ≤ value t k x := Polynomial.dynamicalGreen_nonneg (by simp) _
    have hz : value t k x = 0 := hp.eq_of_not_lt (fun hh => hbad ⟨hr',hh⟩) |>.symm
    rw [show j = k from h]
    exact subset_closure (potential_zero.mp hz)
  · have hh := (ready_open t j).2.continuousOn.continuousAt
      ((ready_open t j).1.mem_nhds hr)
    exact mem_closure_of_tendsto (hh.tendsto.comp hf) (Eventually.of_forall fun i =>
      stays_filled ((hl.carries (hv i)).1 j h))

end LeanLibrary.LavaursBoundary
