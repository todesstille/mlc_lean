module

public import LeanLibrary.ComplexDynamics.ReturnUniformization.Fill

/-! ReturnUniformization — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnUniformization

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

variable {S : Set ℂ}

theorem image_open (hf : AnalyticOnNhd ℂ F half) (hi : InjOn F half) :
    IsOpen (F '' half) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hn := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hf z hz)).mp
    ⟨half,half_open.mem_nhds hz,hi⟩
  rw [← (hf z hz).hasStrictDerivAt.map_nhds_eq hn]
  exact mem_map.mpr (mem_of_superset (half_open.mem_nhds hz) (subset_preimage_image F _))

theorem closed_above (H : Lift S t k h F e) (hi : InjOn F half) (hh : 0 ≤ h)
    (hx : x ∈ above t k h) (hl : x ∈ closure (F '' half)) : x ∈ F '' half := by
  have hg := (ready_open t k).2.analyticOnNhd (ready_open t k).1 x hx.1
  obtain ⟨r,hr,g,ha,hm,hs⟩ := section_at H.unit hh hg hx.2
  obtain ⟨_,hy,w,hw,rfl⟩ := mem_closure_iff_nhds.mp hl _ (ball_mem_nhds x hr)
  exact fill H.analytic hi H.unit hh (identifies H hh) isOpen_ball isPreconnected_ball
    ha hm hs hw hy (mem_ball_self hr)

theorem onto_component (H : Lift S t k h F e) (hi : InjOn F half) (hh : 0 ≤ h)
    (hw : w ∈ half) :
    BijOn F half (connectedComponentIn (above t k h) (F w)) := by
  have hm : MapsTo F half (above t k h) := by
    intro z hz
    refine ⟨(H.carries hz).1,?_⟩
    rw [H.potential z hz]; exact lt_add_of_pos_right _ hz
  have he := (half_convex.isPreconnected.image F H.analytic.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hw) hm.image_subset
  refine ⟨fun z hz => he (mem_image_of_mem _ hz),hi,?_⟩
  have hU : connectedComponentIn (above t k h) (F w) ⊆
      (F '' half) ∪ (closure (F '' half))ᶜ := by
    intro y hy
    by_cases h : y ∈ closure (F '' half)
    · exact Or.inl (closed_above H hi hh (connectedComponentIn_subset _ _ hy) h)
    exact Or.inr h
  rcases isPreconnected_connectedComponentIn.subset_or_subset (image_open H.analytic hi)
    isClosed_closure.isOpen_compl (disjoint_left.mpr fun _ h h' => h' (subset_closure h)) hU
    with h|h
  · exact h
  exact False.elim (h (he (mem_image_of_mem _ hw)) (subset_closure (mem_image_of_mem _ hw)))

theorem uniformize (H : Profile d u θ k t h F) (hk : 0 < k)
    (hw : w ∈ half) (hr : ready t k (F w))
    (hθ : Tendsto (fun n => outAngle (d n) k (θ n)) atTop (𝓝 e)) :
    BijOn F half (connectedComponentIn (above t k h) (F w)) ∧
      EqOn ((lavaurs t)^[k] ∘ F) (output e h) half := by
  obtain ⟨ha,hv⟩ := H.carries hw hr
  have he : ‖e‖ = 1 := tendsto_nhds_unique hθ.norm
    (tendsto_const_nhds.congr fun i => (norm_angle (H.unit i) _ _).symm)
  have hl : Lift ∅ t k h F e :=
    ⟨he,H.analytic,fun _ hz => False.elim hz.1,ha,hv,fun _ h => outgoing H hr hw hθ h⟩
  exact ⟨onto_component hl (injective H hk hw hr) H.nonnegative hw,
    identifies hl H.nonnegative⟩

end LeanLibrary.ReturnUniformization
