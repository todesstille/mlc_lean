module

public import LeanLibrary.ComplexDynamics.BottcherWindow.Propagation

/-! BottcherWindow — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BottcherWindow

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

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

/-- Once a single marked point belongs to the domain of the k-fold
Lavaurs iterate the whole half-plane maps into one escape component. -/
theorem Profile.carries (H : Profile d u θ k t h F) (hw : w ∈ half)
    (hr : ready t k (F w)) :
    MapsTo F half (escaping t k) ∧ ∀ z ∈ half, value t k (F z) = h + z.re := by
  have he := H.ready_all hw hr (le_refl k)
  have hv := fun z hz => H.final_value hz (he z hz)
  refine ⟨fun z hz => ⟨he z hz,?_⟩,hv⟩
  rw [hv z hz]
  exact add_pos_of_nonneg_of_pos H.nonnegative hz

theorem Profile.place (H : Profile d u θ k t h F) (hv : Tendsto v atTop (𝓝 x))
    (hr : ready t k x) (hh : h < value t k x)
    (ha : ∀ᶠ n in atTop, potential (plane (d n) (u n)) 0 <
      potential (plane (d n) (u n)) (v n) →
      v n = upperRay (plane (d n) (u n)) (θ n) (potential (plane (d n) (u n)) (v n))) :
    F ((value t k x - h : ℝ) : ℂ) = x := by
  have ht := height_limit H.times H.phases hv hr
  have h₀ : ((value t k x - h : ℝ) : ℂ) ∈ half := by
    change 0 < (↑(value t k x - h) : ℂ).re
    rw [ofReal_re]; exact sub_pos.mpr hh
  have hu := H.moving h₀ (continuous_ofReal.continuousAt.tendsto.comp (ht.sub H.critical))
  apply tendsto_nhds_unique hu
  refine hv.congr' ?_
  filter_upwards [H.critical.eventually_lt ht hh,ha] with n hn he
  simp only [frame,Function.comp_apply,TransitWindow.height,← mul_sub]
  rw [real_point _ _ (pos_factor _ _)]
  exact he ((mul_lt_mul_iff_right₀ (pos_factor _ _)).mp hn)

theorem Profile.component (H : Profile d u θ k t h F) (hw : w ∈ half)
    (hr : ready t k (F w)) :
    F '' half ⊆ connectedComponentIn (escaping t k) (F w) := by
  exact (half_convex.isPreconnected.image F H.analytic.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hw) (H.carries hw hr).1.image_subset

end LeanLibrary.BottcherWindow
