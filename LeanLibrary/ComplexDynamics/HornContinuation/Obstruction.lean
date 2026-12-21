module

public import LeanLibrary.ComplexDynamics.HornNormalization.Result

/-! Bounded continuations of the horn map and nontriviality on the upper end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornContinuation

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


open LeanLibrary.TransitTranslation LeanLibrary.TransitBounds LeanLibrary.CriticalShot
open LeanLibrary.TransitEnds LeanLibrary.TransitStrip
open LeanLibrary.RealPassage LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
open LeanLibrary.QuadraticShot
variable {R : ℝ}

open LeanLibrary.HornNormalization

variable {S : Set ℂ}

theorem avoids_base : base ∉ region := by
  intro h
  have hp := positive_line (show base.im = -Real.pi by simp [base,kappa];ring)
  have he : green base = 0 := by
    rw [green,at_cusp]
    exact potential_zero.mpr (stays_filled h)
  exact hp.ne' he

theorem bounded_closure (hs : IsPreconnected S) (hr : S ⊆ region)
    (hu : ∀ w ∈ S, ‖horn w‖ ≤ a) : closure S ⊆ region := by
  have hi : closure (trace '' S) ⊆ basin := by
    apply IncomingCompactness.compact (hs.image _ continuous_trace.continuousOn)
      (image_subset_iff.mpr hr) (a := a + 1)
    rintro _ ⟨w,hw,rfl⟩
    rw [show coord (trace w) = horn w + 1 by rw [horn,sub_add_cancel]]
    exact (norm_add_le _ _).trans (by rw [norm_one]; exact add_le_add_left (hu w hw) _)
  exact fun _ hx => hi ((image_closure_subset_closure_image continuous_trace)
    (mem_image_of_mem _ hx))

theorem closure_component {S : Set ℂ} (ht : t ∈ S) :
    closure (connectedComponentIn S t) ∩ S ⊆ connectedComponentIn S t := by
  let V := connectedComponentIn S t
  intro y hy
  have hh : IsPreconnected (insert y V) := by
    apply (isPreconnected_connectedComponentIn (F := S) (x := t)).subset_closure
      (subset_insert _ _)
    exact insert_subset hy.1 subset_closure
  exact hh.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn ht))
    (insert_subset hy.2 (connectedComponentIn_subset _ _)) (mem_insert y _)

/-- Every branch has a singularity inside any disk also containing the escaping reference. -/
theorem obstruction (ht : t ∈ region) (hz : t ∈ ball z r) (ha : base ∈ ball z r)
    (hf : AnalyticOnNhd ℂ F (ball z r)) (hb : ∀ s ∈ ball z r, ‖F s‖ ≤ a) :
    ¬ horn =ᶠ[𝓝 t] F := by
  intro he
  let U := region ∩ ball z r
  let V := connectedComponentIn U t
  have hu : t ∈ U := ⟨ht,hz⟩
  have hv : t ∈ V := mem_connectedComponentIn hu
  have hs : V ⊆ U := connectedComponentIn_subset _ _
  have ho : IsOpen V := (region_open.inter isOpen_ball).connectedComponentIn
  have hc : IsPreconnected V := isPreconnected_connectedComponentIn
  have heq : EqOn horn F V :=
    (HornNormalization.analytic.mono (hs.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
      (hf.mono (hs.trans inter_subset_right)) hc hv he
  have hh : closure V ⊆ region :=
    bounded_closure hc (hs.trans inter_subset_left) (a := a) fun w hw => by
      rw [heq hw]; exact hb w (hs hw).2
  have ht' : ball z r ⊆ V := isPreconnected_ball.subset_of_closure_inter_subset ho ⟨t,hz,hv⟩
    fun _ h => closure_component hu ⟨h.1,hh h.1,h.2⟩
  exact avoids_base (hs (ht' ha)).1

theorem not_identity (ht : t ∈ region) : ¬ horn =ᶠ[𝓝 t] id := by
  let r := ‖t‖ + ‖base‖ + 1
  refine obstruction ht (mem_ball_zero_iff.mpr (show ‖t‖ < r by
    dsimp [r]; linarith [norm_nonneg base])) (mem_ball_zero_iff.mpr (by
    dsimp [r]; linarith [norm_nonneg t])) analyticOnNhd_id (a := r) ?_
  exact fun _ h => (mem_ball_zero_iff.mp h).le

end LeanLibrary.HornContinuation
