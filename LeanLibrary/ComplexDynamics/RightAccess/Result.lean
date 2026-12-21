module

public import LeanLibrary.ComplexDynamics.RightAccess.Reference

/-! RightAccess — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RightAccess

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}


open LeanLibrary.LeftRay LeanLibrary.RealPassage LeanLibrary.TransitGreen LeanLibrary.TransitOrigin LeanLibrary.FlightVariation
open LeanLibrary.ParameterRoots LeanLibrary.CuspInterior

open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.FlightTransport
open LeanLibrary.LiftedFamily LeanLibrary.CriticalShot LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate

variable {B : ℝ} {d : ℕ → ℕ} {v : ℕ → ℂ} {ρ : ℕ → ℝ}

/-- For the whole zero-ray segment any limit point on the cusp Julia set is
real. The heights need not converge, and can sample any part of the cut. -/
theorem real_contact {j : ℕ} (hj : ∀ᶠ n in atTop, free B n (start j n))
    (hd : Tendsto d atTop atTop) (hv : Tendsto v atTop (𝓝 z))
    (hz : ‖z‖ < B) (hb : ‖base‖ < B)
    (hr : ∀ᶠ n in atTop, start j (d n) ≤ ρ n)
    (hl : Tendsto (fun n => point (d n) (ρ n) (v n)) atTop (𝓝 w))
    (hw : w ∈ frontier (filled (1/4))) : w.im = 0 := by
  have hf : ∀ᶠ n in atTop, free B (d n) (ρ n) := by
    filter_upwards [hd.eventually hj,hr] with n hn hn'
    exact fun y hy => (hn y hy).trans_le hn'
  have hc : potential (1/4) w = 0 := potential_zero.mpr
    (by simpa only [(filled_compact _).isClosed.closure_eq] using hw.1 :
      w ∈ filled (1/4))
  have ha := continuous_green_pair.continuousAt.tendsto.comp
    ((to_cusp hd hv).prodMk_nhds hl)
  have ht : Tendsto ρ atTop (𝓝 0) := by
    rw [← hc]
    apply ha.congr'
    filter_upwards [hf,hv.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))]
      with i hi hi'
    exact upper_height (norm_one (α := ℂ)) (hi _ hi')
  exact (compare hd ht hf hv hz hb hl hw).1

/-- The lower endpoint stays in the interior in the limit, uniformly on
compact phase sets. -/
theorem inner_tip {j : ℕ} (hj : ∀ᶠ n in atTop, free B n (start j n))
    (hd : Tendsto d atTop atTop) (hv : Tendsto v atTop (𝓝 z))
    (hz : ‖z‖ < B) (hb : ‖base‖ < B)
    (hl : Tendsto (fun n => point (d n) (start j (d n)) (v n)) atTop (𝓝 w)) :
    w ∈ interior (filled (1/4)) := by
  have hf := hd.eventually hj
  have ha := (start_small j).comp hd
  have he : w ∈ filled (1/4) := by
    apply potential_zero.mp
    have h := continuous_green_pair.continuousAt.tendsto.comp ((to_cusp hd hv).prodMk_nhds hl)
    have h' := h.congr' (f₂ := start j ∘ d)
    refine tendsto_nhds_unique (h' ?_) ha
    filter_upwards [hf,hv.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))]
      with i hi hi'
    exact upper_height (norm_one (α := ℂ)) (hi _ hi')
  by_contra hn
  obtain ⟨_,s,hs,h⟩ := compare hd ha hf hv hz hb hl ⟨subset_closure he,hn⟩
  have hx := tendsto_nhds_unique h ((real_start_limit j).comp (hd.comp hs.tendsto_atTop))
  exact hn (hx.symm ▸ inside j)

end LeanLibrary.RightAccess
