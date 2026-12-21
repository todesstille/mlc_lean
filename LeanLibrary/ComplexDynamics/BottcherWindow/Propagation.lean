module

public import LeanLibrary.ComplexDynamics.BottcherWindow.Profile

/-! BottcherWindow — Propagation. -/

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

variable (H : Profile d u θ k t h F)
include H

theorem Profile.scaled (hw : w ∈ half) :
    Tendsto (fun n => height (d n) (u n) k (frame d u θ k n w))
      atTop (𝓝 (h+w.re)) := by
  apply (H.critical.add_const w.re).congr
  intro i
  simp only [frame,TransitWindow.height,energy (H.unit i) (pos_factor _ _) hw,mul_add,
    mul_div_cancel₀ _ (pos_factor _ _).ne']

theorem Profile.final_value (hw : w ∈ half) (hr : ready t k (F w)) :
    value t k (F w) = h+w.re :=
  tendsto_nhds_unique (height_limit H.times H.phases (H.point hw) hr) (H.scaled hw)

theorem Profile.before (hw : w ∈ half) (hj : j < k) (hr : ready t j (F w)) :
    (lavaurs t)^[j] (F w) ∈ K := by
  apply potential_zero.mp
  have hh : 0 ≤ value t j (F w) := Polynomial.dynamicalGreen_nonneg (by simp) _
  by_contra hn
  have ha := height_limit H.times H.phases (H.point hw) hr
  have ht := gap H.times hj ha (hh.lt_of_ne (Ne.symm hn))
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually (eventually_gt_atTop (h+w.re+1))).and
    ((H.scaled hw).eventually (gt_mem_nhds (lt_add_one _)))).exists
  exact (not_lt_of_ge (le_of_lt hi)) hi'

theorem Profile.ready_all (hw : w ∈ half) (hr : ready t k (F w)) (hj : j ≤ k) :
    ∀ z ∈ half, ready t j (F z) := by
  induction j with
  | zero => exact fun _ _ i hi => False.elim (Nat.not_lt_zero i hi)
  | succ j ih =>
    have hp := ih (Nat.le_of_succ_le hj)
    let G := (lavaurs t)^[j] ∘ F
    have hg : AnalyticOnNhd ℂ G half :=
      ((ready_open t j).2.analyticOnNhd (ready_open t j).1).comp
        H.analytic (fun z hz => hp z hz)
    have hi : MapsTo G half K := fun z hz => H.before hz hj (hp z hz)
    have hm : G w ∈ interior K := interior_basin.symm ▸ hr j hj
    have hh : MapsTo G half (interior K) := by
      rcases hg.is_constant_or_isOpen half_convex.isPreconnected with ⟨b,hb⟩|ho
      · intro z hz
        rw [(hb z hz).trans (hb w hw).symm]; exact hm
      · have ho' := ho half (Subset.refl _) half_open
        exact fun z hz => mem_interior_iff_mem_nhds.mpr (mem_of_superset
          (ho'.mem_nhds (mem_image_of_mem G hz)) hi.image_subset)
    intro z hz i hlt
    rcases (Nat.le_of_lt_succ hlt).eq_or_lt with h'|h'
    · subst i; rw [← interior_basin]; exact hh hz
    · exact hp z hz _ h'

end LeanLibrary.BottcherWindow
