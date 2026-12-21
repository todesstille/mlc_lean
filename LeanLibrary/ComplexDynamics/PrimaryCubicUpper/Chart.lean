module

public import LeanLibrary.ComplexDynamics.PrimaryPhaseBounds.Result

/-! The cubic bound on the full primary closed wake. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryCubicUpper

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

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

open LeanLibrary.PhaseTargets LeanLibrary.CuspMirror LeanLibrary.MirrorLine
open LeanLibrary.LogarithmicRotation LeanLibrary.PrimaryExitLimit
open LeanLibrary.HyperbolicComponents
open scoped ComplexConjugate
variable {B a : ℝ} {D p n : ℕ}
open LeanLibrary.CriticalShot LeanLibrary.LiftedFamily

open LeanLibrary.PrimaryPhaseBounds

open LeanLibrary.PrimaryPhaseBounds

theorem open_chart (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, IsOpen (plane n '' ball 0 B) ∧ IsClosed (plane n '' closedBall 0 B) := by
  filter_upwards [OuterBridge.physical B,angle_small B one_pos] with i hi ha
  have hr : AnalyticOnNhd ℂ (plane i) (ball 0 B) := by
    intro x hx
    have hc := (turn_jet.1 _ (mem_univ _)).comp (ha x (ball_subset_closedBall hx)).2
    have hg : AnalyticAt ℂ CardioidPortrait.cardioidParam (turn (angle i x)) := by
      unfold CardioidPortrait.cardioidParam
      fun_prop
    exact hg.comp (f := turn ∘ angle i) hc
  refine ⟨?_,((isCompact_closedBall _ _).image_of_continuousOn hi.2).isClosed⟩
  rcases hr.is_constant_or_isOpen isPreconnected_ball with ⟨w,hw⟩|ho
  · have hh : ((B/2:ℝ):ℂ) ∈ ball 0 B := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hB)]
      exact half_lt_self hB
    have hz : (0:ℂ) ∈ ball 0 B := mem_ball_self hB
    exact False.elim ((ofReal_ne_zero.mpr (half_pos hB).ne') (hi.1
      (ball_subset_closedBall hh) (ball_subset_closedBall hz)
      ((hw _ hh).trans (hw _ hz).symm)))
  exact ho _ (Subset.refl _) isOpen_ball

theorem crossing {S : Set ℂ} (hc : IsPreconnected S)
    (ho : IsOpen (plane n '' ball 0 B)) (hk : IsClosed (plane n '' closedBall 0 B))
    (hi : (S ∩ (plane n '' ball 0 B)).Nonempty)
    (hm : ∀ z : ℂ, ‖z‖ = B → plane n z ∉ S) :
    S ⊆ plane n '' ball 0 B := by
  have he : S ⊆ plane n '' ball 0 B ∪ (plane n '' closedBall 0 B)ᶜ := by
    intro x hx
    by_cases h : x ∈ plane n '' closedBall 0 B
    · obtain ⟨z,hz,rfl⟩ := h
      have hh := (mem_closedBall_zero_iff.mp hz).lt_of_ne (fun e => hm z e hx)
      exact Or.inl ⟨z,mem_ball_zero_iff.mpr hh,rfl⟩
    exact Or.inr h
  intro x hx
  rcases he hx with hh|hh
  · exact hh
  obtain ⟨y,_,hy,hy'⟩ := hc _ _ ho hk.isOpen_compl he hi ⟨x,hx,hh⟩
  exact False.elim (hy' (image_mono ball_subset_closedBall hy))

theorem travel {e : ℂ} {b : ℝ} (hn : ‖e‖ = 1) (ha : 0 < a) (hb : a ≤ b)
    (ho : IsOpen (plane n '' ball 0 B)) (hk : IsClosed (plane n '' closedBall 0 B))
    (hi : parameterRay e a ∈ plane n '' ball 0 B)
    (hm : ∀ t ∈ Icc a b, ∀ z : ℂ, ‖z‖ = B → plane n z ≠ parameterRay e t) :
    MapsTo (parameterRay e) (Icc a b) (plane n '' ball 0 B) := by
  have hc := isPreconnected_Icc.image _ ((parameter_ray_continuous hn).mono
    (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1))
  apply mapsTo_iff_image_subset.mpr
  apply crossing hc ho hk ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr hb),hi⟩
  rintro z hz ⟨t,ht,he⟩
  exact hm t ht z hz he.symm

end LeanLibrary.PrimaryCubicUpper
