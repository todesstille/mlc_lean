module

public import LeanLibrary.ComplexDynamics.TransitFlip.Result

/-! Obstruction to a finite-depth middle crossing on a shifted transit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryExitLimit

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

local notation "J" => unitInterval
variable {P : ℕ → J → ℂ} {S : Set ℂ} {F : ℂ → ℂ} {M : ℕ}

theorem place (H : Primary d u t F)
    (ht : Tendsto (fun i => TransitWindow.factor (d i) 1 * α i) atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 w)) (he : w ∈ escaping t 1)
    (ha : ∀ᶠ i in atTop, ∃ a : ℝ, potential (plane (d i) (u i)) 0 < a ∧
      v i = upperRay (plane (d i) (u i)) (direction (α i)) a) :
    F ((value t 1 w:ℝ):ℂ) = w := by
  have hh := height_limit H.times H.phases hv he.1
  have hc : Continuous CuspChart.offset := by unfold CuspChart.offset;fun_prop
  have ht' := (hc.tendsto 0).comp ht
  have hu := (continuous_ofReal.continuousAt.tendsto.comp (hh.sub H.critical)).sub ht'
  rw [sub_zero,show CuspChart.offset 0 = 0 by simp [CuspChart.offset],sub_zero] at hu
  have hm := H.moving (show ((value t 1 w:ℝ):ℂ) ∈ half by simpa [half] using he.2) hu
  refine tendsto_nhds_unique hm (hv.congr' ?_)
  filter_upwards [ha] with i hi
  obtain ⟨a,hg,he'⟩ := hi
  simp only [frame,Function.comp_apply,TransitWindow.height,← mul_sub]
  rw [SmallAngularAccess.shift _ _ _ (pos_factor _ _),he',upper_height (direction_norm _) hg]

theorem value_continuous {k : ℕ} (hr : ready t k w) :
    ContinuousAt (value t k) w := by
  obtain ⟨ho,hd⟩ := ready_open t k
  have hi := (hd.differentiableAt (ho.mem_nhds hr)).continuousAt
  have he : ContinuousAt (fun z => ((1/4:ℂ),(lavaurs t)^[k] z)) w :=
    (continuousAt_const (y := (1/4:ℂ))).prodMk_nhds hi
  have h := continuous_green_pair.continuousAt.tendsto.comp he.tendsto
  simp only [comp_def] at h
  exact h

theorem zero_limit (H : Primary d u t F) (ht : Tendsto ρ atTop (𝓝 0))
    (hp : ∀ i, 0 < ρ i) : Tendsto (fun i => F (ρ i:ℂ)) atTop (𝓝 (1/2)) := by
  have he := (continuous_ofReal.tendsto 0).comp ht
  rw [ofReal_zero] at he
  have hu : Tendsto (fun i => (ρ i:ℂ)) atTop (𝓝[half] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall fun i => ?_⟩
    simpa [half] using hp i
  have hf := H.ends.1.finite _ (show (0:ℂ) ∈ edge by simp [edge])
  rw [H.ends.2] at hf
  exact hf.comp hu

theorem separated (H : Primary d u t F) (hr : ready t 1 w) (hg : value t 1 w = 0)
    (hs : w ∈ closure {z | z ∈ escaping t 1 ∧ F ((value t 1 z:ℝ):ℂ) = z}) :
    w = 1/2 := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hv := (value_continuous hr).tendsto.comp ht
  rw [hg] at hv
  have hf := zero_limit H hv (fun i => (hx i).1.2)
  exact tendsto_nhds_unique ht (hf.congr fun i => (hx i).2)

end LeanLibrary.PrimaryExitLimit
