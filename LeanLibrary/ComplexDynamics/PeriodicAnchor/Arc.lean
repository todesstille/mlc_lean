module

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Result

/-! Compact arcs on the backward orbit of a periodic access. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicAnchor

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

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

open LeanLibrary.MarkedProjection LeanLibrary.HornRamification
open LeanLibrary.TransitTranslation LeanLibrary.QuadraticShot
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
variable {d' : ℕ → ℕ} {u' : ℕ → ℂ}

open LeanLibrary.CanonicalRayCharts LeanLibrary.RepellingAccess

def speed (v : J) : ℝ := (v:ℝ)/(1-v)

theorem speed_nonneg (v : J) : 0 ≤ speed v :=
  div_nonneg v.2.1 (sub_nonneg.mpr v.2.2)

theorem speed_tends : Tendsto speed (𝓝[≠] (1 : J)) atTop := by
  have hh : Tendsto (fun v : J => 1-(v:ℝ)) (𝓝[≠] (1:J)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous (fun v : J => 1-(v:ℝ)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := ({1} : Set J)ᶜ) (h.tendsto 1)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact sub_pos.mpr (lt_of_le_of_ne v.2.2 (unitInterval.coe_ne_one.mpr hv))
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [hh.inv_tendsto_nhdsGT_zero.eventually (eventually_ge_atTop (b+1)),
    self_mem_nhdsWithin] with v hv h
  have hn := sub_ne_zero.mpr (unitInterval.coe_ne_one.mpr (show v ≠ 1 from h)).symm
  have he : speed v = (1-(v:ℝ))⁻¹-1 := by unfold speed; field_simp; ring
  rw [he]
  exact (le_sub_iff_add_le.mpr hv)

def arc (F : ℂ → ℂ) (x : ℂ) (v : J) :=
  if v = 1 then x else E F (speed v : ℂ)

theorem arc_zero (F : ℂ → ℂ) (x : ℂ) : arc F x 0 = E F 0 := by simp [arc,speed]

theorem arc_one (F : ℂ → ℂ) (x : ℂ) : arc F x 1 = x := ite_eq_left rfl

theorem arc_continuous (H : Extension F x) : Continuous (arc F x) := by
  apply continuous_iff_continuousAt.2
  intro v
  by_cases hv : v = 1
  · subst v
    apply continuousWithinAt_compl_self.mp
    rw [ContinuousWithinAt,arc_one]
    apply ((real_infinity H).comp speed_tends).congr'
    filter_upwards [speed_tends.eventually (eventually_gt_atTop 0),
      self_mem_nhdsWithin] with u hu he
    rw [arc,ite_eq_right (show u ≠ 1 from he),H.same (real_half hu)]
    rfl
  have hc : ContinuousAt (fun v : J => (speed v : ℂ)) v :=
    continuous_ofReal.continuousAt.comp (continuous_subtype_val.continuousAt.div
      (continuousAt_const.sub continuous_subtype_val.continuousAt)
      (sub_ne_zero.mpr (unitInterval.coe_ne_one.mpr hv).symm))
  have hd : ContinuousAt (fun v : J => E F (speed v : ℂ)) v :=
    (Filter.Tendsto.comp (H.regular _ (real_edge (speed_nonneg v))) <|
      tendsto_nhdsWithin_iff.mpr ⟨hc,Eventually.of_forall (fun u => real_edge (speed_nonneg u))⟩)
  exact hd.congr (eventually_ne_nhds hv |>.mono fun u hu => (ite_eq_right hu).symm)

end LeanLibrary.PeriodicAnchor
