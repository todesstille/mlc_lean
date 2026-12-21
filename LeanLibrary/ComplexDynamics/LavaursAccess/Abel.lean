module

public import LeanLibrary.ComplexDynamics.LavaursAccess.Tract

/-! LavaursAccess — Abel. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursAccess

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

theorem price (hw : 1 < (recPos w k).re) (hn : 4 ≤ n) :
    dist (coord w) (Δ w (n+k)) ≤ 2*‖Δ w (4+k)‖*(2/(n:ℝ)) := by
  have hh : w ∈ basin := ⟨k,hw⟩
  apply le_of_tendsto (((IncomingCompactness.converges hh).comp (tendsto_add_atTop_nat k)).dist
    tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop n] with i hi
  rw [dist_eq_norm]
  exact (gap_tail hw hn hi).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) (by positivity))

theorem uniform_gap : TendstoLocallyUniformlyOn (fun n z => Δ z n) coord atTop basin := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  obtain ⟨k,hk⟩ := show ∃ k, 1 < (recPos x k).re from hx
  let R := ‖Δ x (4+k)‖+1
  have ht : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ht.const_mul (2*R)
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  have ho : ∀ᶠ z : ℂ in 𝓝 x, 1 < (recPos z k).re :=
    (continuous_re.continuousAt.tendsto.comp
      (IncomingCompactness.continuous_rec hx k)).eventually (lt_mem_nhds hk)
  have he : ∀ᶠ z : ℂ in 𝓝 x, ‖Δ z (4+k)‖ < R :=
    ((IncomingCompactness.continuous_rec hx (4+k)).sub_const (recPos 0 (4+k))).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (inter_mem ho he),?_⟩
  filter_upwards [eventually_ge_atTop (N+4+k)] with n hn
  intro z hz
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
  refine (price hz.1 (show 4 ≤ j by omega)).trans_lt (lt_of_le_of_lt ?_
    (hN j (by omega)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_of_lt hz.2) (by norm_num)) (by positivity)

theorem incoming_analytic : AnalyticOnNhd ℂ coord basin := by
  apply DifferentiableOn.analyticOnNhd _ basin_open
  refine uniform_gap.differentiableOn (Eventually.of_forall fun n => ?_) basin_open
  intro z hz
  have hq : Differentiable ℂ Q := by unfold quadraticMap; fun_prop
  have hd : DifferentiableAt ℂ (fun w => centered w n) z :=
    ((hq.iterate n) z).sub_const _
  exact (((hd.inv (IncomingCompactness.avoids hz n)).neg).sub_const
    (recPos 0 n)).differentiableWithinAt

end LeanLibrary.LavaursAccess
