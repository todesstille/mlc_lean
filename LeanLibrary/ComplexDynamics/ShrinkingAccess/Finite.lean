module

public import LeanLibrary.ComplexDynamics.ShrinkingAccess.Continue

/-! ShrinkingAccess — Finite. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ShrinkingAccess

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

open LeanLibrary.PeriodicAnchor LeanLibrary.AccessSide

theorem killed (hz : lavaurs (-1) z ∉ basin) : full (mark z) = 0 := by
  by_contra hn
  obtain ⟨t,ht,he⟩ := (valid hn).resolve_left (show mark z ≠ 0 from exp_ne_zero _)
  have he' : turn (-1 + coord z) = turn t := by
    rw [← AbelSeam.turn_shift (-1+coord z),show -1+coord z+1 = coord z by ring]
    exact he.symm
  exact hz (HornContinuation.deck ht he').1

theorem finite_mark (hk : 0 < k) (hz : stops (-1) k z) : full^[k] (mark z) = 0 := by
  induction k, hk using Nat.le_induction generalizing z with
  | base => exact killed hz.2
  | succ k hk ih =>
    rw [iterate_succ_apply,projected_step (z := z) (hz.1 1 (by omega))]
    apply ih
    refine ⟨fun i hi => ?_,?_⟩
    · rw [← iterate_succ_apply]
      exact hz.1 _ (by omega)
    rw [← iterate_succ_apply]
    exact hz.2

theorem link_ends (hp : p ≠ 0) (n : ℕ) (v : J) : terminates (imageLink p n v) := by
  rcases link_depth hp n v with h | h <;> exact ⟨_,finite_mark (Nat.succ_pos _) h⟩

theorem exact_lift (hp : p ≠ 0) (n : ℕ) (v : J) :
    full^[n] (imageLink p n v) = imageLink p 0 v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply,carries_link hp,ih]

theorem link_limit (hp : 0 < p) (hd : Tendsto d atTop atTop)
    {v : J} (ht : Tendsto (fun n => imageLink p (d n) v) atTop (𝓝 c)) :
    TendstoUniformlyOn (fun n => imageLink p (d n)) (fun _ => c) atTop univ := by
  let : LocallyPathConnectedSpace J :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace ℝ
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hd.eventually (eventually_gt_atTop 0))
  have hl := shrinking_family (continuous_link hp.ne' 0) (link_free hp.ne' 0)
    (fun n => continuous_link hp.ne' (d (n+m))) (fun n => exact_lift hp.ne' (d (n+m)))
    (fun n => hm _ (Nat.le_add_left _ _)) (hd.comp (tendsto_add_atTop_nat m))
    (fun n => inside_wall hp _) (link_ends hp.ne' 0) (ht.comp (tendsto_add_atTop_nat m))
  have hh := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp hl
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hh ε hε)
  filter_upwards [eventually_ge_atTop (m+N)] with j hj
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
  rw [add_comm]
  exact hN n (by omega)

end LeanLibrary.ShrinkingAccess
