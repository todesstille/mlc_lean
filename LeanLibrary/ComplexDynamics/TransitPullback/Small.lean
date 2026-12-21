module

public import LeanLibrary.ComplexDynamics.TransitEnds.Result

/-! Connected pullbacks of small disks about a noncuspidal basin point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitPullback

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

/-- Only one point of the connected set must stay in the compact set. -/
theorem small_image (hf : Continuous F) (hc : countableFibers F univ)
    (hD : IsCompact D) (ha : 0 < a) :
    ∃ b > (0:ℝ), ∀ (S : Set ℂ) (x : ℂ), IsPreconnected S → x ∈ S → x ∈ D →
    (∀ y ∈ S, dist (F y) (F x) < b) → ∀ y ∈ S, dist y x < a := by
  by_contra! h
  choose T X ht hx hd hh Y hy hs using fun i : ℕ => h (1/((i:ℝ)+1)) (by positivity)
  obtain ⟨z,_,l,hl,hz⟩ := hD.tendsto_subseq hd
  have hc' := ((hc (F z)).image (fun w : ℂ => dist w z)).dense_compl ℝ
  obtain ⟨r,⟨hr,hr'⟩,hne⟩ := mem_closure_iff_nhds.mp (hc' (a/2)) _
    (Ioo_mem_nhds (half_pos ha) (half_lt_self ha))
  have he : ∀ᶠ i in atTop, ∃ w ∈ T (l i), dist w z = r := by
    filter_upwards [Metric.tendsto_nhds.mp hz _ hr,
      Metric.tendsto_nhds.mp hz _ (sub_pos.mpr hr')] with i hi hi'
    apply (ht (l i)).intermediate_value (hx _) (hy _)
      (continuous_id.dist (continuous_const (y := z))).continuousOn
    change r ∈ Icc (dist (X (l i)) z) (dist (Y (l i)) z)
    change dist (X (l i)) z < a-r at hi'
    exact ⟨hi.le,by linarith [hs (l i),dist_triangle_right (Y (l i)) (X (l i)) z]⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let g (i : ℕ) := l (i+N)
  choose W hw he' using fun i => hN (i+N) (Nat.le_add_left N i)
  obtain ⟨w,hw',j,hj,hj'⟩ := (isCompact_sphere z r).tendsto_subseq
    (x := W) (fun i => mem_sphere.mpr (he' i))
  have hm := (tendsto_add_atTop_nat N).comp hj.tendsto_atTop
  have h₀ : Tendsto (fun n => F (X (g (j n)))) atTop (𝓝 (F z)) :=
    (hf.tendsto _).comp (hz.comp hm)
  have h₁ : Tendsto (fun n => F (W (j n))) atTop (𝓝 (F z)) :=
    h₀.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hl.tendsto_atTop.comp hm))
      (fun _ => dist_nonneg) (fun i => (dist_comm _ _).trans_le (hh _ _ (hw (j i))).le))
  exact hne ⟨w,⟨mem_univ _,tendsto_nhds_unique ((hf.tendsto _).comp hj') h₁⟩,
    mem_sphere.mp hw'⟩

end LeanLibrary.TransitPullback
