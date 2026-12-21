module

public import LeanLibrary.ComplexDynamics.MarkedProjection.Result

/-! Persistence of the marked window on a fixed compact test domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowStability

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

open LeanLibrary.MarkedProjection

variable {U : Set ℂ} {ε δ : ℝ} {D' : ℕ → Set ℂ}

/-- The buffer is allowed to move from one parameter to another. -/
def buffer (r : ℝ) (D : Set ℂ) :=
  Metric.thickening r D ⊆ basin ∧ InjOn mark (Metric.thickening r D)

theorem buffer.expands (hx : x ∈ D) (hw : dist w x < r) :
    w ∈ Metric.thickening r D := Metric.mem_thickening_iff.mpr ⟨x,hx,hw⟩

theorem limits (hr : 0 < r) (hb : ∀ n : ℕ, buffer r (D' n))
    (hu : ∀ n, u n ∈ D' n) (hv : ∀ n, v n ∈ D' n)
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 y))
    (he : ∀ n : ℕ, dist (mark (u n)) (mark (v n)) < (1/((n:ℝ)+1))*dist (u n) (v n)) :
    False := by
  obtain ⟨n,hs,hs'⟩ := ((hx.eventually (ball_mem_nhds _ hr)).and
    (hy.eventually (ball_mem_nhds _ hr))).exists
  have ha := buffer.expands (hu n) (by rwa [dist_comm] : dist x (u n) < r)
  have hc := buffer.expands (hv n) (by rwa [dist_comm] : dist y (v n) < r)
  have hn := hb n
  have h₁ := analytic_mark _ (hn.1 ha)
  have h₂ := analytic_mark _ (hn.1 hc)
  have h₀ : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : mark x = mark y := by
    have hg := h₀.mul (hx.dist hy)
    rw [zero_mul] at hg
    apply dist_eq_zero.mp
    exact tendsto_nhds_unique ((h₁.continuousAt.tendsto.comp hx).dist
      (h₂.continuousAt.tendsto.comp hy)) (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (he i).le) hg)
  have heq := hn.2 ha hc hh
  subst y
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero h₁).mp
    ⟨_,Metric.isOpen_thickening.mem_nhds ha,hn.2⟩
  have hp := norm_pos_iff.mpr hd
  obtain ⟨a,ha',ha''⟩ := (AnalyticMotion.stationary h₁).chords (half_pos hp)
  obtain ⟨i,hi,hu',hv',hs''⟩ := (ha''.and ((hx.eventually (ball_mem_nhds _ ha')).and
    ((hy.eventually (ball_mem_nhds _ ha')).and (h₀.eventually (gt_mem_nhds (half_pos hp)))))).exists
  have hf := hi _ hv' _ hu'
  have hg := norm_sub_norm_le (deriv mark x * (u i-v i)) (mark (u i)-mark (v i))
  rw [norm_sub_rev (deriv mark x * (u i-v i)),norm_mul,← dist_eq_norm,← dist_eq_norm] at hg
  rw [← dist_eq_norm (u i) (v i)] at hf
  linarith [he i,mul_le_mul_of_nonneg_right (le_of_lt hs'') (dist_nonneg (x := u i) (y := v i))]

theorem lower_rate (hr : 0 < r) :
    ∃ b > (0:ℝ), ∀ D, buffer r D → ∀ x ∈ D, ∀ y ∈ D,
      b * dist x y ≤ dist (mark x) (mark y) := by
  by_contra! h
  have hn := fun i : ℕ => h (1/((i:ℝ)+1)) (by positivity)
  choose A ha f hf g hg he using hn
  have hb (i : ℕ) {z : ℂ} (hz : z ∈ A i) : z ∈ K :=
    stays_filled ((ha i).1 (Metric.self_subset_thickening hr _ hz))
  have hc := (filled_compact (1/4)).prod (filled_compact (1/4))
  obtain ⟨⟨x,y⟩,_,d,hd,hh⟩ := hc.tendsto_subseq (x := fun i => (f i,g i))
    (fun i => ⟨hb i (hf i),hb i (hg i)⟩)
  rw [nhds_prod_eq] at hh
  apply limits (x := x) (y := y) (D' := A ∘ d) (u := f ∘ d) (v := g ∘ d) hr
    (fun i => ha (d i)) (fun i => hf _) (fun i => hg _) hh.fst hh.snd
  intro i
  exact (he _).trans_le (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (add_le_add_left
      (Nat.cast_le.mpr (hd.id_le i)) _)) dist_nonneg)

end LeanLibrary.WindowStability
