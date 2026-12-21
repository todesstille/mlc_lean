module

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Matching

/-! CanonicalRayCharts — Uniqueness. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CanonicalRayCharts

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

/-- The critical orbit need only stay inside until level k-1. The profiles may
come from unrelated sequences of times and parameters, without common rates. -/
theorem unique (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (hc : ∀ j < k, (lavaurs t)^[j] 0 ∈ basin)
    (H : Profile d u (label d p) k t 0 F)
    (H' : Profile d' u' (label d' p) k t 0 G) : EqOn F G half := by
  induction k, hk using Nat.le_induction generalizing d u d' u' F G with
  | base => exact depth_one H H' ht
  | succ k hk ih =>
    obtain ⟨_,_,f,hf,ha,_,he⟩ := preceding hp ht hk H
    obtain ⟨_,_,g,hg,hb,_,he'⟩ := preceding hp ht hk H'
    have h := ih (fun j hj => hc j (by omega)) hf hg
    obtain ⟨_,hx⟩ := (all_zero ht hp hk hf).2.extension
    rw [equal_edge h hx zero_edge] at hb
    exact lift_unique H.analytic H'.analytic ha hb (he.trans (h.trans he'.symm))
      (inverse_exit (edge_stop hp ht hk hf) hk (fun j hj => hc j (by omega)))

theorem independent (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (hc : ∀ j ≤ k, (lavaurs t)^[j] 0 ∈ basin)
    (H : Profile d u (label d p) k t 0 F)
    (H' : Profile d' u' (label d' p) (k+1) t 0 G) :
    Extension G (E F 0) ∧ lavaurs t (E G 0) = E F 0 ∧ EqOn (lavaurs t ∘ G) F half := by
  obtain ⟨_,_,f,hf,ha,hb,he⟩ := preceding hp ht hk H'
  have h := unique hp ht hk (fun j hj => hc j hj.le) H hf
  obtain ⟨_,hx⟩ := (all_zero ht hp hk H).2.extension
  rw [equal_edge h hx zero_edge] at ha hb
  exact ⟨ha,hb,he.trans h.symm⟩

abbrev Canonical (p : ℤ) (k : ℕ) (F : ℂ → ℂ) :=
  ∃ d u, Profile d u (label d p) k (-1) 0 F

theorem canonical_exists (p : ℤ) (k : ℕ) : ∃ F, Canonical p k F := by
  have hh := height_limit (k := k) tendsto_id (tendsto_const_nhds (x := (-1:ℂ)))
    (tendsto_const_nhds (x := (0:ℂ))) (nonescaping k).1
  rw [show value (-1) k 0 = 0 from potential_zero.mpr (stays_filled (nonescaping k).2)] at hh
  obtain ⟨l,G,_,hG⟩ := BottcherWindow.extract (θ := label id p)
    tendsto_id tendsto_const_nhds (fun _ => direction_norm _) hh
  exact ⟨G,_,_,hG⟩

theorem canonical_unique (hp : p ≠ 0) (hk : 0 < k) (H : Canonical p k F)
    (H' : Canonical p k G) : EqOn F G half ∧ EqOn (E F) (E G) edge := by
  obtain ⟨_,_,hf⟩ := H
  obtain ⟨_,_,hg⟩ := H'
  have h := unique hp (by simp) hk (fun j _ => (nonescaping j).2) hf hg
  obtain ⟨_,hx⟩ := (all_zero (by simp) hp hk hf).2.extension
  exact ⟨h,fun _ hw => (equal_edge h hx hw).symm⟩

end LeanLibrary.CanonicalRayCharts
