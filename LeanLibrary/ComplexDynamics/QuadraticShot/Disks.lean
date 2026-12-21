module

public import LeanLibrary.ComplexDynamics.QuadraticShot.Window
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Linear

/-! QuadraticShot — Disks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticShot

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

theorem Window.uniform_escape (h : Window m s) (hr : 0 < r)
    (hu : dist u (-(s:ℂ)) ≤ s/16) (hm : r⁻¹ < (m:ℝ))
    (he : ∀ a v : ℂ, ‖a‖ < r → dist v u < r →
      2 < ‖(quadraticMap (param a))^[n] (start a v)‖) :
    ∃ t, shot Qzero m t = u ∧ dist t u ≤ s/10^4 ∧
      ∀ z ∈ closedBall t (min (s/16) (r/2)), param (angle m z) ∉ mandelbrotSet := by
  obtain ⟨t,⟨ht,ht'⟩,_⟩ := h.solve hu
  have hs := h.pos
  have hd := (h.maps t (closedBall_subset_closedBall (by linarith) ht)).2
  rw [ht',← dist_eq_norm,dist_comm] at hd
  refine ⟨t,ht',hd,?_⟩
  intro z hz hc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (mem_closedBall.mp hz)
  have hz' : z ∈ closedBall (-(s:ℂ)) (s/4) :=
    mem_closedBall.mpr (by linarith [dist_triangle z t (-(s:ℂ)),dist_triangle t u (-(s:ℂ))])
  obtain ⟨h₃,h₄,_⟩ := disk hs (closedBall_subset_closedBall (by linarith) hz')
  have ha := (admissible hr hm (show z.re ≤ 0 by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) m])).1
  have hl := (h.bilipschitz hz' ht).2
  rw [ht'] at hl
  have hh := he (angle m z) (shot Qzero m z) (by simpa [mem_ball] using ha) (by linarith)
  exact (not_lt.mpr (stays hc m n)) hh

theorem escape_disks :
    ∀ᶠ s : ℝ in atTop, ∃ d > 0, ∀ᶠ m : ℕ in atTop,
    ∃ t, shot Qzero m t = -(s:ℂ) ∧ dist t (-(s:ℂ)) ≤ s/10^4 ∧
      ∀ z ∈ closedBall t d, param (angle m z) ∉ mandelbrotSet := by
  filter_upwards [windows] with s h
  have hs := h.1
  obtain ⟨n,he⟩ := escapes hs
  obtain ⟨r,hr,h'⟩ := escape_window (by exact neg_ne_zero.mpr (ofReal_ne_zero.mpr hs.ne')) he
  refine ⟨min (s/16) (r/2),by positivity,?_⟩
  filter_upwards [h.2,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r⁻¹)]
    with m hm hm' using hm.uniform_escape hr (by rw [dist_self];positivity) hm' h'

end LeanLibrary.QuadraticShot
