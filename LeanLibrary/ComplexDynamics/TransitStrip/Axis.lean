module

public import LeanLibrary.ComplexDynamics.TransitStrip.Cardioid

/-! TransitStrip — Axis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitStrip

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

theorem coord_im (hw : w ∈ basin) :
    Tendsto (fun n => (recPos w n).im) atTop (𝓝 (coord w).im) := by
  obtain ⟨s,hs⟩ := exists_gap hw
  have hh := hs.mul ((hs.mul (tends_zero hw)).const_add 1)
  rw [mul_zero,add_zero,mul_one] at hh
  have hd : incoming w s := hh.congr' ((reaches hw).mono fun _ he => (gap_identity he).symm)
  rw [coord_eq hd]
  refine (continuous_im.continuousAt.tendsto.comp hs).congr fun n => ?_
  simp [IncomingBasin.gap,recPos,IncomingBasin.critical,inv_im]

theorem real_coord (hw : w ∈ basin) (he : w.im = 0) : (coord w).im = 0 := by
  have hm (n : ℕ) : (Q^[n] w).im = 0 := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [iterate_succ_apply']
      simp [quadraticMap,pow_two,ih,-one_div]
  apply tendsto_nhds_unique (coord_im hw)
  exact tendsto_const_nhds.congr fun n => by simp [recPos,centered,inv_im,hm n,-one_div]

theorem avoids_axis (ht : t.im = 0) (hw : w ∈ escaping t 1) : w.re ≠ 0 := by
  intro he
  have hh : w ∈ basin := hw.1 0 Nat.one_pos
  have hb : Q w ∈ basin := incoming_iff.mp ⟨_,IncomingBasin.shifted (represents hh)⟩
  have hx := real_coord hb (by simp [quadraticMap,pow_two,he])
  rw [abel hh,add_im,one_im,add_zero] at hx
  exact (coord_strip ht hw).2.ne hx

theorem right (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ half) :
    0 < (F w).re := by
  have hx : ∀ z ∈ half, (F z).re ≠ 0 := by
    obtain ⟨_,he⟩ := H.sheet.label
    exact fun _ hz => avoids_axis ht (he.carries hz)
  have he := (H.ends.1.finite _ (show (0:ℂ) ∈ edge by simp [edge])).comp
    (approach_half (show (0:ℂ) ∈ edge by simp [edge]))
  rw [H.ends.2] at he
  obtain ⟨r,hr,hr'⟩ := (((continuous_re.continuousAt.tendsto.comp he).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < (1/2:ℂ).re))).and
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi (0:ℝ) from self_mem_nhdsWithin)).exists
  have hp : (0:ℂ) + r ∈ half := by simpa [half] using (show 0 < r from hr')
  by_contra! h
  obtain ⟨z,hz,h₀⟩ := half_convex.isPreconnected.intermediate_value hw hp
    (continuous_re.comp_continuousOn H.analytic.continuousOn)
    (show (0:ℝ) ∈ Icc (F w).re (F (0+r)).re from ⟨h,le_of_lt hr⟩)
  exact hx z hz h₀

end LeanLibrary.TransitStrip
