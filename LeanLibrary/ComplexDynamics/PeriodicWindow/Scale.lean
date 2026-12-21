module

public import LeanLibrary.ComplexDynamics.PeriodicWindow.Middle

/-! PeriodicWindow — Scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicWindow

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

def segment (k : ℕ) (p : ℤ) (a b : ℝ) (D : Set ℂ) (n : ℕ) (u : ℂ) :=
  ∀ r : ℝ, a ≤ factor n (k+1)*r → factor n k*r ≤ b →
    potential (plane n u) 0 < r ∧ upperRay (plane n u) (label id p n) r ∈ D

theorem middle_arg (n : ℕ) (ha : 1/factor n 1 ≤ a) (hb : a ≤ 1) :
    ∃ s : J, radialTime n s = a := by
  have hc : Continuous (radialTime n) := by unfold radialTime; fun_prop
  have hm := isPreconnected_univ.intermediate_value
    (mem_univ (0 : J)) (mem_univ (1 : J)) hc.continuousOn
    (show a ∈ Icc (radialTime n 0) (radialTime n 1) by
      simpa [radialTime] using And.intro ha hb)
  obtain ⟨s,_,he⟩ := hm
  exact ⟨s,he⟩

theorem covered (ha : 0 < a)
    (hc : height (d n) (u n) (k+1) 0 < a/2)
    (hi : ∀ r ∈ Icc 1 b, frame d u (label d p) k n (r:ℂ) ∈ D)
    (hj : ∀ r ∈ Icc (a/2) 1, frame d u (label d p) (k+1) n (r:ℂ) ∈ D)
    (hm : ∀ s, SuccessiveCharts.join d u (label d p) k n s ∈ D) :
    segment k p a b D (d n) (u n) := by
  intro r hr hr'
  let c := plane (d n) (u n)
  let A (i : ℕ) := factor (d n) i * (r-potential c 0)
  have he (i : ℕ) : frame d u (label d p) i n (A i) =
      upperRay c (label id p (d n)) r := real_point _ _ (pos_factor _ _) _
  have hx : a/2 < A (k+1) := by
    change factor (d n) (k+1) * potential c 0 < a/2 at hc
    unfold A
    rw [mul_sub]
    linarith
  have hz : potential c 0 < r :=
    sub_pos.mp (pos_of_mul_pos_right ((half_pos ha).trans hx) (pos_factor _ _).le)
  refine ⟨hz,?_⟩
  rcases le_or_gt 1 (A k) with hh|hh
  · rw [← he k]
    exact hi _ ⟨hh,(mul_le_mul_of_nonneg_left (sub_le_self _
      (show 0 ≤ potential c 0 from Polynomial.dynamicalGreen_nonneg (by simp) _))
        (pos_factor _ _).le).trans hr'⟩
  rcases le_or_gt (A (k+1)) 1 with hu|hu
  · rw [← he (k+1)]
    exact hj _ ⟨hx.le,hu⟩
  have hv : 1 / factor (d n) 1 ≤ A k := by
    apply (div_le_iff₀ (pos_factor _ _)).mpr
    exact hu.le.trans_eq (by unfold A;rw [SuccessiveCharts.scale];ring)
  obtain ⟨s,hs⟩ := middle_arg _ hv hh.le
  rw [← he k,← hs]
  exact hm s

end LeanLibrary.PeriodicWindow
