module

public import LeanLibrary.ComplexDynamics.LavaursBoundary.Collapse

/-! LavaursBoundary — Span. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursBoundary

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

def xy (r a : ℝ) : ℂ := (r:ℂ) + (a:ℂ) * I

theorem xy_re (r a : ℝ) : (xy r a).re = r := by simp [xy]
theorem xy_im (r a : ℝ) : (xy r a).im = a := by simp [xy]
theorem xy_half (hr : 0 < r) (a : ℝ) : xy r a ∈ half := by
  show 0 < (xy r a).re; rwa [xy_re]

theorem span (H : Profile d u θ k t 0 F) (hs : Sheet t k F) (ha : 0 < a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r s y : ℝ, 0 < r → 0 < s →
      ((r < 1 / B ∧ s < 1 / B) ∨ (B < r ∧ B < s) ∨ B < |y|) →
      dist (F (xy r y)) (F (xy s y)) < a := by
  obtain ⟨B,hB,h⟩ := span_bound H hs ha
  refine ⟨B,hB,fun r s y hr hq he => ?_⟩
  let R (u : J) : ℝ := (1-u.val)*r + u.val*s
  have above (u : J) {p : ℝ} (h₁ : p < r) (h₂ : p < s) : p < R u := by
    unfold R
    rcases le_total r s with hle|hle <;> nlinarith [u.property.1,u.property.2]
  let A (u : J) := xy (R u) y
  have hc : Continuous A := by unfold A xy R; fun_prop
  have ho : ∀ u, A u ∈ half := fun u => xy_half (above u hr hq) _
  have hi : ∀ u, (A u).im = (A 0).im := fun u => (xy_im _ _).trans (xy_im _ _).symm
  have ht (u : J) : (A u).re < 1 / B ∨ B < ‖A u‖ := by
    rcases he with h|h|h
    · left
      rw [show (A u).re = R u from xy_re _ _]
      unfold R
      rcases le_total r s with hle|hle <;> nlinarith [u.property.1,u.property.2,h.1,h.2]
    · right
      apply lt_of_lt_of_le _ (Complex.re_le_norm _)
      rw [show (A u).re = R u from xy_re _ _]
      exact above u h.1 h.2
    · right
      apply lt_of_lt_of_le _ (Complex.abs_im_le_norm _)
      rwa [show (A u).im = y from xy_im _ _]
  simpa [A,R] using h A hc ho hi ht

end LeanLibrary.LavaursBoundary
