module

public import LeanLibrary.ComplexDynamics.PeriodicAnchor.Chain

/-! PeriodicAnchor — Projection. -/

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

theorem projected_step (hz : lavaurs (-1) z ∈ basin) :
    full (mark z) = mark (lavaurs (-1) z) := by
  let s := -1 + coord z
  have hs : s ∈ HornNormalization.region := hz
  have hh : mark z = turn s := by
    rw [← AbelSeam.turn_shift s,show s+1 = coord z by dsimp [s]; ring]
    rfl
  rw [hh,(agrees (Or.inr ⟨s,hs,rfl⟩)).self_of_nhds,HornContinuation.semiconjugacy hs,
    turn_horn]
  rfl

theorem avoids_post (hk : 0 < k) (hz : stops (-1) k z) : mark z ∉ post := by
  rintro (he|⟨j,hj⟩)
  · exact exp_ne_zero _ he
  · have hh : mark z = mark ((lavaurs (-1))^[j] 0) :=
      hj.symm.trans ((critical_iterate j).symm.trans (HornAttraction.transit j).2.symm)
    apply hz.2
    apply (same_flight hh (-1) hk hz.1).1.mpr
    rw [← iterate_add_apply]
    exact (nonescaping _).2

def imageLink (p : ℤ) (n : ℕ) := mark ∘ link p n

theorem link_interior (hp : p ≠ 0) (n : ℕ) (v : J) : link p n v ∈ basin := by
  rcases link_depth hp n v with h | h <;> exact h.1 0 (Nat.succ_pos _)

theorem link_free (hp : p ≠ 0) (n : ℕ) (v : J) : imageLink p n v ∉ post := by
  rcases link_depth hp n v with h | h <;> exact avoids_post (Nat.succ_pos _) h

theorem continuous_link (hp : p ≠ 0) (n : ℕ) : Continuous (imageLink p n) :=
  analytic_mark.continuousOn.comp_continuous (arc_continuous (row_step hp n).1)
    (link_interior hp n)

theorem carries_link (hp : p ≠ 0) (n : ℕ) (v : J) :
    full (imageLink p (n+1) v) = imageLink p n v := by
  have h := link_interior hp n v
  rw [← common_link hp n v] at h
  simp only [imageLink,comp_apply,projected_step h,common_link hp n v]

end LeanLibrary.PeriodicAnchor
