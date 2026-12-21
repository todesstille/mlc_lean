module

public import LeanLibrary.ComplexDynamics.PeriodicAnchor.Arc

/-! PeriodicAnchor — Chain. -/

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

/-- The subscript n records depth n+1, so that no data at depth zero are chosen. -/
def row (p : ℤ) (n : ℕ) := (canonical_exists p (n+1)).choose

def node (p : ℤ) (n : ℕ) : ℂ := E (row p n) 0

def link (p : ℤ) (n : ℕ) : J → ℂ := arc (row p (n+1)) (node p n)

theorem row_spec (p : ℤ) (n : ℕ) : Canonical p (n+1) (row p n) :=
  (canonical_exists p (n+1)).choose_spec

theorem row_step (hp : p ≠ 0) (n : ℕ) :
    Extension (row p (n+1)) (node p n) ∧ lavaurs (-1) (node p (n+1)) = node p n ∧
    EqOn (lavaurs (-1) ∘ row p (n+1)) (row p n) half := by
  obtain ⟨_,_,h⟩ := row_spec p n
  obtain ⟨_,_,h'⟩ := row_spec p (n+1)
  exact independent hp (by simp) (Nat.succ_pos _) (fun j _ => (nonescaping j).2) h h'

theorem node_depth (hp : p ≠ 0) (n : ℕ) : stops (-1) (n+1) (node p n) := by
  obtain ⟨_,_,h⟩ := row_spec p n
  exact edge_stop hp (by simp) (Nat.succ_pos _) h

theorem at_height (h : Extension F x) (v : J) (hv : v ≠ 1) :
    arc F x v ∈ rayPiece F := by
  rw [arc,ite_eq_right hv]
  rcases (speed_nonneg v).eq_or_lt with he|he
  · rw [← he,ofReal_zero]; exact Or.inl rfl
  · rw [h.same (real_half he)]
    exact Or.inr ⟨_,⟨speed v,he,rfl⟩,rfl⟩

theorem link_depth (hp : p ≠ 0) (n : ℕ) (v : J) :
    stops (-1) (n+1) (link p n v) ∨ stops (-1) (n+2) (link p n v) := by
  by_cases hv : v = 1
  · rw [hv,link,arc_one]
    exact Or.inl (node_depth hp n)
  obtain ⟨_,_,h⟩ := row_spec p (n+1)
  exact Or.inr (piece_stop hp (by simp) (Nat.succ_pos _) h (at_height (row_step hp n).1 v hv))

theorem common_link (hp : p ≠ 0) (n : ℕ) (v : J) :
    lavaurs (-1) (link p (n+1) v) = link p n v := by
  by_cases hv : v = 1
  · rw [hv,link,link,arc_one,arc_one]
    exact (row_step hp n).2.1
  rw [link,link,arc,arc,ite_eq_right hv,ite_eq_right hv]
  rcases (speed_nonneg v).eq_or_lt with he|he
  · rw [← he,ofReal_zero]
    exact (row_step hp (n+1)).2.1
  rw [(row_step hp (n+1)).1.same (real_half he),(row_step hp n).1.same (real_half he)]
  exact (row_step hp (n+1)).2.2 (real_half he)

end LeanLibrary.PeriodicAnchor
