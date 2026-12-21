module

public import LeanLibrary.ComplexDynamics.PhysicalFlightMarks.Return

/-! PhysicalFlightMarks — Frame. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalFlightMarks

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection

open LeanLibrary.RayClock LeanLibrary.TerminalParameters
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
variable {i j k : ℕ} {y v : ℂ}

open LeanLibrary.ReturnHeights

open LeanLibrary.FullTurnLift

open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {b h : ℝ} {M N : ℕ}

def initial (n M : ℕ) (u : ℂ) := advance n (M*(n+1)) u 0

def goal (n : ℕ) (v u : ℂ) (t : ℝ) := upperRay (plane n u) v t

def interval (n : ℕ) (h : ℝ) := Icc h (2^(n+1)*h)

def input (n m M : ℕ) (C δ : ℝ) (Y : ℂ → ℂ → ℂ) (u : ℂ) :=
  printMark n m C δ Y u (initial n M u)

def output (n m : ℕ) (C δ : ℝ) (Y : ℂ → ℂ → ℂ) (v u : ℂ) (t : ℝ) :=
  printMark n m C δ Y u (goal n v u t)

/-- All inequalities in one common physical window. The depth of the
entry orbit M and the reading delay m are independent integers. -/
structure Frame (n l m M : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ)
    (v : ℂ) (h ρ K D R : ℝ) : Prop where
  data : Data n l C δ Y G
  positive : 0 < C
  pos : 0 < ρ
  fits : ρ ≤ δ
  room : 2*C+2*R+m+l+10 ≤ n
  norm : 0 ≤ R
  angle : periodicDirection (n+1) v
  ht : 0 < h
  free : ∀ u ∈ ball (-1:ℂ) ρ, potential (plane n u) 0 < h
  x : ∀ u ∈ ball (-1:ℂ) ρ, ready n l m C δ Y u (initial n M u) ∧
    ‖clock n m C δ Y u (initial n M u)‖ ≤ R ∧
    4*K * ‖readout G u (input n m M C δ Y u) - D‖ ≤ D
  y : ∀ u ∈ ball (-1:ℂ) ρ, ∀ t ∈ interval n h,
    ready n l m C δ Y u (goal n v u t) ∧
    ‖clock n m C δ Y u (goal n v u t)‖ ≤ R ∧
    output n m C δ Y v u t ∈ ball (0:ℂ) (3/2) ∧
    4*K * ‖readout G u (output n m C δ Y v u t) + D‖ ≤ D

variable {R : ℝ}

theorem order (n : ℕ) (hh : 0 < h) : h ≤ 2^(n+1)*h :=
  le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))

theorem Frame.ends (g : Frame n l m M C δ Y G v h ρ K D R)
    (hu : u ∈ ball (-1:ℂ) ρ) :
    horn G u (output n m C δ Y v u h) = output n m C δ Y v u (2^(n+1)*h) := by
  have ha := g.y u hu h (left_mem_Icc.mpr (order n g.ht))
  have hb := g.y u hu _ (right_mem_Icc.mpr (order n g.ht))
  refine match_end g.data g.positive ha.1 hb.1 ?_ ha.2.2.1 ?_ ?_
  · rw [goal,upper_iterate g.angle.1 (g.free u hu),g.angle.2];rfl
  · push_cast
    linarith [(re_le_norm _).trans ha.2.1,g.norm,g.room]
  push_cast
  linarith [(re_le_norm _).trans hb.2.1,g.norm,g.room,g.positive]

end LeanLibrary.PhysicalFlightMarks
