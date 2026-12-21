module

public import LeanLibrary.ComplexDynamics.MarkedProjection.Depth

/-! MarkedProjection — Access. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedProjection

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

theorem escaped (h : x ∈ escaping t k) : (lavaurs t)^[k] x ∉ K := by
  intro hx
  exact h.2.ne' (potential_zero.mpr hx)

theorem esc_stop (h : x ∈ escaping t k) : stops t k x :=
  ⟨h.1,fun hx => escaped h (stays_filled hx)⟩

theorem edge_stop (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) : stops t k (E F 0) := by
  refine ⟨(all_zero ht hp hk H).2.domain _ zero_edge (real_ne hp 0),?_⟩
  rw [to_cusp ht hp hk H,← interior_basin]
  exact not_inside

theorem edge_filled (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) : (lavaurs t)^[k] (E F 0) ∈ K := by
  rw [to_cusp ht hp hk H]
  have hi : (1/2:ℂ) ∈ closure (ball (0:ℂ) (1/2)) := by
    rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ)/2 ≠ 0),mem_closedBall_zero_iff]
    norm_num
  exact closure_minimal (fun _ hz => stays_filled (disk_in hz)) (filled_compact _).isClosed hi

theorem axis_inj (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (H : Profile d u (label d p) (k+1) t 0 G) (ha : 0 < a) (hb : 0 < b)
    (he : mark (G a) = mark (G b)) : a = b := by
  obtain ⟨_,F,_,hF,hr⟩ := predecessor hp ht hk H
  have hh := ordered he t
  rw [hr _ (real_half ha),hr _ (real_half hb)] at hh
  rcases hh with ⟨j,hj⟩|⟨j,hj⟩
  · exact (separates hp ht hk hF a b ha hb j hj).2
  · exact (separates hp ht hk hF b a hb ha j hj).2.symm

def rayPiece (F : ℂ → ℂ) := insert (E F 0) (F '' ((fun r : ℝ => (r:ℂ)) '' Ioi 0))

theorem piece_stop (hp : p ≠ 0) (ht : t.im = 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) (hx : x ∈ rayPiece F) : stops t k x := by
  rcases hx with rfl|⟨_,⟨r,hr,rfl⟩,rfl⟩
  · exact edge_stop hp ht hk H
  · exact esc_stop ((all_zero ht hp hk H).1 (real_half hr))

theorem marked_inj (hp : p ≠ 0) (ht : t.im = 0) (hk : 2 ≤ k)
    (H : Profile d u (label d p) k t 0 F) : InjOn mark (rayPiece F) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hk' : 0 < k+1 := by omega
  have hh {a : ℝ} (ha : 0 < a) : mark (E F 0) ≠ mark (F a) := by
    intro he
    have hu := same_flight he t hk' (edge_stop hp ht hk' H).1
    exact escaped ((all_zero ht hp hk' H).1 (real_half ha))
      (hu.2.1.mp (edge_filled hp ht hk' H))
  rintro _ (rfl|⟨_,⟨a,ha,rfl⟩,rfl⟩) _ (rfl|⟨_,⟨b,hb,rfl⟩,rfl⟩) he
  · rfl
  · exact (hh hb he).elim
  · exact (hh ha he.symm).elim
  · rw [axis_inj hp ht (by omega) H ha hb he]

end LeanLibrary.MarkedProjection
