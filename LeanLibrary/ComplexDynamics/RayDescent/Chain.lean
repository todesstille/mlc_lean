module

public import LeanLibrary.ComplexDynamics.RayDescent.Pullback

/-! RayDescent — Chain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayDescent

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

/-- Consecutive pieces of a lift as in the final step of Kapiamba's
Propositions 6.6 and 6.7 (v1). The delay in the equation may depend
on the point. No continuity of the delay or bound on it is assumed. -/
structure Chain (c : ℂ) (q n : ℕ) (S : Set E) (x y : E) (G : ℕ → E → ℂ) : Prop where
  connected : IsPreconnected S
  left : x ∈ S
  right : y ∈ S
  continuous : ∀ i ≤ n, ContinuousOn (G i) S
  contact : ∀ i < n, G i y = G (i+1) x
  step : ∀ i < n, ∀ t ∈ S, meet c ((quadraticMap c)^[q] (G i t)) (G (i+1) t)
  start : G 0 x = c

theorem Chain.heights (H : Chain c q n S x y G) {i : ℕ} (hi : i ≤ n) (ht : x ∈ S) :
    potential c (G i x) = (2^q:ℝ)^i * potential c c := by
  induction i with
  | zero => simp [H.start]
  | succ i ih =>
    rw [← height_eq (H.step i hi x ht),quadratic_height,ih (by omega),pow_succ',mul_assoc]

theorem Chain.lower (H : Chain c q n S x y G)
    (ht : ∀ t ∈ S, potential c (G n x) ≤ potential c (G n t)) (i : ℕ) (hi : i ≤ n) :
    ∀ t ∈ S, potential c (G i x) ≤ potential c (G i t) := by
  induction hi using Nat.decreasingInduction with
  | self => exact ht
  | of_succ i hi ih =>
    intro t h
    have hh := ih t h
    rw [← height_eq (H.step i hi x H.left),← height_eq (H.step i hi t h),
      quadratic_height,quadratic_height] at hh
    exact (mul_le_mul_iff_right₀ (by positivity)).mp hh

theorem Chain.descent (H : Chain c q n S x y G) (hu : periodicDirection q u)
    (h0 : 0 < potential c (G n x))
    (ht : ∀ t ∈ S, potential c (G n x) ≤ potential c (G n t))
    (hm : ∀ t ∈ S, marked c u (G n t)) :
    ∀ i ≤ n, ∀ t ∈ S, marked c u (G i t) := by
  rw [H.heights le_rfl H.left] at h0
  have hc : 0 < potential c c := pos_of_mul_pos_right h0 (by positivity)
  have he := RaySheet.critical_time hc rfl
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact hm
  | of_succ i hi ih =>
    refine pullback hu H.connected (H.continuous i hi.le) ?_ ih (H.step i hi) H.right ?_
    · intro t h
      refine he.trans_le (le_trans ?_ (H.lower ht i hi.le t h))
      rw [H.heights hi.le H.left]
      exact le_mul_of_one_le_left hc.le (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    rw [H.contact i hi]
    exact ih x H.left

end LeanLibrary.RayDescent
