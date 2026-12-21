module

public import LeanLibrary.ComplexDynamics.RepellingClock.Outgoing

/-! RepellingClock — Translate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingClock

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

open LeanLibrary.RepellingAccess

open LeanLibrary.PeriodicAnchor LeanLibrary.FirstAccess
open LeanLibrary.CanonicalRayCharts LeanLibrary.MarkedProjection LeanLibrary.AccessSide
local notation "J" => unitInterval
variable {m : ℕ}

variable (B : Clock)

theorem Clock.shift (m : ℕ) :
    ∀ᶠ n in atTop, ∀ v, B.out (imageLink (2^m) (n+1) v) + (↑(n+1:ℕ) : ℂ) =
      B.out (imageLink (2^m) n v) + (n:ℂ) := by
  have hh := full_arcs m B.P B.R
  filter_upwards [hh,(tendsto_add_atTop_nat 1).eventually hh] with n hn hn' v
  have hl := B.P.left _ (B.P.in_disk B.deep (hn' v))
  rw [carries_link (pow_ne_zero _ two_ne_zero)] at hl
  rw [← hl,B.out_step (hn v),Nat.cast_succ]
  ring

theorem Clock.translated (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v, B.out (imageLink (2^m) n v) + (n:ℂ) =
      B.out (imageLink (2^m) N v) + (N:ℂ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (B.shift m)
  refine ⟨N,fun n hn v => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (hN n hn v).trans ih

theorem Clock.offset_bound (m : ℕ) : ∃ A > (0:ℝ),
    ∀ᶠ n in atTop, ∀ v, ‖B.out (imageLink (2^m) n v) + (n:ℂ)‖ < A := by
  obtain ⟨N,hN⟩ := B.translated m
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop N).and (full_arcs m B.P B.R)).exists
  have hc : Continuous (B.out ∘ imageLink (2^m) j) :=
    B.out_analytic.continuousOn.comp_continuous (continuous_link (pow_ne_zero _ two_ne_zero) j) hj'
  obtain ⟨A,hA⟩ := isCompact_univ.bddAbove_image (hc.add (continuous_const (y := (j:ℂ)))).norm.continuousOn
  refine ⟨max A 0 + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn v
  rw [hN n hn v,← hN j hj v]
  exact lt_of_le_of_lt (hA ⟨v,mem_univ _,rfl⟩) (by linarith [le_max_left A 0])

end LeanLibrary.RepellingClock
