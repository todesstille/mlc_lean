module

public import LeanLibrary.ComplexDynamics.RepellingClock.Zone

/-! RepellingClock — Result. -/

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

/-- The translation bound is independent of the depth of the arc, the
required disk margin and the truncation parameters. -/
theorem Clock.window (B : Clock) (m : ℕ) :
    ∃ A > (0:ℝ), ∀ r > (0:ℝ),
    ∀ᶠ n in atTop, ∀ a b, 0 < a → a ≤ 2 → 1 ≤ b →
    ∃ Y V, IsCompact Y ∧ IsCompact V ∧
      pairSet (row (2^m) (n+1)) (row (2^m) (n+2)) a b ⊆ interior Y ∧ Y ⊆ interior V ∧
      V ⊆ basin ∧ (∀ z ∈ V, mark z ∈ B.P.lobe (B.R + 2*r) ∧
        ‖B.out (mark z) + (n:ℂ)‖ < A ∧
        ball (B.out (mark z)) r ⊆ B.out '' B.P.lobe B.R) ∧ InjOn mark V ∧
      (∃ c > (0:ℝ), ∃ ε > (0:ℝ), ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V →
        (∀ w ∈ V, dist (f w) (mark w) ≤ ε) →
        InjOn f Y ∧ ∀ x ∈ Y, ∀ y ∈ Y, c * dist x y ≤ dist (f x) (f y)) ∧
      ∃ N : ℕ, ∃ δ > (0:ℝ), ∀ j ≥ N, ∀ u ∈ ball (-1:ℂ) δ,
        PeriodicWindow.segment (n+2) (2^m) a b (interior Y) j u := by
  obtain ⟨A,hA,h⟩ := B.zone_limit m
  refine ⟨A,hA,fun r hr => ?_⟩
  have hp : (2:ℤ)^m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hs : B.R ≤ B.R + 2*r := by linarith
  filter_upwards [h (B.R + 2*r)] with n hn a b ha ha' hb
  have hk : 2 ≤ n+2 := by omega
  obtain ⟨Y,V,hY,hV,hy,hv,hb',hin,hd,hh⟩ :=
    shared_window hp hk ha ha' hb (row_spec (2^m) (n+1)) (row_spec (2^m) (n+2))
      (B.zone_open n hs A) (hn a b ha)
  refine ⟨Y,V,hY,hV,hy,hv,hb'.trans inter_subset_right,?_,hin,hd,hh⟩
  intro z hz
  obtain ⟨hz',hz''⟩ := (hb' hz).1.2
  refine ⟨hz',?_,B.out_image hr hz'⟩
  rwa [Set.mem_preimage,mem_ball,dist_eq_norm,sub_neg_eq_add] at hz''

end LeanLibrary.RepellingClock
