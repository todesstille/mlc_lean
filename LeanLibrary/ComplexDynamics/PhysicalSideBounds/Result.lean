module

public import LeanLibrary.ComplexDynamics.PhysicalSideBounds.Single

/-! PhysicalSideBounds — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSideBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon LeanLibrary.SquaringPolygon LeanLibrary.ExteriorSheets
open LeanLibrary.PeriodExtension LeanLibrary.LiftDifferentials LeanLibrary.KoenigsGerms
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.RegularPullbacks
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes
variable {x y z c e M L a b : ℂ} {f g G u v U V B R : ℂ → ℂ}
variable {Φ A : ℂ ≃ₜ ℂ} {N p j n m : ℕ} {W : Set ℂ}

open LeanLibrary.PhysicalInversion

open LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion LeanLibrary.PeriodTiles
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.SheetRayFormula
variable {θ ω t s d l r : ℝ} {D : ℂ → ℂ}

open LeanLibrary.ExteriorPiece
variable {a₁ a₂ η : ℝ} {K : Set ℂ}

open LeanLibrary.SideRectangles

variable {T S : ℂ → ℂ}
variable {b₀ : Bool} {i : Family e p M V G}

def tick (n : ℕ) := 8*level n

theorem tick_pos (n : ℕ) : 0 < tick n := mul_pos (by norm_num) (level_pos _)

theorem tick_half (n : ℕ) : tick n ≤ 1/2 := by
  unfold tick;linarith [ModelLayers.upper n]

theorem tick_step (n : ℕ) : 2*tick (n+1) = tick n := by
  unfold tick
  rw [Nat.cast_succ]
  linarith [ModelLayers.level_step n]

theorem tick_power (n : ℕ) : tick n = ((2:ℝ)^(n+1))⁻¹ := by
  induction n with
  | zero => norm_num [tick,level]
  | succ n ih =>
    have hh := tick_step n
    rw [ih] at hh
    rw [pow_succ _ (n+1),mul_inv]
    linarith

theorem ordered {k n : ℕ} (h : k < n) : 2*tick n ≤ tick k := by
  unfold tick;linarith [ModelSquareSum.ordered h]

theorem verticals (h : Supply η T S D W) (he : 0 < η) (he' : η ≤ 1/4) (b : Bool) :
    ∃ r : ℕ → ℝ, (∀ n, Control T S (SideRectangles.vertical η b (tick n)) (tick n) (r n)) ∧
      Summable (fun n => r n^2) ∧ ∑' n, r n^2 ≤ constant*area W := by
  have hh (n : ℕ) := h.local_bound
    (vertical_piece (η := η) (b₀ := b) (tick_pos n) (tick_half n))
    (by linarith [tick_pos n]) (by linarith [tick_pos n]) (by ring)
    (vertical_strip he he' (tick_half n))
  choose r E hc hr hm hs using hh
  have he'' (n) : SideRectangles.vertical η b (tick n) ⊆ strip η :=
    vertical_strip he he' (tick_half n)
  refine ⟨r,hc,LayerDistortion.squares h.bounded (D := E) ?_ hm
    (fun n => (hs n).trans (image_subset_iff.mpr (h.into.mono_left (he'' n)))) constant_pos.le hr⟩
  intro k n hkn
  apply Disjoint.mono (hs k) (hs n)
  apply disjoint_image_image
  intro x hx y hy hxy
  have h₁ := vertical_height (show x ∈ SideRectangles.vertical η b (tick k) from hx)
  have h₂ := vertical_height (show y ∈ SideRectangles.vertical η b (tick n) from hy)
  have heq := h.injective (he'' _ hx) (he'' _ hy) hxy
  subst y
  rcases hkn.lt_or_gt with hh|hh
  · linarith [ordered hh]
  · linarith [ordered hh]

structure Bounds (η : ℝ) (T S : ℂ → ℂ) (W : Set ℂ)
    (r : Bool → ℕ → ℝ) (s : Bool → ℝ) (t : ℝ) : Prop where
  long : ∀ b n, Control T S (SideRectangles.vertical η b (tick n)) (tick n) (r b n)
  summable : ∀ b, Summable (fun n => r b n ^ 2)
  squares : ∀ b, ∑' n, r b n ^ 2 ≤ constant*area W
  short : ∀ b, Control T S (shelf η b) η (s b)
  short_sq : ∀ b, s b ^ 2 ≤ constant*area W
  upper : Control T S roof 1 t
  upper_sq : t^2 ≤ constant*area W

theorem all_pieces (h : Supply η T S D W) (he : 0 < η) (he' : η ≤ 1/4) :
    ∃ r s t, Bounds η T S W r s t := by
  choose r hr hm hb using verticals h he he'
  have hh (b) := one h (shelf_piece (b₀ := b) he he')
    (by positivity) (by positivity) (by ring) (shelf_strip he')
  choose s hs hs' using hh
  obtain ⟨t,ht,ht'⟩ := one h roof_piece (by norm_num) (by norm_num) (by norm_num) (roof_strip he')
  exact ⟨r,s,t,hr,hm,hb,hs,hs',ht,ht'⟩

end LeanLibrary.PhysicalSideBounds
