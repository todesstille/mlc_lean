module

public import LeanLibrary.ComplexDynamics.ReciprocalFlight.Motion

/-! ReciprocalFlight — Bounds. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReciprocalFlight

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

structure Bounds (B K : ℝ) : Prop where
  ctrl : Control B
  model : 40*B^3 ≤ K
  term : errInf ≤ K
  error : constant*B^3 ≤ K

theorem bounds : ∃ B K, Bounds B K := by
  obtain ⟨B,h⟩ := control
  obtain ⟨K,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (40*B^3)).and
    ((eventually_ge_atTop errInf).and (eventually_ge_atTop (constant*B^3)))).exists
  exact ⟨B,K,h,h₁,h₂,h₃⟩

theorem Bounds.large (b : Bounds B K) : 500000 ≤ K := by
  simpa [errInf] using b.term

theorem Bounds.unit (b : Bounds B K) : 1 ≤ K := by linarith [b.large]

structure Level (B K D : ℝ) : Prop extends Bounds B K where
  enough : Deep D K
  localSize : 2*K*B < radius*D
  precision : 9*loss K ≤ D/8192

theorem Bounds.levels (b : Bounds B K) : ∀ᶠ D in atTop, Level B K D := by
  filter_upwards [deep K,eventually_gt_atTop (2*K*B/radius),
    eventually_ge_atTop (8192*(9*loss K))] with D hd h₁ h₂
  exact ⟨b,hd,by linarith [(div_lt_iff₀ radius_pos).mp h₁],by linarith⟩

theorem flight (b : Level B K D) (h : Window D B k a s) (hf : f ∈ baseClass)
    (hx : 4*K * ‖transit f z - D‖ ≤ D) :
    (∀ i ≤ k, (twist f (turn a))^[i] z ≠ 0 ∧ ‖(twist f (turn a))^[i] z‖ < radius) ∧
    ‖path f a z k - (transit f z + s)‖ ≤ 9 * loss K + 24*B^3*D^2*(k:ℝ)⁻¹ := by
  have hm := actual_motion h hf b.localSize b.toBounds.unit b.error z
  have hy : 4*K*‖path f a z 0-affine D a 0‖ ≤ D := by simpa using hx
  obtain ⟨hl,hr⟩ := full_turn (h.model b.model) b.enough ((term_bound hf).trans b.term) hm hy
  constructor
  · intro i hi
    have hh : D ≤ 2*K*‖path f a z i‖ := by linarith [hl i hi]
    have hn : (twist f (turn a))^[i] z ≠ 0 := by
      intro he
      simp [path,he,transit,invertAt] at hh
      linarith [h.deep]
    refine ⟨hn,?_⟩
    have hk := b.toBounds.unit
    have ht := mul_le_mul_of_nonneg_left (measure hf h hi z) (show 0 ≤ 2*K by linarith)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*K*‖path f a z i‖ by linarith [h.deep])
    linarith [b.localSize,mul_le_mul_of_nonneg_left hh radius_pos.le]
  rw [path_zero,affine_zero] at hr
  rw [show path f a z k - (transit f z+s) =
    ((path f a z k-transit f z)-(affine D a k-D))+(affine D a k-(D+s)) by ring]
  exact (norm_add_le _ _).trans (add_le_add hr h.displ)

end LeanLibrary.ReciprocalFlight
