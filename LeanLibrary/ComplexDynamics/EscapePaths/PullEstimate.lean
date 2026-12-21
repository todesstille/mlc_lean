module

public import LeanLibrary.ComplexDynamics.EscapePaths.BoundaryLoop

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

/-- Control of the selected root by the residual at any nearby point.
The bound is uniform along the path and in the perturbation parameter. -/
theorem pull_residual {y : ℂ} (h : Window F D K r δ) (hu : u ∈ K) (hg : AnalyticOnNhd ℂ g (closedBall u (2*r)))
    (he : ∀ z ∈ closedBall u (2*r), ‖g z - (F z - F u)‖ ≤ δ*r/4)
    (hy : y ∈ closedBall u r) (hz : v ∈ closedBall u r) (h0 : g y = 0) :
    dist y v ≤ 2 * ‖g v‖ / δ := by
  let T (_ : ℂ) := g
  let A (_ : ℂ) := u
  let P := correct F A T 0
  have hh : Small P u r := h.small (A := A) (F := T) (w := 0) hu hg he
  have hf : P y = y := by simp [P,correct,T,h0]
  have hl := hh.lipschitz hy hz
  rw [hf] at hl
  have hd : dist (P v) v ≤ ‖g v‖ / δ := by
    rw [dist_eq_norm,show P v - v = -(g v / deriv F u) by unfold P correct T A; abel,
      norm_neg,norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h.lower (h.slope _ hu)
  rw [mul_div_assoc]
  linarith [dist_triangle y (P v) v]

/-- Frozen-parameter data on an open neighborhood of one root. -/
structure PullWindow (F : ℂ → ℂ) (D : Set ℂ) (b : J → ℂ)
    (L : ℂ × ℂ → ℂ) (P : J → ℂ → ℂ) (V : Set ℂ) (r δ : ℝ) : Prop where
  win : Window F D (range b) r δ
  path : Continuous b
  op : IsOpen V
  analytic : AnalyticOnNhd ℂ L (V ×ˢ disks b r)
  values : ∀ t, AnalyticOnNhd ℂ (P t) V
  joint : ContinuousOn (uncurry P) (univ ×ˢ V)
  error : ∀ t, ∀ z ∈ V, ∀ w ∈ closedBall (b t) (2*r),
    ‖L (z,w) - P t z - (F w - F (b t))‖ ≤ δ*r/4

theorem PullWindow.solve (h : PullWindow F D b L P V r δ) (t : J) :
    ∃ g, Solves (fun z w => L (z,w) - P t z) (fun _ => b t) V r g ∧
      AnalyticOnNhd ℂ g V := by
  have ht (w) (hw : w ∈ closedBall (b t) (2*r)) : w ∈ disks b r :=
    mem_iUnion.mpr ⟨t,hw⟩
  let A := fun _ : ℂ => b t
  let B := fun z w => L (z,w) - P t z
  have ha : AnalyticOnNhd ℂ (uncurry B) (tube A V r) := by
    intro x hx
    have hu := ht _ (closedBall_subset_closedBall (by linarith [h.win.pos]) hx.2)
    exact (h.analytic _ ⟨hx.1,hu⟩).fun_sub ((h.values t _ hx.1).comp (f := Prod.fst) analyticAt_fst)
  have he (z) (hz : z ∈ V) : AnalyticOnNhd ℂ (B z) (closedBall (b t) (2*r)) :=
    fun w hw => ((h.analytic (z,w) ⟨hz,ht w hw⟩).comp (f := fun w => (z,w))
      (analyticAt_const.prod analyticAt_id)).fun_sub analyticAt_const
  obtain ⟨g,hs,_,hg⟩ := h.win.parameter (F := B) (A := A) (X := V)
    (fun _ _ => mem_range_self t) continuousOn_const he ha.continuousOn (h.error t)
  exact ⟨g,hs,h.op.interior_eq ▸ hg analyticOnNhd_const ha⟩

end LeanLibrary.EscapePaths
