module

public import LeanLibrary.ComplexDynamics.EscapePaths.MarkedComparison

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

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}


theorem no_winding (hc : IsPreconnected K) (hu : u ∈ K) (hp : p ∈ K)
    (hg : ContinuousOn g K) (ha : ContinuousOn A K)
    (he : ∀ t ∈ K, g t = target (A t))
    (hm : MapsTo g K (ball (g u) ‖g u‖)) (h : g p = g u) : A p = A u := by
  have hn : ∀ x ∈ ball (g u) ‖g u‖, id x ≠ 0 := by
    intro x hx hh
    change x = 0 at hh
    rw [hh,mem_ball,dist_zero_left] at hx
    exact lt_irrefl _ hx
  obtain ⟨B,hB,hB₀,hB'⟩ := lift_turn isOpen_ball (convex_ball (g u) _)
    analyticOnNhd_id hn (hm hu) (show turn (-A u) = id (g u) from (he _ hu).symm)
  have ht := equal_lifts hc hu ha (hB.continuousOn.comp hg hm).neg
    (by intro t ht; rw [← he _ ht]; simp only [Pi.neg_apply,comp_apply,target,neg_neg,hB' _ (hm ht)])
    (by simp [hB₀])
  exact (ht hp).trans (by simp [h,hB₀])

/-- An orbit of ordinary inverse steps would force one full turn in
the outgoing logarithm. A segment that stays in a disk omitting zero
therefore detects a genuinely different inverse step. -/
theorem MarkedTower.breaks (h : MarkedTower F D Y U L Ω gₙ u w k)
    (d : Port F D Y U L s c A₀ X) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hc : IsPreconnected K) (hu : u ∈ K) (hu' : u+1 ∈ K) (hg : ContinuousOn g K)
    (hm : MapsTo g K (component (filledDomain F D Y U L s c)))
    (he : ∀ t ∈ K, X (g t) = target (s*t)) (hi : g u = target (s*w+c))
    (hr : ∀ t ∈ K, target (s*t) ∈ regular_values)
    (hb : MapsTo g K (ball (g u) ‖g u‖)) :
    ∃ n : ℕ, gₙ (n+1) (u+1) ≠ gₙ n u := by
  obtain ⟨n,B,hB,hY,hH⟩ := ((tendsto_add_atTop_nat 1).eventually
    (h.align d hK hk hc hu hg hm he hi hr)).exists
  refine ⟨n,fun h' => ?_⟩
  have h₁ := hH _ hu
  have h₂ := hH _ hu'
  have ht : B (u+1) = B u + 1 := d.charts.univalent (hY hu') h₁.2.1 (by
    rw [h₂.1,h₁.2.2.1,h.step _ _ h.anchor,h'])
  have hp : g (u+1) = g u := by
    rw [h₂.2.2.2,h₁.2.2.2,ht,mul_add,mul_one,add_right_comm]
    rcases d.sign with hs|hs
    · simpa [hs] using target_shift (s * B u + c) 1
    · simpa [hs] using target_shift (s * B u + c) (-1)
  have hx := no_winding hc hu hu' hg
    ((continuousOn_const (c := s) |>.mul hB.continuousOn).add (continuousOn_const (c := c)))
    (fun t ht => (hH _ ht).2.2.2) hb hp
  have hne : s ≠ 0 := by rcases d.sign with rfl|rfl <;> simp
  change s*B (u+1)+c = s*B u+c at hx
  have heq := ht.symm.trans (mul_left_cancel₀ hne (add_right_cancel hx))
  exact one_ne_zero (add_left_cancel (heq.trans (add_zero _).symm))

end LeanLibrary.EscapePaths
