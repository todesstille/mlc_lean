module

public import LeanLibrary.ComplexDynamics.SlidingCuts.Ends

/-! SlidingCuts — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlidingCuts

open Complex Function Set Filter Metric Topology
open LeanLibrary.SquareLogarithm LeanLibrary.RayComplement LeanLibrary.RayReciprocity

local notation "J" => unitInterval
variable {P A L : J → ℂ} {H : J × J → ℂ} {x : ℂ}

/-- Two reflected cuts. The central segment connects their inner tips
in the real reference fiber. The outer tips in that fiber lie strictly
to the left and right of the whole path. -/
theorem crossing (hc : Continuous P) (hs : Sides P) (hh : Continuous H)
    (hr : ∀ s, (H (0,s)).im = 0)
    (h₀ : ∀ p, P 0 ≠ H p ∧ P 0 ≠ -H p) (h₁ : ∀ p, P 1 ≠ H p ∧ P 1 ≠ -H p)
    (hi : ∀ t s, P t ≠ H (s,0) ∧ P t ≠ -H (s,0))
    (ho : ∀ t s, P t ≠ H (s,1) ∧ P t ≠ -H (s,1))
    (ha : Continuous A) (ha₀ : A 0 = -H (0,0)) (ha₁ : A 1 = H (0,0))
    (har : ∀ s, (A s).im = 0) (hn : ∀ t s, P t ≠ A s)
    (hb : ∀ t, |(P t).re| < (H (0,1)).re) :
    ∃ t s, P t = H (1,s) ∨ P t = -H (1,s) := by
  by_contra! h
  have hp := slide hc hs hh hr (fun p => (h₀ p).1) (fun p => (h₁ p).1)
    (fun t s => (hi t s).1) (fun t s => (ho t s).1) (fun t s => (h t s).1)
  have hm := slide hc hs hh.neg (fun s => by simp [hr]) (fun p => (h₀ p).2)
    (fun p => (h₁ p).2) (fun t s => (hi t s).2) (fun t s => (ho t s).2)
    (fun t s => (h t s).2)
  obtain ⟨hl,he⟩ := hs.real_edge ha har
  have hm' := along hc ha hn hl he
  simp only [comp_apply,ha₀,ha₁] at hm'
  have hl' : ∀ t, (-H (0,1)).re < (P t).re := by
    intro t; rw [neg_re]; exact (abs_lt.mp (hb t)).1
  exact right_end hc hs (hr 1) (fun t => (abs_lt.mp (hb t)).2)
    (hp.mp (hm'.mp (hm.mpr (left_end hc hl'))))

end LeanLibrary.SlidingCuts
