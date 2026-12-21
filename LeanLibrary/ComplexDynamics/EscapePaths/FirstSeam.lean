module

public import LeanLibrary.ComplexDynamics.EscapePaths.Selection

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

variable {fₙ gₙ : ℕ → J → ℂ} {H : ℕ → J → ℂ → ℂ}

/-- First seam of §5.3. The last *ordinary* inverse is identified by its
limit and one exact step. No such step is requested in the long middle. -/
theorem MarkedPath.remove (h : MarkedPath F D (k+1) b q) (s : Sheet F D) (hg : Family F D G)
    (hf : Tendsto (fun n => fₙ n 1) atTop (𝓝 (b 1)))
    (hr : ∀ᶠ n in atTop, Route (residual G (k+1) C n) b r (fₙ n))
    (hl : Tendsto (uncurry (fun n => H n 0)) (atTop ×ˢ 𝓝 (b 1))
      (𝓝 (phaseMark F k (b 1))))
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (b 1),
      G p.1 (p.2,H p.1 0 p.2) = C p.1 1 p.2) :
    ∀ᶠ n in atTop, residual G k H n 0 (fₙ n 1) = 0 := by
  have hh : Exit F D (k+1) (turn (b 1)) :=
    ⟨(h.fiber 1).1,by rw [(h.fiber 1).2]; exact h.outside 1⟩
  have ha : b 1 ∈ phaseDomain F D k := fun i hi => hh.before i (Nat.lt_succ_of_lt hi)
  have ht := tendsto_id.prodMk hf
  have hm := (hg.marks ha).2.comp ht
  have hw : phaseMark F k (b 1) ∈ D := hh.before k (Nat.lt_succ_self _)
  have hc := hg.equal s hw (hh.deriv_ne s (Nat.lt_succ_self _)) hf hm (hl.comp ht)
  filter_upwards [hr,ht.eventually he,hc] with n hn he' hh'
  apply sub_eq_zero.mpr
  apply hh'
  exact (sub_eq_zero.mp (hn.root 1)).trans he'.symm

theorem MarkedPath.first_seam (h : MarkedPath F D (k+1) b q) (s : Sheet F D) (hg : Family F D G)
    (hf : TendstoUniformly fₙ b atTop)
    (hr : ∀ᶠ n in atTop, Route (residual G (k+1) C n) b r (fₙ n))
    (hl : Tendsto (uncurry (fun n => H n 0)) (atTop ×ˢ 𝓝 (b 1))
      (𝓝 (phaseMark F k (b 1))))
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (b 1),
      G p.1 (p.2,H p.1 0 p.2) = C p.1 1 p.2)
    (ht : dist (b 1) a < R)
    (hm : ∀ᶠ n in atTop, Route (residual G k H n) (fun _ => a) R (gₙ n)) :
    ∀ᶠ n in atTop, fₙ n 1 = gₙ n 0 := by
  have hu := hf.tendsto_at 1
  exact attach_limit (t := 1) (s := 0) (b := b) hu hm ht (h.remove s hg hu hr hl he)

end LeanLibrary.EscapePaths
