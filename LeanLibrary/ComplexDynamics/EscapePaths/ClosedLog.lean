module

public import LeanLibrary.ComplexDynamics.EscapePaths.TurnPath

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

open TauCeti

def ClosedLog (b : J → ℂ) : Prop :=
  ∃ L : J → ℂ, Continuous L ∧ L 1 = L 0 ∧ ∀ t, Complex.exp (L t) = b t

theorem ClosedLog.slide {H : J × J → ℂ} (hc : Continuous H)
    (hn : ∀ p, H p ≠ 0) (he : ∀ t, H (t,1) = H (t,0))
    (h : ClosedLog (fun t => H (0,t))) : ClosedLog (fun t => H (1,t)) := by
  obtain ⟨L,hl,h0,ht⟩ := h
  let G : C(J × J,{z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p,hn p⟩,hc.subtype_mk _⟩
  let f : C(J,ℂ) := ⟨L,hl⟩
  have hh (t : J) : G (0,t) = ⟨Complex.exp (f t),Complex.exp_ne_zero _⟩ :=
    Subtype.ext (ht t).symm
  let Q := Complex.isCoveringMap_exp.liftHomotopy G f hh
  have hx (p : J × J) : Complex.exp (Q p) = H p :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts G f hh) p)
  have hy (t : J) : Q (0,t) = L t := Complex.isCoveringMap_exp.liftHomotopy_zero G f hh t
  have hm (t : J) : Continuous (fun x => Q (x,t)) :=
    Q.continuous.comp (continuous_id.prodMk continuous_const)
  have hs := Complex.isCoveringMap_exp.eq_of_comp_eq (hm 1) (hm 0)
    (funext fun t => Subtype.ext ((hx _).trans ((he t).trans (hx _).symm))) 0
    ((hy 1).trans (h0.trans (hy 0).symm))
  exact ⟨fun t => Q (1,t),Q.continuous.comp (continuous_const.prodMk continuous_id),
    congrFun hs 1,fun t => hx _⟩

theorem Loop.no_log (h : Loop D b) : ¬ ClosedLog (target ∘ b) := by
  rintro ⟨L,hl,h0,ht⟩
  let M (t : J) := kappa * (-b t) + (L 0 - kappa * (-b 0))
  have hm : Continuous M := (continuous_const.mul h.cont.neg).add continuous_const
  have he (t : J) : Complex.exp (M t) = Complex.exp (L t) := by
    have hu : Complex.exp (L 0) = Complex.exp (kappa * (-b 0)) := ht 0
    unfold M
    rw [Complex.exp_add,Complex.exp_sub,hu,div_self (Complex.exp_ne_zero _),mul_one]
    exact (ht t).symm
  have H := Complex.isCoveringMap_exp.eq_of_comp_eq hm hl
    (funext fun t => Subtype.ext (he t)) 0 (by unfold M; ring)
  have HH := congrFun H 1
  unfold M at HH
  rw [h0,h.shift] at HH
  apply kappa_size.2.2
  linear_combination -HH

end LeanLibrary.EscapePaths
