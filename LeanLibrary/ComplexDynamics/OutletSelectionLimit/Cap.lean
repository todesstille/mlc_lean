module

public import LeanLibrary.ComplexDynamics.OutgoingRigidity.Result

public import Mathlib.Topology.Compactness.CountablyCompact

/-! Normal families on expanding vertical strips. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutletSelectionLimit
open LeanLibrary.OutgoingRigidity LeanLibrary.AbelSampling LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}
variable {s₀ σ : ℕ → ℕ} {M : ℕ → ℝ} {a₀ : ℕ → ℂ}

theorem cap_inj (n : ℕ) : InjOn (cap n) right := by
  intro z hz y hy he
  have hn : (n:ℂ)+1 ≠ 0 := by
    intro ht
    have := congrArg Complex.re ht
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold cap at he
  have h := (div_eq_div_iff (cap_denom n hz) (cap_denom n hy)).mp (mul_left_cancel₀ hn he)
  apply mul_right_cancel₀ hn
  linear_combination h

def dichotomy (f : ℂ → ℂ) (A : Set ℂ) := InjOn f A ∨ ∃ b, ∀ z ∈ A, f z = b

theorem select_right (ha : ∀ n, AnalyticOnNhd ℂ (F n) (slab n))
    (hb : ∀ n, ∀ z ∈ slab n, ‖F n z‖ ≤ B) :
    ∃ s : ℕ → ℕ, ∃ g : ℂ → ℂ, StrictMono s ∧ AnalyticOnNhd ℂ g right ∧
      (∀ z ∈ right, Joint (F ∘ s) z (g z)) ∧
      ((∀ᶠ n in atTop, InjOn (F n) (slab n)) → dichotomy g right) := by
  let G (n : ℕ) := F n ∘ cap n
  have hd (n : ℕ) : AnalyticOnNhd ℂ (G n) right := (ha n).comp (cap_analytic n) (cap_maps n)
  have hl : TauCeti.IsLocallyBoundedOn G right := TauCeti.isLocallyBoundedOn_def.mpr
    (fun K hK _ => ⟨B,fun n z hz => hb n _ (cap_maps n (hK hz))⟩)
  obtain ⟨s,g,hs,hg,hu⟩ := TauCeti.montel right_open (fun n => (hd n).differentiableOn) hl
  have hg' := hg.analyticOnNhd right_open
  refine ⟨s,g,hs,hg',?_,?_⟩
  · intro z hz
    exact JointTransit.joint (f := F ∘ s) (fun _ hp => moving_evaluation hs hg' hu hp hz)
  intro hi
  apply TauCeti.hurwitz_injOn right_open right_connected
    (Eventually.of_forall fun n => (hd (s n)).differentiableOn) hu
  exact ((hs.tendsto_atTop.eventually hi).mono fun n hn =>
    hn.comp (cap_inj (s n)) (cap_maps (s n))).frequently

def flipAt (C : ℝ) (z : ℂ) := C-z

theorem flip_in (hz : z ∈ outlet C) : flipAt C z ∈ right := by
  simp [flipAt,right,show z.re < C from hz]

theorem flip_inj (C : ℝ) : Injective (flipAt C) := fun _ _ he => sub_right_inj.mp he

theorem flip_twice (C : ℝ) (z : ℂ) : flipAt C (flipAt C z) = z := sub_sub_cancel _ _

end LeanLibrary.OutletSelectionLimit
