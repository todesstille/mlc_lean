module

public import LeanLibrary.ComplexDynamics.EscapePaths.History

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

variable {d B x₀ : ℝ} {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

variable {x y : ℕ → ℂ → ℂ}

def hold (W : ℕ → J → ℂ → ℂ) (n : ℕ) (_ : J) := W n 0

theorem NearPath.hold_zero (h : NearPath a q W) :
    NearPath a (fun _ => q 0) (hold W) := by
  obtain ⟨r,hr,hc⟩ := h.joint
  refine ⟨continuous_const,h.hol.mono fun _ hh _ => hh 0,⟨r,hr,?_⟩,
    fun _ hε => (h.limit _ hε).mono fun _ hh _ => hh 0⟩
  filter_upwards [hc] with n hn
  exact hn.comp (continuous_const.prodMk continuous_snd).continuousOn
    (fun _ h => ⟨mem_univ _,h.2⟩)

/-- The finite backward history has an analytic continuation near the
root, unique as a germ even among candidates without regularity. -/
theorem History.realize (h : History F D v (q 0) k) (s : Sheet F D) (hs : Exterior F D S)
    (hr : S ⊆ regular_values) (hg : RootFamily a F D G) (hp : q 0 ∈ S)
    (hw : NearPath a q W) :
    ∃ C, NearPath a (fun _ => v) C ∧ RealHistory a G v k (tipOf C 0) (tipOf W 0) ∧
      ∀ x : ℕ → ℂ → ℂ, RealHistory a G v k x (tipOf W 0) →
        ∀ᶠ u in nearby a, x u.1 u.2 = C u.1 0 u.2 := by
  induction k generalizing v with
  | zero =>
    have hv : v = q 0 := h.value
    subst v
    exact ⟨hold W,hw.hold_zero,⟨hw.point 0,Eventually.of_forall fun _ => rfl⟩,
      fun _ hh => hh.hit⟩
  | succ k ih =>
    obtain ⟨B,hB,hb,hu⟩ := ih h.drop
    have hf : RegularPath F D (fun _ => v) (fun _ => F v) :=
      ⟨continuous_const,fun _ => h.start,fun _ => rfl,fun _ => hr (h.drop.exterior hs hp)⟩
    obtain ⟨C,hC⟩ := hf.lift s hg hB
    refine ⟨C,hC.path,⟨hC.path.point 0,?_⟩,?_⟩
    · filter_upwards [hC.value,hb.hit] with u hu he
      rw [iterate_succ_apply]
      change (frozen G u.1 u.2)^[k] (G u.1 (u.2,C u.1 0 u.2)) = _
      rw [hu]
      exact he
    · intro x hx
      exact hC.attach (t := 0) hx.limit (hu _ (hx.drop hg h.start))

theorem RealHistory.compact (h : RealHistory a G v k x y)
    (hv : History F D v p k) (s : Sheet F D) (hg : RootFamily a F D G) :
    ∃ M ⊆ D, IsCompact M ∧ ∀ᶠ u in nearby a, ∀ i < k,
      (frozen G u.1 u.2)^[i] (x u.1 u.2) ∈ M := by
  induction k generalizing x v with
  | zero => exact ⟨∅,empty_subset _,isCompact_empty,Eventually.of_forall fun _ i hi => by omega⟩
  | succ k ih =>
    obtain ⟨M,hm,hc,he⟩ := ih (h.drop hg hv.start) hv.drop
    obtain ⟨r,hr,hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (s.op.mem_nhds hv.start)
    refine ⟨closedBall v r ∪ M,union_subset hR hm,(isCompact_closedBall _ _).union hc,?_⟩
    filter_upwards [he,h.limit.eventually (closedBall_mem_nhds _ hr)] with u hh hu i hi
    cases i with
    | zero => exact Or.inl hu
    | succ i =>
      rw [iterate_succ_apply]
      exact Or.inr (hh i (by omega))

end LeanLibrary.EscapePaths
