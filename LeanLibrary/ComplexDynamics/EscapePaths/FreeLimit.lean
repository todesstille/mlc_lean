module

public import LeanLibrary.ComplexDynamics.EscapePaths.RootArm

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

theorem Family.active_limit (h : Family F D G) (hφ : Tendsto φ atTop atTop)
    (hx : Tendsto x atTop (𝓝 u)) (hc : IsCompact M) (hm : M ⊆ D)
    (ha : ∀ᶠ n in atTop, ∀ i < k, moved G i (φ n) (x n) ∈ M) :
    u ∈ phaseDomain F D k := by
  induction k with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    have hh := ih (ha.mono fun _ hn i hi => hn i (Nat.lt_succ_of_lt hi))
    have ht := (h.marks hh).2.comp (hφ.prodMk hx)
    have hw := hc.isClosed.mem_of_tendsto ht (ha.mono fun _ hn => hn k (Nat.lt_succ_self _))
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
    · exact hm hw
    · exact hh _ hl

theorem TargetMotion.at_phase (h : TargetMotion E q W) (hφ : Tendsto φ atTop atTop)
    (hx : Tendsto x atTop (𝓝 u)) (t : J) :
    Tendsto (fun n => W (φ n) t (x n)) atTop (𝓝 (q t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := Metric.tendstoUniformlyOn_iff.mp
    (h.limit _ (isCompact_closedBall u 1)) ε he
  filter_upwards [hφ.eventually hh,hx.eventually (closedBall_mem_nhds _ one_pos)] with n hn hm
  rw [dist_comm]; exact hn (t,x n) ⟨mem_univ _,hm⟩

theorem Family.free_limit (h : Family F D G) (ht : TargetMotion E q W)
    (hφ : Tendsto φ atTop atTop) (hx : Tendsto x atTop (𝓝 u))
    (hc : IsCompact M) (hm : M ⊆ D)
    (ha : ∀ᶠ n in atTop, FreeEnd G E W a k M (φ n) (x n)) :
    turn u ∈ Fiber F D (q 0) k := by
  have hu := h.active_limit hφ hx hc hm (ha.mono fun _ h => h.active)
  exact ⟨hu,tendsto_nhds_unique_of_eventuallyEq ((h.marks hu).2.comp (hφ.prodMk hx))
    (ht.at_phase hφ hx 0) (ha.mono fun _ h => h.hit)⟩

theorem Realizes.exact_along (h : Realizes G W k u x) (hφ : Tendsto φ atTop atTop)
    (hy : Tendsto y atTop (𝓝 u))
    (he : ∀ᶠ n in atTop, moved G k (φ n) (y n) = W (φ n) 0 (y n)) :
    y =ᶠ[atTop] x ∘ φ := by
  obtain ⟨r,hr,h₀⟩ := h.unique
  filter_upwards [hφ.eventually h₀,he,hy.eventually (closedBall_mem_nhds _ hr)]
    with n hn hm ht using hn _ ht hm

end LeanLibrary.EscapePaths
