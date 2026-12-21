module

public import LeanLibrary.ComplexDynamics.EscapePaths.ArmCross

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

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

theorem Support.along_boundary (h : Support F D G E b W) (s : Sheet F D) (d : DisksAt F D 1)
    (p : BoundaryLoop D b) (ht : Turns F D b) (hp : Physical E Pₙ)
    (hc : IsCompact K) (hk : K ⊆ D) (hc' : IsCompact M) (hm : M ⊆ D)
    (hφ : Tendsto φ atTop atTop) (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 w))
    (hf : ∀ᶠ n in atTop, FreeEnd G E W (-1) i K (φ n) (x n))
    (hg : ∀ᶠ n in atTop, FreeEnd G E W 1 j M (φ n) (y n)) :
    ∃ R ≥ 2, ∀ᶠ n in atTop, Crossing (Pₙ (φ n)) R := by
  have ha := h.family.free_limit h.motion hφ hx hc hk hf
  have hw := h.family.free_limit h.motion hφ hy hc' hm hg
  obtain ⟨S,u',w',hs,hu',hw',h₀⟩ :=
    (h.reduce_boundary s d p ht ha).trans (h.reduce_boundary s d p ht hw).symm
  obtain ⟨B,hB⟩ := hs.isBounded.exists_norm_le
  refine ⟨max 2 B,le_max_left _ _,?_⟩
  have h₁ := hu'.exact_along hφ hx (hf.mono fun _ hr => hr.hit)
  have h₂ := hw'.exact_along hφ hy (hg.mono fun _ hr => hr.hit)
  filter_upwards [hφ.eventually h₀,hφ.eventually (hp (max 2 B)),hf,hg,h₁,h₂]
    with n hn hP hf' hg' h₁' h₂'
  refine arm_cross hf' hg' (S := S) ?_
    (fun z hz => (hB z hz).trans (le_max_right _ _)) (le_max_left _ _) hP
  rw [h₁',h₂']; exact hn

theorem Support.along (h : Support F D G E b W) (s : Sheet F D) (d : DisksAt F D 1)
    (p : Loop D b) (ht : Turns F D b) (hp : Physical E Pₙ)
    (hc : IsCompact K) (hk : K ⊆ D) (hc' : IsCompact M) (hm : M ⊆ D)
    (hφ : Tendsto φ atTop atTop) (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 w))
    (hf : ∀ᶠ n in atTop, FreeEnd G E W (-1) i K (φ n) (x n))
    (hg : ∀ᶠ n in atTop, FreeEnd G E W 1 j M (φ n) (y n)) :
    ∃ R ≥ 2, ∀ᶠ n in atTop, Crossing (Pₙ (φ n)) R :=
  h.along_boundary s d p.boundary ht hp hc hk hc' hm hφ hx hy hf hg

theorem crossing_mono {B : ℝ} (h : Crossing F R) (hB : R ≤ B) : Crossing F B := by
  obtain ⟨S,u,w,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨S,u,w,h₀,h₁,h₂,h₃,fun z hz => (h₄ z hz).trans hB,h₅⟩

theorem Support.uniform_boundary (h : Support F D G E b W) (s : Sheet F D) (d : DisksAt F D 1)
    (p : BoundaryLoop D b) (ht : Turns F D b) (hp : Physical E Pₙ)
    (hc : IsCompact K) (hk : K ⊆ D) (hc' : IsCompact M) (hm : M ⊆ D)
    (hf : ∀ᶠ n in atTop, ∃ z, FreeEnd G E W (-1) i K n z)
    (hg : ∀ᶠ n in atTop, ∃ z, FreeEnd G E W 1 j M n z) :
    ∃ R ≥ 2, ∀ᶠ n in atTop, Crossing (Pₙ n) R := by
  by_contra hn
  have bad (k : ℕ) : ∃ n ≥ k, ∃ u v,
      FreeEnd G E W (-1) i K n u ∧ FreeEnd G E W 1 j M n v ∧ ¬ Crossing (Pₙ n) (k+2) := by
    by_contra! h'
    refine hn ⟨k+2,by simp,?_⟩
    filter_upwards [hf,hg,eventually_ge_atTop k] with n ha hb hn
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact h' n hn u v hu hv
  choose φ hφ x y hx hy he using bad
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hb (n : ℕ) : (x n,y n) ∈ closedBall (0:ℂ) 2 ×ˢ closedBall (0:ℂ) 2 := by
    constructor
    · rw [mem_closedBall_zero_iff]; have := (hx n).bounded; norm_num at this; exact this
    · rw [mem_closedBall_zero_iff]; have := (hy n).bounded; norm_num at this; exact this
  obtain ⟨z,_,ψ,hψ,hz⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).tendsto_subseq
      (x := fun n => (x n,y n)) hb
  obtain ⟨R,_,hR⟩ := h.along_boundary s d p ht hp hc hk hc' hm (hφ'.comp hψ.tendsto_atTop)
    (x := x ∘ ψ) (y := y ∘ ψ) (continuous_fst.continuousAt.tendsto.comp hz)
      (continuous_snd.continuousAt.tendsto.comp hz)
    (Eventually.of_forall fun n => hx (ψ n)) (Eventually.of_forall fun n => hy (ψ n))
  obtain ⟨n,ha,hh⟩ := (hR.and (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    hψ.tendsto_atTop).eventually (eventually_ge_atTop R))).exists
  exact he (ψ n) (crossing_mono ha (by change R ≤ (ψ n:ℝ) at hh; linarith))

theorem Support.uniform (h : Support F D G E b W) (s : Sheet F D) (d : DisksAt F D 1)
    (p : Loop D b) (ht : Turns F D b) (hp : Physical E Pₙ)
    (hc : IsCompact K) (hk : K ⊆ D) (hc' : IsCompact M) (hm : M ⊆ D)
    (hf : ∀ᶠ n in atTop, ∃ z, FreeEnd G E W (-1) i K n z)
    (hg : ∀ᶠ n in atTop, ∃ z, FreeEnd G E W 1 j M n z) :
    ∃ R ≥ 2, ∀ᶠ n in atTop, Crossing (Pₙ n) R :=
  h.uniform_boundary s d p.boundary ht hp hc hk hc' hm hf hg

end LeanLibrary.EscapePaths
