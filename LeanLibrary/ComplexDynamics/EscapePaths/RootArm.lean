module

public import LeanLibrary.ComplexDynamics.EscapePaths.TailPieces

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

/-- The selected endpoint is at fixed finite length and all earlier
marks lie in a single compact subset of the limiting domain. -/
structure FreeEnd (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ)
    (W : ℕ → J → ℂ → ℂ) (a : ℂ) (k : ℕ) (M : Set ℂ) (n : ℕ) (w : ℂ) : Prop where
  bounded : ‖w‖ ≤ ‖a‖+1
  arm : ∃ S ⊆ escaping E n, Arm S a w (‖a‖+1)
  active : ∀ i < k, moved G i n w ∈ M
  hit : moved G k n w = W n 0 w

theorem pieces_arm (hb : Continuous b)
    (hp : ∀ k ≥ N, ∃ f, Piece G E C W a b r l n k M f) :
    ∃ w, FreeEnd G E W a (N+l) M n w := by
  choose f hf using fun i : ℕ => hp (N+i) (Nat.le_add_right _ _)
  let u := fun i => sample a (N+i) (f i)
  have hc : ∀ i, Continuous (u i) := fun i => (hf i).cont
  have he (i : ℕ) : u i 0 = u (i+1) 1 :=
    (hf i).next _ (hf (i+1)).route
  have ht : TendstoUniformly u (fun _ => a) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have hl := Metric.tendstoUniformlyOn_iff.mp
      (tune_limit a (disks_compact hb r).isBounded) _ hε
    have H : Tendsto (fun i : ℕ => N+i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
    filter_upwards [H.eventually hl] with i hi t
    exact hi _ ((hf i).route.mem t)
  have hh := chain_arm hc he (fun i => (hf i).bd) ht
  refine ⟨u 0 1,(hf 0).bd 1,⟨_,?_,hh⟩,(hf 0).active,(hf 0).hit⟩
  intro z hz
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hz
  exact (hf i).out t

/-- All k above the chosen threshold are glued before the family
index is sent to infinity. The free length is independent of it. -/
theorem PassageLimit.arm (h : PassageLimit a U V G) (ho : Outgoing a U b C)
    (hi : InTransit a V D G) (hd : DeepRead D G E a) (hr : ReturnTo a D G E C W l)
    (hb : ∀ t, b t ∈ V) :
    ∃ M ⊆ D, IsCompact M ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ w, FreeEnd G E W a (N+l) M n w := by
  obtain ⟨r,δ,_,hw⟩ := h.window ho.cont hb zero_lt_one
  obtain ⟨M,hM,hc,N,hN⟩ := h.pieces ho hi hd hr hw
  exact ⟨M,hM,hc,N,fun n hn => pieces_arm ho.cont (hN n hn)⟩

end LeanLibrary.EscapePaths
