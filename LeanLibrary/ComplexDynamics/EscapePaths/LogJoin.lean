module

public import LeanLibrary.ComplexDynamics.EscapePaths.SectorEntry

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

/-- Specifying both lifts of the endpoints fixes the integer class
of the path, while physical endpoints are fixed as germs. -/
def JoinedLog (a : ℂ) (E : ℕ → ℂ → Set ℂ) (S : Set ℂ) (u v : ℂ)
    (x y : ℕ → ℂ → ℂ) :=
  ∃ b C, Continuous b ∧ NearPath a (target ∘ b) C ∧ (∀ t, target (b t) ∈ S) ∧
    b 0 = u ∧ b 1 = v ∧ ∀ᶠ p in nearby a, C p.1 0 p.2 = x p.1 p.2 ∧
      C p.1 1 p.2 = y p.1 p.2 ∧ ∀ t, C p.1 t p.2 ∈ E p.1 p.2

theorem NearPath.reverse (h : NearPath a q C) :
    NearPath a (q ∘ unitInterval.symm) (fun n => C n ∘ unitInterval.symm) := by
  obtain ⟨r,hr,hc⟩ := h.joint
  refine ⟨h.cont.comp unitInterval.continuous_symm,h.hol.mono fun _ hh _ => hh _,
    ⟨r,hr,?_⟩,fun _ hε => (h.limit _ hε).mono fun _ hh _ => hh _⟩
  filter_upwards [hc] with n hn
  exact hn.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
    continuous_snd).continuousOn (fun _ hx => ⟨mem_univ _,hx.2⟩)

theorem JoinedLog.symm (h : JoinedLog a E S u v x y) : JoinedLog a E S v u y x := by
  obtain ⟨b,C,hb,hc,hs,h0,h1,he⟩ := h
  refine ⟨b ∘ unitInterval.symm,_,hb.comp unitInterval.continuous_symm,hc.reverse,
    fun _ => hs _,by simpa using h1,by simpa using h0,?_⟩
  filter_upwards [he] with p hp
  exact ⟨by simpa using hp.2.1,by simpa using hp.1,fun t => hp.2.2 _⟩

theorem JoinedLog.trans {z : ℕ → ℂ → ℂ} (h : JoinedLog a E S u v x y)
    (h' : JoinedLog a E S v w y z) : JoinedLog a E S u w x z := by
  obtain ⟨b,C,hb,hc,hs,h0,h1,he⟩ := h
  obtain ⟨f,W,hf,hw,ht,h0',h1',he'⟩ := h'
  have hm := h1.trans h0'.symm
  have hh := hc.splice hw (congrArg target hm)
    ((he.and he').mono fun _ hp => hp.1.2.1.trans hp.2.1.symm)
  have heq : splice (target ∘ b) (target ∘ f) = target ∘ splice b f := by
    funext t; simp only [splice,comp_apply]; split <;> rfl
  rw [heq] at hh
  refine ⟨_,_,splice_cont hb hf hm,hh,?_,by simpa using h0,by simpa using h1',?_⟩
  · intro t
    unfold splice
    split
    · exact hs _
    · exact ht _
  filter_upwards [he,he'] with p hu hv
  unfold follow
  rw [splice_start,splice_end]
  refine ⟨hu.1,hv.2.1,fun t => ?_⟩
  unfold splice
  split
  · exact hu.2.2 _
  · exact hv.2.2 _

theorem JoinedLog.shift (h : JoinedLog a E S u v x y) (m : ℤ) :
    JoinedLog a E S (u+m) (v+m) x y := by
  obtain ⟨b,C,hb,hc,hs,h0,h1,he⟩ := h
  refine ⟨fun t => b t + m,C,hb.add continuous_const,?_,?_,by simp [h0],by simp [h1],he⟩
  · rwa [show target ∘ (fun t => b t + m) = target ∘ b from funext fun _ => target_shift _ _]
  · intro t; rw [target_shift]; exact hs _

end LeanLibrary.EscapePaths
