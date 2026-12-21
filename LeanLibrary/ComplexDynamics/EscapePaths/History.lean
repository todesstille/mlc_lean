module

public import LeanLibrary.ComplexDynamics.EscapePaths.AlongHistory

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

structure History (F : ℂ → ℂ) (D : Set ℂ) (v p : ℂ) (k : ℕ) : Prop where
  inside : ∀ i < k, F^[i] v ∈ D
  value : F^[k] v = p

structure RealHistory (a : ℂ) (G : ℕ → ℂ × ℂ → ℂ) (v : ℂ)
    (k : ℕ) (x y : ℕ → ℂ → ℂ) : Prop where
  limit : Tendsto (uncurry x) (nearby a) (𝓝 v)
  hit : ∀ᶠ u in nearby a, (frozen G u.1 u.2)^[k] (x u.1 u.2) = y u.1 u.2

theorem History.start (h : History F D v p (k+1)) : v ∈ D := h.inside 0 (Nat.succ_pos k)

theorem History.drop (h : History F D v p (k+1)) : History F D (F v) p k := by
  refine ⟨fun i hi => ?_,?_⟩
  · rw [← iterate_succ_apply]; exact h.inside _ (by omega)
  rw [← iterate_succ_apply]; exact h.value

theorem History.exterior (h : History F D v p k) (hs : Exterior F D S) (hp : p ∈ S) :
    v ∈ S := by
  induction k generalizing v with
  | zero => exact (show v = p from h.value).symm ▸ hp
  | succ k ih => exact hs.back _ h.start (ih h.drop)

theorem RealHistory.drop (h : RealHistory a G v (k+1) x y)
    (hg : RootFamily a F D G) (hv : v ∈ D) :
    RealHistory a G (F v) k (moveOnce G x) y :=
  ⟨hg.step hv h.limit,h.hit.mono fun _ hh => by rw [iterate_succ_apply] at hh; exact hh⟩

theorem FirstAttachments.history (h : FirstAttachments F D S G E p W a)
    (s : Sheet F D) (hs : Exterior F D S) (hr : S ⊆ regular_values)
    (hg : RootFamily a F D G) (he : Reads F D G E) (hp : p ∈ S)
    (hw : TargetMotion E q W) (h0 : q 0 = p)
    (hv : History F D v p k) (hx : RealHistory a G v k x (tipOf W 0)) :
    JoinedNear a E S v p x (tipOf W 0) := by
  induction k generalizing v x with
  | zero =>
    have hv' : v = p := hv.value
    have hu := hw.near a
    let B := fun n (_ : J) => W n 0
    have hb : NearPath a (fun _ => p) B := by
      obtain ⟨r,hr,hc⟩ := hu.joint
      refine ⟨continuous_const,hu.hol.mono fun _ hh _ => hh 0,⟨r,hr,?_⟩,?_⟩
      · filter_upwards [hc] with n hn
        exact hn.comp (continuous_const.prodMk continuous_snd).continuousOn
          (fun _ h => ⟨mem_univ _,h.2⟩)
      · intro ε hε
        filter_upwards [hu.limit ε hε] with z hz t
        simpa [B,h0] using hz 0
    refine ⟨_,_,hb,fun _ => hp,hv'.symm,rfl,?_⟩
    filter_upwards [hx.hit,hw.external a] with z hz hh using ⟨hz.symm,rfl,fun _ => hh 0⟩
  | succ k ih => exact h.back s hs hr hg he hv.start hx.limit (ih hv.drop (hx.drop hg hv.start))

end LeanLibrary.EscapePaths
