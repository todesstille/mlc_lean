module

public import LeanLibrary.ComplexDynamics.EscapePaths.AttachPreimages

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

theorem Sheet.regular_path (s : Sheet F D) (hq : Continuous q)
    (hr : ∀ t, q t ∈ regular_values) (hv : v ∈ D) (he : F v = q 0) :
    ∃ f, RegularPath F D f q ∧ f 0 = v := by
  let A := D.indicator F
  have ha : A v = q 0 := (indicator_of_mem hv F).trans he
  let γ : C(J,regular_values) := ⟨fun t => ⟨q t,hr t⟩,hq.subtype_mk _⟩
  let u : A ⁻¹' regular_values := ⟨v,show A v ∈ regular_values from ha.symm ▸ hr 0⟩
  have h₀ := s.cover.isCoveringMap_restrictPreimage regular_values
  let L := h₀.liftPath γ u (Subtype.ext ha.symm)
  refine ⟨Subtype.val ∘ L,⟨continuous_subtype_val.comp L.continuous,
    fun t => s.on_cover (L t).property,?_,hr⟩,?_⟩
  · intro t
    rw [comp_apply,← indicator_of_mem (s.on_cover (L t).property) F]
    exact congrArg Subtype.val (congrFun (h₀.liftPath_lifts γ u (Subtype.ext ha.symm)) t)
  exact congrArg Subtype.val (h₀.liftPath_zero γ u (Subtype.ext ha.symm))

def moveOnce (G : ℕ → ℂ × ℂ → ℂ) (x : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  G n (z,x n z)

theorem RootFamily.step (h : RootFamily a F D G) (hv : v ∈ D)
    (hx : Tendsto (uncurry x) (nearby a) (𝓝 v)) :
    Tendsto (uncurry (moveOnce G x)) (nearby a) (𝓝 (F v)) :=
  (h.limit _ hv).comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds hx))

theorem FirstAttachments.back (h : FirstAttachments F D S G E p W a)
    (s : Sheet F D) (hs : Exterior F D S) (hr : S ⊆ regular_values)
    (hg : RootFamily a F D G) (he : Reads F D G E) (hv : v ∈ D)
    (hx : Tendsto (uncurry x) (nearby a) (𝓝 v))
    (hj : JoinedNear a E S (F v) p (moveOnce G x) (tipOf W 0)) :
    JoinedNear a E S v p x (tipOf W 0) := by
  obtain ⟨q,C,hc,hm,hq,hp,h₀⟩ := hj
  obtain ⟨f,hf,hf₀⟩ := s.regular_path hc.cont (fun t => hr (hm t)) hv hq.symm
  obtain ⟨H,hH⟩ := hf.lift s hg hc
  have ho := hH.out hf s he (h₀.mono fun _ hh => hh.2.2)
  have ht := hH.attach (t := 0) (x := x) (by rwa [hf₀]) (h₀.mono fun _ hh => hh.1.symm)
  have h₁ := h _ (hf.inside 1) ((hf.value 1).trans hp) (tipOf H 1) (hH.path.point 1)
    ((hH.value.and h₀).mono fun _ hh => (hh.1 1).trans hh.2.2.1)
  apply JoinedNear.trans _ h₁
  refine ⟨f,H,hH.path,fun t => hs.back _ (hf.inside t) (by rw [hf.value]; exact hm t),
    hf₀,rfl,?_⟩
  filter_upwards [ht,ho] with u hu hv using ⟨hu.symm,rfl,fun t => (hv t).2⟩

end LeanLibrary.EscapePaths
