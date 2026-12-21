module

public import LeanLibrary.ComplexDynamics.EscapePaths.DeepPath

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

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {x y : ℕ → ℂ → ℂ} {Z : ℕ → J → ℂ} {A₀ : ℂ}

/-- Only one local outgoing chart and its ordinary Abel equation are
needed to parametrize the lifted path. -/
def OutSector (F U : ℂ → ℂ) (V : Set ℂ) (A : ℂ) :=
  ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z ≠ 0, ‖reverseTime A z - n‖ ≤ ε*n →
    ∃ w ∈ V, U w = z ∧ w+1 ∈ V ∧ U (w+1) = F z

theorem PassageLimit.parametrize_of_inj (ho : IsOpen V) (hu₀ : AnalyticOnNhd ℂ U V)
    (hi₀ : InjOn U V) (hf : Continuous f)
    (hs : F (f 0) = f 1)
    (hm : ∀ t, ∃ w ∈ V, U w = f t ∧ w+1 ∈ V ∧ U (w+1) = F (f t)) :
    ∃ b, Continuous b ∧ (∀ t, b t ∈ V) ∧ b 1 = b 0 + 1 ∧ U ∘ b = f := by
  choose b hb hb' hi he using hm
  refine ⟨b,?_,hb,hi₀ (hb 1) (hi 0) ((hb' 1).trans (hs.symm.trans (he 0).symm)),funext hb'⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn := (exists_injOn_nhds_iff_deriv_ne_zero (hu₀ _ (hb t))).mp
    ⟨V,ho.mem_nhds (hb t),hi₀⟩
  have hu := (hu₀ _ (hb t)).hasStrictDerivAt.map_nhds_eq hn
  rw [hb'] at hu
  intro S hS
  have hh : U '' (S ∩ V) ∈ 𝓝 (f t) := by
    rw [← hu]
    exact image_mem_map (inter_mem hS (ho.mem_nhds (hb t)))
  apply mem_of_superset ((hf.continuousAt (x := t)).preimage_mem_nhds hh)
  rintro t' ⟨z,hz,he⟩
  change b t' ∈ S
  exact (hi₀ hz.2 (hb t') (he.trans (hb' t').symm)) ▸ hz.1

theorem PassageLimit.parametrize (h : PassageLimit a U V G) (hf : Continuous f)
    (hs : F (f 0) = f 1)
    (hm : ∀ t, ∃ w ∈ V, U w = f t ∧ w+1 ∈ V ∧ U (w+1) = F (f t)) :
    ∃ b, Continuous b ∧ (∀ t, b t ∈ V) ∧ b 1 = b 0 + 1 ∧ U ∘ b = f :=
  PassageLimit.parametrize_of_inj h.op h.hol h.inj hf hs hm

theorem Reference.launch (h : Reference F D K Z) (s : Sheet F D) (d : Cut K)
    (hs : Exterior F D Kᶜ) (hg : RootFamily a F D G) (hr : Reads F D G E)
    (p : BoundaryLoop D b) (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (ha : FirstAttachments F D Kᶜ G E (target (b 0)) W a)
    (hv : History F D (Z 0 0) (target (b 0)) (l+1)) (hd : Drift F A₀)
    (hu : PassageLimit a U V G) (hv' : OutSector F U V A₀) (hi : InTransit a V D G)
    (he : DeepRead D G E a) : Launch D G E W a := by
  obtain ⟨ε,hε,he'⟩ := hv'
  obtain ⟨n,⟨f,H,hf,hH,h0,h1,hh⟩,hn⟩ :=
    ((h.deep s d hs hg hr p hw hm ha hv hd hε).and he').exists
  obtain ⟨q,hq,hq',h₁,hf'⟩ := hu.parametrize hf.cont (by rw [h0,h1,h.shift])
    (fun t => hn _ (d.complement (hh t).1).1 (hh t).2)
  rw [← hf'] at hf
  exact ⟨U,V,q,H,l+n,hu,hf.outgoing hq h₁,hi,he,hH,hq'⟩

end LeanLibrary.EscapePaths
