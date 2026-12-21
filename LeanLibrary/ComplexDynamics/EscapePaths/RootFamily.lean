module

public import LeanLibrary.ComplexDynamics.EscapePaths.NearPath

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

/-- Local convergence for an inverse branch. Applies also to the
repelling coordinate, where no global covering assertion is needed. -/
structure RootFamily (a : ℂ) (F : ℂ → ℂ) (D : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) : Prop where
  analytic : ∀ w ∈ D, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w), AnalyticAt ℂ (G p.1) p.2
  limit : ∀ w ∈ D, Tendsto (uncurry G) (atTop ×ˢ 𝓝 (a,w)) (𝓝 (F w))

theorem Family.at_root (h : Family F D G) (ha : turn a = 1) : RootFamily a F D G := by
  refine ⟨h.analytic a,fun w hw => ?_⟩
  simpa only [ha,one_mul] using h.limit a w hw

theorem near_compact {A : Type} [TopologicalSpace A] {S : Set A} (hc : IsCompact S)
    {P : ℕ × ℂ × A → Prop} (hp : ∀ z ∈ S, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z), P p) :
    ∀ᶠ p in nearby a, ∀ z ∈ S, P (p.1,p.2,z) := by
  let Q := fun p : (ℕ × ℂ) × A => P (p.1.1,p.1.2,p.2)
  have he (z) (hz : z ∈ S) : ∀ᶠ p in (nearby a) ×ˢ 𝓝 z, Q p := by
    have H : Tendsto (fun p : (ℕ × ℂ) × A => (p.1.1,p.1.2,p.2)) ((nearby a) ×ˢ 𝓝 z)
        (atTop ×ˢ 𝓝 (a,z)) :=
      (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
    exact H.eventually (hp _ hz)
  have hh : ∀ᶠ p in (nearby a) ×ˢ 𝓝ˢ S, Q p := hc.mem_prod_nhdsSet_of_forall he
  obtain ⟨_,ha,_,hb,he'⟩ := eventually_prod_iff.mp hh
  filter_upwards [ha] with p hn z hz using he' hn (subset_of_mem_nhdsSet hb hz)

theorem RootFamily.compact (h : RootFamily a F D G) (hf : AnalyticOnNhd ℂ F D)
    (hc : IsCompact K) (hk : K ⊆ D) (he : 0 < ε) :
    ∀ᶠ p in nearby a, ∀ w ∈ K, AnalyticAt ℂ (G p.1) (p.2,w) ∧
      ‖G p.1 (p.2,w) - F w‖ ≤ ε := by
  refine near_compact (a := a) hc (P := fun p => AnalyticAt ℂ (G p.1) p.2 ∧
    ‖G p.1 p.2 - F p.2.2‖ ≤ ε) ?_
  intro w hw
  have ht := (hf w (hk hw)).continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp (show Tendsto Prod.snd
      ((atTop : Filter ℕ) ×ˢ 𝓝 (a,w)) (𝓝 (a,w)) from tendsto_snd))
  have hl := ((h.limit w (hk hw)).sub ht).norm
  rw [sub_self,norm_zero] at hl
  exact (h.analytic w (hk hw)).and (hl.eventually (ge_mem_nhds he))

theorem fit_disks (h : Window F D (range b) r δ) : disks b r ⊆ D := by
  intro u hu
  obtain ⟨t,ht⟩ := mem_iUnion.mp hu
  exact h.fits _ (mem_range_self t) ht

end LeanLibrary.EscapePaths
