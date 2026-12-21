module

public import LeanLibrary.ComplexDynamics.EscapePaths.BothEnds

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


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}

variable {Z : ℂ → ℂ}

variable {η₀ : ℂ} {m₁ : ℤ}

variable {Z₁ : ℂ → ℂ} {b₀ : ℂ} {σ : J → J}


local notation "east" => Filter.comap Complex.re atTop

theorem east_inlet : east ≤ infinityInlet := by
  refine le_inf (map_le_iff_le_comap.mp ?_) (le_principal_iff.mpr (east_gt 0))
  exact tendsto_atTop.mpr fun r => (east_gt r).mono fun _ hz => hz.le.trans (re_le_norm _)

theorem east_add (u : ℂ) : Tendsto (fun n : ℕ => u+n) atTop east := by
  apply tendsto_comap_iff.mpr
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (b-u.re))] with n hn
  change b ≤ (u+n).re
  rw [add_re,natCast_re]
  exact sub_le_iff_le_add'.mp hn

theorem WingReading.projection (h : WingReading F D Y U L s c η₀ g A Z₁ Z r R b₀ δ k m₁) :
    AnalyticOnNhd ℂ (tipProjection Z s c ∘ Z₁) (wing η₀ R) ∧
    Tendsto (tipProjection Z s c ∘ Z₁) infinityInlet (𝓝 (tipProjection Z s c b₀)) :=
  ⟨(h.section_at.regular s c).comp h.full.hol h.image,
    ((h.section_at.regular s c) _ (mem_ball_self h.section_at.pos)).continuousAt.tendsto.comp
      h.full.limit⟩

theorem WingReading.projected (h : WingReading F D Y U L s c η₀ g A Z₁ Z r R b₀ δ k m₁)
    (d : Port F D Y U L s c A₀ X)
    (hg : LogSheet X (component (filledDomain F D Y U L s c)) g s η₀ r) :
    MapsTo (tipProjection Z s c ∘ Z₁) (wing η₀ R) (component (filledDomain F D Y U L s c)) := by
  have hr := hg.nonneg.trans h.full.later.le
  obtain ⟨u,hu,hu'⟩ := quadrant_point hg.sign hr
  have hm := hg.translate d.sign m₁
  have h₀ : u ∈ quadrant η₀ r := ⟨hu'.1,side_mono h.full.later.le hu'.2⟩
  apply in_component _ h.projection.1.continuousOn (wing_connected hg.sign hr)
    (show u ∈ wing η₀ R from Or.inl hu)
  · rw [comp_apply,← h.agrees u ⟨h₀,Or.inl hu⟩]
    exact hm.inside h₀.2
  exact fun _ ht => Or.inr ⟨_,h.record d.sign ht⟩

theorem WingReading.outside (h : WingReading F D Y U L s c η₀ g A Z₁ Z r R b₀ δ k m₁)
    (d : Port F D Y U L s c A₀ X) :
    tipProjection Z s c b₀ ∉ component (filledDomain F D Y U L s c) := by
  intro hv
  have hh (t : ℂ) : X (tipProjection Z s c b₀) = target (s*t) := by
    have hl := (d.sheet.hol _ hv).continuousAt.tendsto.comp
      (h.projection.2.comp ((east_add t).mono_right east_inlet))
    apply tendsto_nhds_unique hl
    apply tendsto_const_nhds.congr'
    filter_upwards [(east_add t).eventually (east_gt R)] with n hn
    exact (signed_shift d.sign t n).symm.trans (d.value _ _ (h.record d.sign (Or.inl hn))).symm
  obtain ⟨j,hj⟩ := target_diff ((hh I).symm.trans (hh 0))
  have he := congrArg Complex.im hj
  rcases d.sign with hs|hs <;> norm_num [hs] at he

end LeanLibrary.EscapePaths
