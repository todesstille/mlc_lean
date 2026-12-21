module

public import LeanLibrary.ComplexDynamics.EscapePaths.ZeroInduction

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

open LeanLibrary.SectorReflection
open scoped ComplexConjugate
local notation "east" => Filter.comap Complex.re atTop


structure SignedRight (F : ℂ → ℂ) (D : Set ℂ) (s : ℂ) (g A : ℂ → ℂ)
    (b : ℂ) (r : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ A (far r)
  inside : MapsTo A (far r) D
  right : ∀ t ∈ far r, F (A t) = target (s*t)
  agree : EqOn A g (far r ∩ side s 0)
  limit : Tendsto A east (𝓝 b)

theorem shift_east (a : ℂ) : Tendsto (fun z : ℂ => z-a) east east := by
  apply tendsto_comap_iff.mpr
  apply Filter.tendsto_atTop.mpr
  intro t
  filter_upwards [east_gt (t+a.re)] with z hz
  change t ≤ (z-a).re
  rw [sub_re]; linarith

theorem WingReading.east (h : WingReading F D Y U L s c s g A Z₁ Z 0 R b₀ δ k m₁)
    (d : Port F D Y U L s c A₀ X)
    (hg : LogSheet X (component (filledDomain F D Y U L s c)) g s s 0) :
    SignedRight X (component (filledDomain F D Y U L s c)) s g
      (fun z => tipProjection Z s c (Z₁ (z-m₁))) (tipProjection Z s c b₀) (R+m₁) := by
  have ht (z) (hz : z ∈ far (R+m₁)) : z-m₁ ∈ far R := by
    change R + m₁ < z.re at hz
    change R < (z-m₁).re
    simpa [sub_re,lt_sub_iff_add_lt] using hz
  have hh (z) (hz : z ∈ far (R+m₁)) : z-m₁ ∈ wing s R := Or.inl (ht _ hz)
  refine ⟨fun z hz => (h.projection.1 _ (hh _ hz)).comp (f := fun z : ℂ => z-m₁)
    (analyticAt_id.fun_sub analyticAt_const),fun _ hz => h.projected d hg (hh _ hz),
    ?_,?_,h.projection.2.comp ((shift_east m₁).mono_right east_inlet)⟩
  · intro z hz
    rw [d.value _ _ (h.record d.sign (hh _ hz))]
    rcases d.sign with he|he
    · rw [he,one_mul,one_mul,sub_eq_add_neg,← Int.cast_neg,target_shift]
    rw [he,neg_one_mul,neg_one_mul,neg_sub,sub_eq_neg_add, target_shift]
  intro z hz
  have h₀ : z-m₁ ∈ quadrant s 0 :=
    ⟨h.full.later.trans (ht z hz.1),by
      rw [sub_eq_add_neg,← Int.cast_neg,side_shift hg.sign]
      exact hz.2⟩
  simpa only [sub_add_cancel] using (h.agrees _ ⟨h₀,hh _ hz.1⟩).symm

end LeanLibrary.EscapePaths
