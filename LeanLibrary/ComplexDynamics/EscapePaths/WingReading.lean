module

public import LeanLibrary.ComplexDynamics.EscapePaths.WingDisk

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


theorem FullBranch.enlarge (h : FullBranch F D U A Z₁ η₀ r R b₀) (h' : R ≤ τ) :
    FullBranch F D U A Z₁ η₀ r τ b₀ :=
  ⟨h.later.trans_le h',h.outside,h.hol.mono (wing_mono h'),h.inside.mono_left (wing_mono h'),
    fun _ ht => h.value _ (wing_mono h' ht),h.limit,h.agree.mono
      (inter_subset_inter Subset.rfl (wing_mono h'))⟩

def tipProjection (Z : ℂ → ℂ) (s c t : ℂ) := target (s * Z t + c)

theorem TipSection.regular (h : TipSection F D Y L Z v δ k) (s c : ℂ) :
    AnalyticOnNhd ℂ (tipProjection Z s c) (ball v δ) := by
  intro t ht
  exact (target_analytic _).comp (f := fun t => s*Z t+c)
    ((analyticAt_const.fun_mul (h.hol _ ht)).fun_add analyticAt_const)

theorem TipSection.record (h : TipSection F D Y L Z v δ k) (hs : s = 1 ∨ s = -1)
    (ht : z ∈ inlet) (hp : p ∈ ball v δ) (hp' : p ∈ D) (he : F p = U (z+1)) :
    recorded F D Y U L s c (tipProjection Z s c p) (target (s*z)) :=
  ⟨_,h.inside hp,z+1,by simpa using inlet_succ ht 1,k+1,rfl,(h.history _ hp).snoc hp' he,
    by simpa using (signed_shift hs z 1).symm⟩

structure WingReading (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ)
    (s c η₀ : ℂ) (g A Z₁ Z : ℂ → ℂ) (r R : ℝ) (b₀ : ℂ) (δ : ℝ) (k : ℕ) (m₁ : ℤ)
    : Prop where
  branch : OtherBranch F D U A η₀ r
  full : FullBranch F D U A Z₁ η₀ r R b₀
  section_at : TipSection F D Y L Z b₀ δ k
  image : MapsTo Z₁ (wing η₀ R) (ball b₀ δ)
  agrees : ∀ t ∈ quadrant η₀ r ∩ wing η₀ R, g (t+m₁) = tipProjection Z s c (Z₁ t)

theorem WingReading.record (h : WingReading F D Y U L s c η₀ g A Z₁ Z r R b₀ δ k m₁)
    (hs : s = 1 ∨ s = -1) (ht : z ∈ wing η₀ R) :
    recorded F D Y U L s c (tipProjection Z s c (Z₁ z)) (target (s*z)) :=
  h.section_at.record hs (wing_inlet (h.branch.nonneg.trans h.full.later.le) ht)
    (h.image ht) (h.full.inside ht) (h.full.value _ ht)

end LeanLibrary.EscapePaths
