module

public import LeanLibrary.ComplexDynamics.EscapePaths.MarkedReference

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

/-- The order on the cut runs from the parabolic end to the marked
value. Strict decrease suffices; no rate or smoothness at the end. -/
structure InvariantArc (F : ℂ → ℂ) (D : Set ℂ) (q : J → ℂ) (σ : J → J) : Prop where
  cont : Continuous q
  start : q 0 = 0
  stop : q 1 = 1
  nonzero : ∀ t > 0, q t ≠ 0
  inside : ∀ t, q t ∈ D
  motion : Continuous σ
  step : ∀ t, F (q t) = q (σ t)
  order : ∀ t > 0, 0 < σ t ∧ σ t < t

variable {σ : J → J}

theorem InvariantArc.cut (h : InvariantArc F D q σ) : Cut (range q) := by
  let _ : ContractibleSpace J :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  exact ⟨isPathConnected_range h.cont,(isCompact_range h.cont).isClosed,⟨0,h.start⟩,⟨1,h.stop⟩⟩

theorem InvariantArc.exterior (h : InvariantArc F D q σ) : Exterior F D (range q)ᶜ := by
  constructor
  · rintro _ hz ⟨t,rfl⟩
    exact hz (h.inside t)
  · rintro _ _ hz ⟨t,rfl⟩
    exact hz ⟨σ t,(h.step t).symm⟩

theorem InvariantArc.bounded (h : InvariantArc F D q σ) (ha : Drift F A₀) :
    ∃ B : ℝ, ∀ z ∈ range q, (reverseTime A₀ z).re ≤ B := by
  let T (t : J) := (reverseTime A₀ (q t)).re
  have hd (t : J) (ht : 0 < t) : ContinuousOn T (Icc t 1) := by
    exact continuous_re.comp_continuousOn ((continuousOn_const.mul h.cont.continuousOn).inv₀
      (fun z hz => mul_ne_zero ha.1 (h.nonzero _ (ht.trans_le hz.1))))
  have he : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [h.start] using (h.cont.continuousAt (x := 0)).tendsto
  obtain ⟨v,hv,hh⟩ := exists_Ico_subset_of_mem_nhds
    (he.eventually ha.near) ⟨1,zero_lt_one⟩
  obtain ⟨u,hu,hu'⟩ := exists_between hv
  obtain ⟨h0,h₁⟩ := h.order u hu
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
    (show σ u ≤ (1:J) from (σ u).property.2)) (hd _ h0)
  refine ⟨max 0 (T y),?_⟩
  rintro _ ⟨t,rfl⟩
  rcases (show (0:J) ≤ t from t.property.1).eq_or_lt with ht|ht
  · rw [← ht,h.start]; simp [reverseTime]
  obtain ⟨x,hx,hx'⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show t ≤ (1:J) from t.property.2)) (hd t ht)
  refine (hx' (left_mem_Icc.mpr (show t ≤ (1:J) from t.property.2))).trans ?_
  rcases le_or_gt (σ u) x with hs|hs
  · exact (hy ⟨hs,hx.2⟩).trans (le_max_right _ _)
  have hp := ht.trans_le hx.1
  obtain ⟨z,hz,hzx⟩ := intermediate_value_Icc (hs.trans h₁).le h.motion.continuousOn
    (show x ∈ Icc (σ x) (σ u) from ⟨(h.order _ hp).2.le,hs.le⟩)
  have hlt : T x + 1/2 < T z := by
    have hi := hh (show z ∈ Ico 0 v from
      ⟨(hp.trans_le hz.1).le,hz.2.trans_lt hu'⟩) (h.nonzero z (hp.trans_le hz.1))
    rw [h.step,hzx] at hi
    exact hi
  have hle : T z ≤ T x := hx' ⟨hx.1.trans hz.1,z.property.2⟩
  linarith

end LeanLibrary.EscapePaths
