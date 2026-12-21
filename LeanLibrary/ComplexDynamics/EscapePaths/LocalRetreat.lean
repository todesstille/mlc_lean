module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalRef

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

structure Retreat (F : ℂ → ℂ) (D K : Set ℂ) (A : ℂ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < R
  coeff : A ≠ 0
  within : outgoingRegion A R ⊆ D
  clear : outgoingRegion A R ⊆ Kᶜ
  continuous : ContinuousOn g (outgoingRegion A R)
  right : ∀ z ∈ outgoingRegion A R, F (g z) = z
  left : ∀ z ∈ outgoingRegion A R, g (F z) = z
  gain : ∀ z ∈ outgoingRegion A R, (reverseTime A z).re + 1/2 < (reverseTime A (g z)).re

theorem Sheet.retreat (s : Sheet F D) (h : Drift F A₀) (hn : deriv F 0 ≠ 0)
    (hk : ∀ z ∈ K, (reverseTime A₀ z).re ≤ r) :
    ∃ R g, Retreat F D K A₀ R g := by
  have ha := s.hol 0 s.inside
  let L := HasStrictDerivAt.localInverse F (deriv F 0) 0 ha.hasStrictDerivAt hn
  have hl : AnalyticAt ℂ L (F 0) := ha.analyticAt_localInverse hn
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), L (F z) = z := ha.hasStrictDerivAt.eventually_left_inverse hn
  have hr : ∀ᶠ z in 𝓝 (F 0), F (L z) = z := ha.hasStrictDerivAt.eventually_right_inverse hn
  have he := hs.self_of_nhds
  rw [s.fixed] at hl hr he
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [he] using hl.continuousAt.tendsto
  obtain ⟨B,hB,hb⟩ := outgoing_small h.1
    ((s.op.eventually_mem s.inside).and
      (hl.eventually_analyticAt.and (hr.and (hs.and (ht.eventually h.near)))))
  have hp (z : ℂ) (hz : z ∈ outgoingRegion A₀ (max B r)) :
      z ∈ outgoingRegion A₀ B := (max_lt_iff.mp (show max B r < (reverseTime A₀ z).re from hz)).1
  refine ⟨max B r,L,hB.trans_le (le_max_left _ _),h.1,fun z hz => (hb z (hp z hz)).1,
    fun z hz hh => (max_lt_iff.mp (show max B r < (reverseTime A₀ z).re from hz)).2.not_ge (hk z hh),fun z hz =>
      (hb z (hp z hz)).2.1.continuousAt.continuousWithinAt,
    fun z hz => (hb z (hp z hz)).2.2.1,fun z hz => (hb z (hp z hz)).2.2.2.1,?_⟩
  intro z hz
  obtain ⟨_,_,h₁,_,h₂⟩ := hb z (hp z hz)
  have h₃ : L z ≠ 0 := by
    intro he'
    have h₄ : B < (reverseTime A₀ z).re := hp z hz
    rw [← h₁,he',s.fixed] at h₄
    simp [reverseTime] at h₄
    linarith
  simpa only [h₁] using h₂ h₃

theorem Retreat.maps (h : Retreat F D K A₀ R g) :
    MapsTo g (outgoingRegion A₀ R) (outgoingRegion A₀ R) := by
  intro z hz
  exact lt_trans (lt_add_of_lt_of_nonneg hz (by norm_num : (0:ℝ) ≤ 1/2)) (h.gain _ hz)

theorem Retreat.limit (h : Retreat F D K A₀ R g) (hu : u ∈ outgoingRegion A₀ R) :
    Tendsto (fun n : ℕ => g^[n] u) atTop (𝓝 0) := by
  have hh (n : ℕ) : R+n/2 < (reverseTime A₀ (g^[n] u)).re := by
    induction n with
    | zero => simpa using (show R < (reverseTime A₀ u).re from hu)
    | succ n ih =>
      rw [iterate_succ_apply',Nat.cast_succ]
      linarith [h.gain _ (h.maps.iterate n hu)]
  have he : Tendsto (fun n => (reverseTime A₀ (g^[n] u)).re) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2*(b-R)))] with n hn
    linarith [hh n]
  exact (time_large (A₀ := A₀) (z := fun n => reverseTime A₀ (g^[n] u)) he).congr'
    (Eventually.of_forall fun _ => time_dual h.coeff _)

end LeanLibrary.EscapePaths
