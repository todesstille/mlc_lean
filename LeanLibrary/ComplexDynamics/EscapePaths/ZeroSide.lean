module

public import LeanLibrary.ComplexDynamics.EscapePaths.SideStrip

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


theorem shifted_inlet (hs : η₀ = 1 ∨ η₀ = -1) (hm : R < (m₁:ℝ)) :
    Tendsto (fun z : ℂ => z+m₁) (sideStrip η₀ R) infinityInlet := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (Filter.tendsto_atTop.mpr ?_),tendsto_principal.mpr ?_⟩
  · intro T
    filter_upwards [side_high η₀ R T] with z hz
    have hh := im_le_norm (η₀*(z+m₁))
    have ht := le_of_lt (show T < (η₀*(z+m₁)).im from (side_shift hs z m₁).mpr hz)
    change T ≤ ‖z+m₁‖
    simpa only [norm_mul,show ‖η₀‖ = 1 by rcases hs with rfl|rfl <;> simp,one_mul] using ht.trans hh
  filter_upwards [side_re η₀ R] with z hz
  change 0 < (z+m₁).re
  rw [add_re,intCast_re]; linarith [(abs_le.mp hz).1]

theorem WingReading.vertical (h : WingReading F D Y U L s c η₀ g A Z₁ Z r R b₀ δ k m₁)
    {V : Set ℂ} (hg : LogSheet X V g s η₀ r) (hd : Bornology.IsBounded V) (T : ℝ) :
    Tendsto g (sideStrip η₀ T) (𝓝 (tipProjection Z s c b₀)) := by
  obtain ⟨i,hi⟩ := exists_int_gt T
  have ht := shifted_inlet hg.sign hi
  have hl : Tendsto (fun z => g (z+((i:ℂ)+m₁))) (sideStrip η₀ T)
      (𝓝 (tipProjection Z s c b₀)) := by
    apply (h.projection.2.comp ht).congr'
    filter_upwards [side_high η₀ T R,ht.eventually at_inlet] with z hz hu
    have hs := (side_shift hg.sign z i).mpr hz
    rw [← add_assoc]
    exact (h.agrees _ ⟨⟨hu,side_mono h.full.later.le hs⟩,Or.inr ⟨hu,hs⟩⟩).symm
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(hg.horizontal hd ((i:ℂ)+m₁) T).eventually
    (gt_mem_nhds (half_pos he)),Metric.tendsto_nhds.mp hl _ (half_pos he)] with z hz hu
  exact lt_of_le_of_lt (dist_triangle_left _ _ (g (z+((i:ℂ)+m₁))))
    (by simpa only [add_halves] using add_lt_add hz hu)

end LeanLibrary.EscapePaths
