module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogRoute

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

local instance : ContractibleSpace J := (convex_Icc (0:ℝ) 1).contractibleSpace
  ⟨0,left_mem_Icc.mpr zero_le_one⟩


theorem BoundaryLoop.radius (h : BoundaryLoop D b) (hp : IsPathConnected D)
    (h0 : (0:ℂ) ∈ D) : ∃ t : J, ∀ w ∈ D, ‖w‖ ≤ ‖target (b t)‖ := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (target_cont.comp h.cont).norm.continuousOn
  refine ⟨t,?_⟩
  intro w hw
  obtain ⟨p,hp'⟩ := hp.joinedIn _ hw _ h0
  have hh : Loop (range p) b := ⟨h.cont,h.shift,fun s => by
    rw [(isCompact_range p.continuous).isClosed.closure_eq]
    rintro ⟨x,hx⟩
    exact h.outside s (hx ▸ hp' x)⟩
  exact ((hh.maximum (isPathConnected_range p.continuous)
    ⟨1,p.target⟩).choose_spec w (subset_closure ⟨0,p.source⟩)).trans (ht (mem_univ _))

theorem BoundaryLoop.ascent (h : BoundaryLoop D b) (hp : IsPathConnected D) (h0 : (0:ℂ) ∈ D)
    (H : ℝ) :
    ∃ q : J → ℂ, Continuous q ∧ H ≤ (q 0).im ∧ q 1 = b 0 ∧
      (∀ t, target (q t) ∉ D) ∧ (∀ t : ℝ, target (q 0+t) ∉ D) := by
  obtain ⟨t,ht⟩ := h.radius hp h0
  have hn (z : ℂ) (hz : (b t).im < z.im) : target z ∉ D := by
    intro he
    have hh := ht _ he
    rw [target_norm,target_norm,Real.exp_le_exp] at hh
    exact (not_lt.mpr hh) (mul_lt_mul_of_pos_left hz (by positivity))
  let L := max H (b t).im + 1
  have hl : (b t).im < L := by unfold L; linarith [le_max_right H (b t).im]
  let f (z : J) := b t + timePoint z * ↑(L - (b t).im) * I
  have hf : Continuous f :=
    continuous_const.add ((timePoint_cont.mul continuous_const).mul continuous_const)
  have he (z : J) : (f z).im = (b t).im + z.val * (L - (b t).im) := by simp [f,timePoint]
  have hi (z : J) : target (f z) ∉ D := by
    rcases z.property.1.eq_or_lt with hz|hz
    · have h' : z = 0 := Subtype.ext hz.symm
      simpa [f,timePoint,h'] using h.outside t
    · exact hn _ (by rw [he]; exact lt_add_of_pos_right _ (mul_pos hz (sub_pos.mpr hl)))

  have hf0 : f 0 = b t := by simp [f,timePoint]
  have hv : JoinedIn (closedLog D) (f 1) (b t) := hf0 ▸
    ((isPathConnected_range hf).joinedIn _ (mem_range_self 1) _ (mem_range_self 0)).mono
      (range_subset_iff.mpr hi)
  have hw : JoinedIn (closedLog D) (b t) (b 0) :=
    ((isPathConnected_range h.cont).joinedIn _ (mem_range_self t) _ (mem_range_self 0)).mono
      (range_subset_iff.mpr h.outside)
  obtain ⟨q,hq⟩ := hv.trans hw
  have hj : (q 0).im = L := by simp [q.source,he]
  refine ⟨q,q.continuous,by rw [hj]; unfold L; linarith [le_max_left H (b t).im],
    q.target,fun z => hq z,fun z => hn _ ?_⟩
  rw [add_im,ofReal_im,add_zero,hj]; exact hl

end LeanLibrary.EscapePaths
