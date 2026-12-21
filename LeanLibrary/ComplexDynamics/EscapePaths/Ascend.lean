module

public import LeanLibrary.ComplexDynamics.EscapePaths.Encloses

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

open TauCeti

/-- The upward half-line through a point of maximum modulus lies in
the same logarithmic exterior component as the whole loop. -/
theorem Loop.ascent (h : Loop D b) (hp : IsPathConnected D) (h0 : (0:ℂ) ∈ D)
    (H : ℝ) :
    ∃ q : J → ℂ, Continuous q ∧ H ≤ (q 0).im ∧ q 1 = b 0 ∧
      (∀ t, target (q t) ∉ closure D) ∧ (∀ t : ℝ, target (q 0+t) ∉ closure D) := by
  obtain ⟨t,ht⟩ := h.maximum hp h0
  have hn (z : ℂ) (hz : (b t).im < z.im) : target z ∉ closure D := by
    intro he
    have hh := ht _ he
    rw [target_norm,target_norm,Real.exp_le_exp] at hh
    exact (not_lt.mpr hh) (mul_lt_mul_of_pos_left hz (by positivity))
  let C := outer D (b 0)
  have hc : b 0 ∈ C := mem_connectedComponentIn (h.outside _)
  have hp' : IsPathConnected C := (outer_open D _).isConnected_iff_isPathConnected.mp
    ⟨⟨_,hc⟩,isPreconnected_connectedComponentIn⟩
  have hb : b t ∈ C := outer_reach h.cont h.outside hc t
  let L := max H (b t).im + 1
  have hl : (b t).im < L := by unfold L; linarith [le_max_right H (b t).im]
  let f (z : J) := b t + timePoint z * ↑(L - (b t).im) * I
  have hf : Continuous f :=
    continuous_const.add ((timePoint_cont.mul continuous_const).mul continuous_const)
  have he (z : J) : (f z).im = (b t).im + z.val * (L - (b t).im) := by simp [f,timePoint]
  have hi (z : J) : target (f z) ∉ closure D := by
    rcases z.property.1.eq_or_lt with hz|hz
    · have h' : z = 0 := Subtype.ext hz.symm
      simpa [f,timePoint,h'] using h.outside t
    · exact hn _ (by rw [he]; exact lt_add_of_pos_right _ (mul_pos hz (sub_pos.mpr hl)))
  have hu : f 0 ∈ C := by simpa [f,timePoint] using hb
  obtain ⟨q,hq⟩ := hp'.joinedIn _ (outer_reach hf hi (t := 0) hu 1) _ hc
  have hj : (q 0).im = L := by simp [q.source,he]
  refine ⟨q,q.continuous,by rw [hj]; unfold L; linarith [le_max_left H (b t).im],
    q.target,fun z => outer_avoids (hq z),fun z => hn _ ?_⟩
  rw [add_im,ofReal_im,add_zero,hj]; exact hl

end LeanLibrary.EscapePaths
