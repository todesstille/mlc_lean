module

public import LeanLibrary.ComplexDynamics.AttractingSector.Boundary

/-! Coverage of the closed target half-plane by the marked sector. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AttractingSector

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.TiltedFatou
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

def target := {w : ℂ | 1 ≤ w.re}

def strictTarget := {w : ℂ | 1 < w.re}

theorem target_convex : Convex ℝ target := by
  simpa only [target,map_one,mul_one,one_re] using projection_convex (1:ℂ) 1

theorem strict_connected : IsPreconnected strictTarget := by
  suffices Convex ℝ strictTarget from this.isPreconnected
  intro z hz w hw a b ha hb he
  change 1 < z.re at hz
  change 1 < w.re at hw
  change 1 < (a • z + b • w).re
  rw [add_re,smul_re,smul_re]
  simp only [smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left hz.le ha
  have k := mul_le_mul_of_nonneg_left hw.le hb
  rcases ha.eq_or_lt with h'|h'
  · rw [← h',zero_add] at he
    rw [← h',he]
    linarith
  · linarith [mul_lt_mul_of_pos_left hz h']

theorem strict_surj (hf : f ∈ baseClass) (hg : Tilted f g) : strictTarget ⊆ g '' sector := by
  let S := g '' sector
  have hh : strictTarget ⊆ interior S ∪ Sᶜ := by
    intro w hw
    by_cases h : w ∈ S
    · obtain ⟨z,hz,rfl⟩ := h
      change 1 < (g z).re at hw
      apply Or.inl
      apply open_at hg
      by_contra hn
      rw [boundary_vertex hg hz hn hw.le,hg.marked,one_re] at hw
      exact hw.false
    · exact Or.inr h
  have hd : Disjoint (interior S) Sᶜ := disjoint_compl_right.mono_left interior_subset
  rcases strict_connected.subset_or_subset isOpen_interior
      (sector_image_closed hg).isOpen_compl hd hh with h|h
  · exact h.trans interior_subset
  have hm := vertex upper
  have hp := wing_deep upper_direction hm
  have hu : 12.5 ≤ (27 * conj upper).re := by
    change 23.38 ≤ (27 * conj upper).re at hp
    linarith
  have ha := (ExteriorStep.advance hf upper_direction hu).1
  have hn : F f 27 ∈ wing upper := show (27 * conj upper).re ≤ (F f 27 * conj upper).re by
    linarith
  have hx : g (F f 27) ∈ strictTarget := by
    change 1 < (g (F f 27)).re
    rw [(hg.abel upper_direction).map_apply (deep_inside _ hp),hg.marked]
    norm_num
  exact (h hx ⟨F f 27,Or.inl hn,rfl⟩).elim

theorem target_surj (hf : f ∈ baseClass) (hg : Tilted f g) : target ⊆ g '' sector := by
  intro w hw
  apply (closure_minimal (strict_surj hf hg) (sector_image_closed hg))
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨w + ↑(ε/2),?_,?_⟩
  · change 1 ≤ w.re at hw
    change 1 < (w + ↑(ε/2)).re
    rw [add_re,ofReal_re]
    linarith
  · rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_of_nonneg (by positivity)]
    linarith

end LeanLibrary.AttractingSector
