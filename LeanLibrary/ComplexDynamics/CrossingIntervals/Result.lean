module

public import LeanLibrary.ComplexDynamics.CrossingIntervals.Edges

/-! CrossingIntervals — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CrossingIntervals

open Complex Function Set Filter Metric Topology

variable {x y u v s t : ℝ} {D B : ℝ → ℂ}

def clamp (h : x ≤ y) (D : ℝ → ℂ) (s : ℝ) := D (projIcc x y h s)

theorem extends_continuously (h : x ≤ y) (hd : ContinuousOn D (Icc x y)) :
    Continuous (clamp h D) :=
  hd.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun s => (projIcc x y h s).2)

theorem agrees (h : x ≤ y) (D : ℝ → ℂ) (hs : s ∈ Icc x y) : clamp h D s = D s := by
  rw [clamp,projIcc_of_mem h hs]

/-- Crossing in free strips. No assumptions on the intermediate horizontal
coordinate of the first curve or the vertical coordinate of the second. -/
theorem crossing (hh : x ≤ y) (hv : u ≤ v)
    (hd : ContinuousOn D (Icc x y)) (hb : ContinuousOn B (Icc u v))
    (h₁ : ∀ t ∈ Icc u v, (D x).re < (B t).re ∧ (B t).re < (D y).re)
    (h₂ : ∀ s ∈ Icc x y, (B v).im < (D s).im ∧ (D s).im < (B u).im) :
    ∃ s ∈ Icc x y, ∃ t ∈ Icc u v, D s = B t := by
  by_contra! hne
  let A : ℝ × ℝ → ℂ := fun p => clamp hh D p.1 - clamp hv B p.2
  have ha : Continuous A :=
    ((extends_continuously hh hd).comp continuous_fst).sub
      ((extends_continuously hv hb).comp continuous_snd)
  have he : (0 : ℂ) ∉ A '' univ := by
    rintro ⟨p,_,hp⟩
    exact hne _ (projIcc x y hh p.1).2 _ (projIcc u v hv p.2).2 (sub_eq_zero.mp hp)
  have hs : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    have := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace ⟨0,mem_univ _⟩
    change SimplyConnectedSpace (univ : Set (ℝ × ℝ))
    infer_instance
  obtain ⟨L,hL,hE⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ ha.continuousOn he
  refine square hh hv ha (continuousOn_univ.mp hL) (fun p => hE (mem_univ _)) ?_ ?_
  · intro t ht
    simp only [A,agrees hv B ht,agrees hh D (left_mem_Icc.mpr hh),
      agrees hh D (right_mem_Icc.mpr hh),sub_re,sub_neg,sub_pos]
    exact h₁ t ht
  intro s hi
  simp only [A,agrees hh D hi,agrees hv B (left_mem_Icc.mpr hv),
    agrees hv B (right_mem_Icc.mpr hv),sub_im,sub_neg,sub_pos]
  exact (h₂ s hi).symm

end LeanLibrary.CrossingIntervals
