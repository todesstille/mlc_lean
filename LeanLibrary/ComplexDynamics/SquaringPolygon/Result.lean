module

public import LeanLibrary.ComplexDynamics.SquaringPolygon.Domain

/-! SquaringPolygon — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SquaringPolygon

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

def advance (n : ℕ) (z : ℂ) := (2:ℂ)^n*z

theorem advance_re (n : ℕ) (z : ℂ) : (advance n z).re = 2^n*z.re := by
  simpa only [advance,ofReal_pow,ofReal_ofNat] using (show (((((2:ℝ)^n):ℝ):ℂ)*z).re = 2^n*z.re by rw [re_ofReal_mul])

theorem advance_succ (n : ℕ) (z : ℂ) : advance (n+1) z = 2*advance n z := by
  rw [advance,advance,pow_succ',mul_assoc]

theorem advance_add (m n : ℕ) (z : ℂ) :
    advance (m+n) z = advance m (advance n z) := by
  rw [advance,advance,advance,pow_add,mul_assoc]

theorem backward (h : inside (advance n z)) (hm : m ≤ n) : inside (advance m z) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc,advance_succ] at h; exact ih (inside_back h) (by omega)

theorem later (h : fold (advance m z) ∈ polygon) (hm : m < n) :
    out (advance n z) := by
  have he := (visit.mp h).2.2
  rw [← advance_succ] at he
  induction n,hm using Nat.le_induction with
  | base => exact he
  | succ n _ ih => rw [advance_succ]; exact out_forward ih

theorem unique_visit (h : fold (advance m z) ∈ polygon) (g : fold (advance n z) ∈ polygon) :
    m = n := by
  rcases lt_trichotomy m n with hl|hl|hl
  · exact (inside_not_out (visit.mp g).2.1 (later h hl)).elim
  · exact hl
  · exact (inside_not_out (visit.mp h).2.1 (later g hl)).elim

/-- Every escaping point in the model domain has exactly one visit,
except possibly on the iterated boundary. The last part places *every*
earlier iterate on the U side. -/
theorem first_exit (hz : 0 < z.re) (hi : inside z) (hs : ∀ n : ℕ, ¬ seam (advance n z)) :
    ∃! n : ℕ, fold (advance n z) ∈ polygon ∧
      ∀ m < n, inside (2*advance m z) := by
  classical
  have he : ∃ n, ¬ inside (advance n z) := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (height/z.re) (by norm_num : (1:ℝ)<2)
    refine ⟨n,fun h => ?_⟩
    have hh := h.1
    rw [advance_re] at hh
    exact (not_lt.mpr ((div_lt_iff₀ hz).mp hn).le) hh
  have hp := Nat.find_spec he
  have ht : ∀ m < Nat.find he, ¬ ¬ inside (advance m z) := fun _ h => Nat.find_min he h
  generalize Nat.find he = k at hp ht
  cases k with
  | zero => exact (hp (by simpa [advance] using hi)).elim
  | succ k =>
    have hk := (not_not.mp (ht k (Nat.lt_succ_self k)))
    have ho : out (advance (k+1) z) := Classical.byContradiction fun hh => hs (k+1) (seam_of_contact hp hh)
    rw [advance_succ] at ho
    have hv : fold (advance k z) ∈ polygon := visit.mpr ⟨by rw [advance_re];positivity,hk,ho⟩
    refine ⟨k,⟨hv,fun m hm => ?_⟩,fun j hj => unique_visit hj.1 hv⟩
    rw [← advance_succ]
    exact backward hk hm

end LeanLibrary.SquaringPolygon
