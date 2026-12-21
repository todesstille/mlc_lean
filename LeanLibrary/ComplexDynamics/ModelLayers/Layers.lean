module

public import LeanLibrary.ComplexDynamics.SheetTurns.Result

/-! Closed dyadic layers and the sliding window to the terminal value. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ModelLayers

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseGeometry
open LeanLibrary.BackwardTurns LeanLibrary.ZeroRayTurns LeanLibrary.ContinuousZeroTurns
open LeanLibrary.SheetRayFormula LeanLibrary.ExteriorSheets LeanLibrary.OppositeLanding
open LeanLibrary.QuadrantMotion LeanLibrary.BackwardProgress LeanLibrary.SchlichtTurn
variable {α : ℚ} {z c : ℂ} {P Q X Y d : ℝ} {M : ℂ} {V B : ℂ → ℂ}
variable {p n : ℕ} {i : Family c p M V (seriesAt c)}

open LeanLibrary.SheetTurns

open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon
variable {k m l : ℕ} {s : ℝ} {D : ℂ → ℂ} {v : ℕ → ℝ}

/-- Closed shoulders at k = 0. For k > 0 retain the entire truncated
cone including both its boundary rays. -/
def layer (k : ℕ) := {w : ℂ | level k ≤ w.re ∧ w.re ≤ 2*level k ∧
  w.re ≤ w.im ∧ w.im ≤ 1-w.re ∧ (k = 0 ∨ |w.im-1/2| ≤ w.re)}

def start (k : ℕ) : ℝ := ((k-1:ℕ) : ℝ)

theorem start_nonneg (k : ℕ) : 0 ≤ start k := Nat.cast_nonneg _
theorem start_le (k : ℕ) : start k ≤ k := by unfold start;exact_mod_cast Nat.sub_le k 1
theorem start_next (k : ℕ) : start (k+1) = k := by simp [start]
theorem start_lower (k : ℕ) : (k:ℝ) ≤ start k+1 := by
  cases k with
  | zero => simp [start]
  | succ k => rw [start_next,Nat.cast_succ]

theorem level_step (X : ℝ) : level X = 2*level (X+1) := by
  rw [level,level,add_mul,one_mul,neg_add,Real.exp_add,Real.exp_neg (Real.log _),
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

theorem level_anti : Antitone level := by
  intro x y he
  unfold level
  gcongr

theorem upper (k : ℕ) : level k ≤ 1/16 := by
  simpa [level] using level_anti (Nat.cast_nonneg k)

theorem top (k : ℕ) : level (start k) ≤ 2*level k := by
  cases k with
  | zero => norm_num [start,level]
  | succ k => rw [start_next,Nat.cast_succ,← level_step]

theorem axis_layer (hs : X ∈ Icc (start k) (k:ℝ)) : axisPt X ∈ layer k := by
  have hh := level_anti hs.1
  have ht := top k
  have hn := upper k
  have hp := level_pos X
  simp only [axisPt,layer,mem_ofPred_eq,add_re,add_im,ofReal_re,ofReal_im,div_ofNat_re,
    div_ofNat_im,I_re,I_im,zero_div,add_zero,zero_add,sub_self,abs_zero]
  exact ⟨level_anti hs.2,hh.trans ht,by linarith,by linarith,Or.inr hp.le⟩

theorem layer_slit (k : ℕ) : layer k ⊆ slit := by
  intro w hw
  have ht := (level_pos k).trans_le hw.1
  exact ⟨ht,ht.trans_le hw.2.2.1,by linarith [hw.2.2.2.1]⟩

def Bounds (D : ℂ → ℂ) (v : ℕ → ℝ) :=
  ∀ k, ∀ w ∈ layer k, ∀ z ∈ layer k, dist (D w) (D z) ≤ v k

theorem Bounds.nonneg (h : Bounds D v) (k : ℕ) : 0 ≤ v k := by
  have hx := axis_layer (left_mem_Icc.mpr (start_le k))
  exact dist_nonneg.trans (h k _ hx _ hx)

end LeanLibrary.ModelLayers
