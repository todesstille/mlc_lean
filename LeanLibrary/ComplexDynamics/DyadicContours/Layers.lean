module

public import LeanLibrary.ComplexDynamics.DyadicContours.Pieces

/-! DyadicContours — Layers. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DyadicContours

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
open LeanLibrary.SheetRayFormula LeanLibrary.ModelLayers LeanLibrary.ModelSquareSum
open LeanLibrary.CorrectedContours LeanLibrary.SideRectangles LeanLibrary.ExteriorPiece
open LeanLibrary.PhysicalSideBounds

variable {N k n j : ℕ} {a b d l x y R t η : ℝ} {D F T : ℂ → ℂ} {g : ℝ → ℝ}
variable {v u : ℂ} {γ φ : ℝ → ℂ} {K : Set ℂ} {b₀ : Bool}

open LeanLibrary.PolygonCorrespondence
open LeanLibrary.PhysicalSquareSum
variable {r : Bool → ℕ → ℝ} {s : Bool → ℝ}

def sign (k : ℕ) : ℝ := if k = 0 then 1 else -1
def origin (k : ℕ) : ℝ := if k = 0 then 0 else 1/2
def track (k : ℕ) (b : Bool) (x : ℝ) :=
  loc x (edge b (low (sign k) (origin k) x))

theorem base_value (hi : j < N) : base (shoulderLevel N) (tick (k*N+j)) =
    if k = 0 then 0 else shoulderLevel N := by
  by_cases hk : k = 0
  · subst k
    simp only [base,zero_mul,zero_add,ite_true]
    rw [ite_eq_left]
    unfold shoulderLevel
    rw [tick_power]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hi
  · have hh : N < k*N+j+1 := by
      have := Nat.mul_le_mul_right N (show 1 ≤ k by omega)
      rw [one_mul] at this
      omega
    have hl : tick (k*N+j) < shoulderLevel N := by
      rw [tick_power,shoulderLevel,inv_lt_inv₀ (by positivity) (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) hh
    simp only [base,ite_eq_right hl.not_ge,ite_eq_right hk]

theorem track_layer (b : Bool) (hx : x ∈ Icc (level k) (2*level k)) :
    track k b x ∈ layer k := by
  have hh := upper k
  have hl := level_pos k
  obtain ⟨hl',hu⟩ := hx
  by_cases hk : k = 0
  · subst k
    rw [show level (0:ℕ) = 1/16 by norm_num [level]] at hl' hu
    unfold track
    rw [loc_eq]
    refine upper_band ⟨hl',by linarith⟩ ?_
    cases b <;> norm_num [edge,sign,origin,low] <;> linarith
  · have hb : (k:ℝ) ≥ 0+1 := by exact_mod_cast (show k ≥ 0+1 by omega)
    have hh' := level_anti hb
    have hm := level_step 0
    rw [show level 0 = 1/16 by norm_num [level]] at hm
    cases b <;> simp only [track,layer,mem_ofPred_eq,edge,loc_re,loc_im,low,sign,origin,
      Bool.false_eq_true,ite_true,ite_false,ite_eq_right hk] <;>
      exact ⟨hl',hu,by linarith,by linarith,Or.inr (abs_le.mpr ⟨by linarith,by linarith⟩)⟩

theorem track_mark (hm : Mark T N) (hi : j < N) (b : Bool)
    (hx : x ∈ Icc (level k) (2*level k)) :
    traceAt T (shoulderLevel N)
      (loc (heightLaw N x) (edge b (base (shoulderLevel N) (tick (k*N+j))))) (track k b x) := by
  rw [base_value hi,track,low,sign,origin]
  by_cases hk : k = 0
  · subst k
    simp only [ite_true,one_mul,add_zero]
    apply hm.outer
    norm_num [level] at hx
    exact hx
  · simp only [ite_eq_right hk]
    rw [show -1*x+1/2 = 1/2-x by ring]
    apply hm.inner
    have hb : (k:ℝ) ≥ 0+1 := by exact_mod_cast (show k ≥ 0+1 by omega)
    refine ⟨(level_pos _).trans_le hx.1,?_⟩
    have ht := level_step 0
    rw [show level 0 = 1/16 by norm_num [level]] at ht
    exact hx.2.trans ((mul_le_mul_of_nonneg_left (level_anti hb) (by norm_num : (0:ℝ) ≤ 2)).trans ht.ge)

end LeanLibrary.DyadicContours
