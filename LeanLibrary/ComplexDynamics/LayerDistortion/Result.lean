module

public import LeanLibrary.ComplexDynamics.LayerDistortion.Chain

/-! LayerDistortion — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LayerDistortion

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.SchlichtDiskBounds LeanLibrary.PeriodTiles
variable {x y z : ℂ} {f : ℂ → ℂ} {U W : Set ℂ} {r : ℝ} {k : ℕ}

open scoped Function

def factor (k : ℕ) : ℝ := (17:ℝ)^(2^k:ℕ) * 2^k
def cost (k : ℕ) : ℝ := 16 * factor k ^ 2

theorem cost_pos (k : ℕ) : 0 < cost k := by unfold cost factor;positivity

theorem diameter (hc : Convex ℝ U) (h : ∀ a ∈ U, Disk f a r)
    (hx : x ∈ U) (hd : ∀ y ∈ U, dist x y ≤ 2^k*(r/2)) :
    Bornology.IsBounded (f '' U) ∧ diam (f '' U)^2 ≤ cost k * area (patch f x r) := by
  let T := factor k*(r*‖deriv f x‖)
  have ht : 0 ≤ T := by have := (h x hx).pos;unfold T factor;positivity
  have he : ∀ y ∈ f '' U, dist y (f x) ≤ T/2 := by
    rintro _ ⟨y,hy,rfl⟩
    refine (segment_bound hc h hx hy (hd y hy)).trans ?_
    unfold T factor
    exact (mul_le_mul_of_nonneg_left (hd y hy)
      (by positivity : 0 ≤ (17:ℝ)^(2^k:ℕ)*‖deriv f x‖)).trans_eq (by ring)
  have hh : ∀ y ∈ f '' U, ∀ z ∈ f '' U, dist y z ≤ T := by
    intro y hy z hz
    exact (dist_triangle_right _ _ (f x)).trans (by linarith [he y hy,he z hz])
  refine ⟨Metric.isBounded_iff.mpr ⟨T,hh⟩,?_⟩
  refine (pow_le_pow_left₀ diam_nonneg (diam_le_of_forall_dist_le ht hh) 2).trans ?_
  unfold cost T
  rw [mul_pow,mul_assoc,mul_comm (16:ℝ)]
  exact (mul_le_mul_of_nonneg_left (patch_lower (h x hx)) (sq_nonneg _)).trans_eq (by ring)

theorem squares {ι : Type*} [Countable ι] {D : ι → Set ℂ} {v : ι → ℝ} {C : ℝ}
    (hw : Bornology.IsBounded W) (hd : Pairwise (Disjoint on D)) (hm : ∀ i, MeasurableSet (D i))
    (hs : ∀ i, D i ⊆ W) (hc : 0 ≤ C) (hv : ∀ i, v i^2 ≤ C*area (D i)) :
    Summable (fun i => v i^2) ∧ ∑' i, v i^2 ≤ C*area W := by
  have hh : (∑' i, volume (D i)) ≤ volume W := by
    rw [← measure_iUnion hd hm]
    exact measure_mono (iUnion_subset hs)
  have hn := (hw.measure_lt_top (μ := volume)).ne
  have he := ne_top_of_le_ne_top hn hh
  have ht := ENNReal.toReal_mono hn hh
  rw [ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top he (le_tsum (fun i => volume (D i)) i))] at ht
  have ha : Summable (fun i => area (D i)) := ENNReal.summable_toReal he
  have hb := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hv (ha.mul_left C)
  exact ⟨hb,(hb.tsum_le_tsum hv (ha.mul_left C)).trans (by
    rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left ht hc)⟩

end LeanLibrary.LayerDistortion
