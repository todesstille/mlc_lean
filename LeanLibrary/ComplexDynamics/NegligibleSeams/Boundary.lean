module

public import LeanLibrary.ComplexDynamics.ExteriorPolygon.Result

/-! Part I §6. Nullity of the iterated exterior seams in linearized coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NegligibleSeams

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

open LeanLibrary.ExteriorPolygon
open LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms
variable {S : Set ℂ} {f g U V : ℂ → ℂ} {M a b : ℂ}

/-- Every level of a nonzero real functional is a null line. -/
theorem line_null (L : ℂ →L[ℝ] ℝ) (hz : L z = 1) (t : ℝ) :
    volume {w | L w = t} = 0 := by
  let W := LinearMap.ker L.toLinearMap
  have hn : W ≠ ⊤ := by
    intro he
    have hh : z ∈ W := he.symm ▸ Submodule.mem_top
    exact one_ne_zero (hz.symm.trans (show L z = 0 from hh))
  have he : {w | L w = t} = (fun w => w + -(t • z)) ⁻¹' (W : Set ℂ) := by
    ext w
    change L w = t ↔ L (w + -(t • z)) = 0
    rw [map_add,map_neg,map_smul,hz,smul_eq_mul,mul_one,← sub_eq_add_neg,sub_eq_zero]
  rw [he,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume W hn

theorem seam_null : volume {z | seam z} = 0 := by
  let S (n : ℤ) := {w : ℂ | (imCLM-reCLM) w = (n:ℝ)}
  let T (n : ℤ) := {w : ℂ | (imCLM+reCLM) w = (n:ℝ)}
  have hs : volume (⋃ n, S n) = 0 :=
    measure_iUnion_null fun n => line_null (imCLM-reCLM) (z:=I) (by simp) n
  have ht : volume (⋃ n, T n) = 0 :=
    measure_iUnion_null fun n => line_null (imCLM+reCLM) (z:=I) (by simp) n
  have hr := line_null reCLM (z:=1) (by simp) height
  apply measure_mono_null _ (measure_union_null hr (measure_union_null hs ht))
  intro w hw
  rcases hw with h|h|h
  · exact Or.inl h
  · refine Or.inr (Or.inl (mem_iUnion.mpr ⟨⌊w.im⌋,?_⟩))
    change w.im - w.re = _
    rw [Int.fract] at h
    linarith
  · refine Or.inr (Or.inr (mem_iUnion.mpr ⟨⌊w.im⌋+1,?_⟩))
    change w.im + w.re = _
    rw [Int.fract] at h
    push_cast
    linarith

theorem obstructions_null (h : ExteriorChart c G) : volume (obstructions G) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
  · exact fun _ hz => ((point_analytic h hz.1).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  · exact measure_mono_null (fun _ hz => hz.2) seam_null

end LeanLibrary.NegligibleSeams
