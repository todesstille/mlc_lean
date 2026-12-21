module

public import LeanLibrary.ComplexDynamics.Beltrami.Homeomorphism
public import LeanLibrary.ComplexDynamics.Beltrami.Morrey
import TauCeti.LinearAlgebra.Complex.Determinant

/-! Almost everywhere differentiability and the sharp pointwise distortion factor. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

theorem wirtinger_det (a b : ℂ) :
    (wirtingerPartsCLM a b).det = ‖a‖^2 - ‖b‖^2 := by
  rw [ContinuousLinearMap.det,LinearMap.det_complex,Complex.sq_norm,Complex.sq_norm]
  simp [wirtingerPartsCLM_apply, Complex.normSq_apply]
  ring

theorem wirtinger_distortion (a b : ℂ) (hk : k < 1) (hb : ‖b‖ ≤ (k:ℝ) * ‖a‖) :
    ‖wirtingerPartsCLM a b‖ ^ 2 ≤ (1+(k:ℝ))/(1-k) * (wirtingerPartsCLM a b).det := by
  rw [wirtinger_det,div_mul_eq_mul_div]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_wirtingerPartsCLM_le a b) 2).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hk : (k:ℝ) < 1))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (norm_nonneg a) (norm_nonneg b))]

theorem Solution.local_mem (h : Solution μ p F u v)
    {S : Set ℂ} (hb : Bornology.IsBounded S) :
    MemLp (fun z => wirtingerPartsCLM (1 + u z) (v z)) p (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact ((memLp_const (1:ℂ)).add (h.first.restrict S)).wirtingerPartsCLM (h.second.restrict S)

theorem Solution.classical (h : Solution μ p F u v) (hp : 2 < p) (ht : p ≠ ∞) :
    ∀ᵐ z ∂volume, HasFDerivAt F (wirtingerPartsCLM (1 + u z) (v z)) z :=
  ae_classical hp ht h.continuous (h.weak ⊤)
    (memLpLoc_iff.mpr fun _ _ hK => h.local_mem hK.isBounded)

theorem Solution.distortion (h : Solution μ p F u v) (hk : k < 1) (d : Data μ k R)
    (hp : 2 ≤ p) :
    ∀ᵐ z ∂volume, let D := wirtingerPartsCLM (1 + u z) (v z)
      HasFDerivAt F D z ∧ ‖D‖ ^ 2 ≤ (1+(k:ℝ))/(1-k) * D.det := by
  obtain ⟨r,_,_,hr,ht,_,_,_,hs⟩ := principal_exists hk
  obtain ⟨G,a,b,hG,_⟩ := hs d
  obtain ⟨rfl,hu,hv⟩ := solution_unique hk d hp hr.le h hG
  filter_upwards [hu,hv,hG.classical hr ht,h.equation,d.bound] with z h1 h2 h3 h4 h5
  refine ⟨by simpa only [h1,h2] using h3,wirtinger_distortion _ _ hk ?_⟩
  rw [h4,norm_mul]
  exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

end LeanLibrary.Beltrami
