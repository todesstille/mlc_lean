module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Power

/-! Angular alignment in degree d. The rotation is chosen by the conjugacy germ. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

open LeanLibrary.DoublingLog
variable {a b z : ℂ} {d : ℕ} {T : ℝ} {j L : ℂ → ℂ}

theorem rotate_disk (hu : ‖a‖ = 1) (hz : z ∈ puncturedBall) : a*z ∈ puncturedBall :=
  ⟨mem_ball_zero_iff.mpr (by rw [norm_mul,hu,one_mul]; exact disk_lt hz),
   mul_ne_zero (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) (disk_ne hz)⟩

theorem depth_rot (ha : ‖a‖ = 1) (d : ℕ) (z : ℂ) :
    depth (a*z^d) = d * depth z := by
  simp only [depth,norm_mul,ha,one_mul,norm_pow,Real.log_pow,mul_neg]

theorem rot_pow (ha : ‖a‖ = 1) (hd : 2 ≤ d) (hz : z ∈ puncturedBall) :
    a*z^d ∈ puncturedBall :=
  rotate_disk ha ⟨mem_ball_zero_iff.mpr (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (disk_lt hz) (by omega)), pow_ne_zero _ (disk_ne hz)⟩

theorem smaller (hd : 2 ≤ d) (hz : z ∈ collar (T/d)) : z ∈ collar T := by
  have hh : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact ⟨hz.1,lt_trans (lt_mul_of_one_lt_left (depth_pos hz.1) hh)
    ((lt_div_iff₀' (by linarith : (0:ℝ) < d)).mp hz.2)⟩

theorem rot_step (ha : ‖a‖ = 1) (hd : 2 ≤ d) (hz : z ∈ collar (T/d)) :
    a*z^d ∈ collar T := by
  have hd0 : 0 < d := by omega
  refine ⟨rot_pow ha hd hz.1,?_⟩
  rw [depth_rot ha]
  exact (lt_div_iff₀' (by positivity : (0:ℝ) < d)).mp hz.2

/-- A logarithm of j(z)/z has constant additive defect. Dividing this
defect by d-1 selects the correct external equivalence. -/
theorem align (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : 2 ≤ d) (hT : 0 < T)
    (hc : ContinuousOn L (collar T)) (hl : ∀ z ∈ collar T, Complex.exp (L z) = j z / z)
    (he : ∀ z ∈ collar (T/d), j (a*z^d) = b * (j z)^d) :
    ∃ (u : ℂ) (A : ℂ → ℂ), ‖u‖ = 1 ∧ a*u = b*u^d ∧ ContinuousOn A (collar T) ∧
      (∀ z ∈ collar T, Complex.exp (A z) = j z / (u*z)) ∧
      ∀ z ∈ collar (T/d), A (a*z^d) = d * A z := by
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have ht := collar_connected (div_pos hT (by linarith : (0:ℝ) < d)) (fun _ => exp_strip)
  let D (z : ℂ) := L (a*z^d) - d*L z
  have hD : ContinuousOn D (collar (T/d)) :=
    (hc.comp (continuousOn_const.mul (continuousOn_id.pow d)) (fun _ hz => rot_step ha hd hz)).sub
      (continuousOn_const.mul (hc.mono (fun _ hz => smaller hd hz)))
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have eD (z : ℂ) (hz : z ∈ collar (T/d)) : Complex.exp (D z) = b/a := by
    have hj : j z ≠ 0 := by
      intro hj
      have hh := hl z (smaller hd hz)
      rw [hj,zero_div] at hh
      exact Complex.exp_ne_zero _ hh
    have hn := disk_ne hz.1
    unfold D
    rw [Complex.exp_sub,Complex.exp_nat_mul,hl _ (rot_step ha hd hz),
      hl z (smaller hd hz),he z hz,div_pow]
    field_simp
  obtain ⟨w,hw⟩ := ht.nonempty
  have con (z : ℂ) (hz : z ∈ collar (T/d)) : D z = D w :=
    Complex.isCoveringMap_exp.constOn_of_comp ht.isPreconnected hD
      (fun x hx y hy => Subtype.ext ((eD x hx).trans (eD y hy).symm)) hz hw
  have hr : (D w).re = 0 := by
    apply (Real.exp_eq_one_iff _).mp
    rw [← Complex.norm_exp,eD w hw,norm_div,hb,ha,div_one]
  let k := D w / (1 - (d:ℂ))
  have hk : (1-(d:ℂ))*k = D w := by
    have hn : (1:ℂ) ≠ d := by exact_mod_cast (show (1:ℕ) ≠ d by omega)
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hn)
  have ku : ‖Complex.exp k‖ = 1 := by
    rw [Complex.norm_exp,show k = D w / ((↑(1-(d:ℝ))):ℂ) by simp [k],
      Complex.div_ofReal_re,hr,zero_div,Real.exp_zero]
  refine ⟨Complex.exp k,fun z => L z - k,ku,?_,hc.sub continuousOn_const,?_,?_⟩
  · have eq := eD w hw
    rw [← hk,sub_mul,one_mul,Complex.exp_sub,Complex.exp_nat_mul] at eq
    exact (by simpa only [mul_comm] using (div_eq_div_iff
      (pow_ne_zero d (Complex.exp_ne_zero k)) ha0).mp eq)
  · intro z hz
    rw [Complex.exp_sub,hl _ hz,div_div, mul_comm z]
  · intro z hz
    have hh := con z hz
    change L _ - _ = _ at hh
    linear_combination hh - hk

end LeanLibrary.HybridRigidity
