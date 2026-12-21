module

public import LeanLibrary.ComplexDynamics.RepellingDomain.Result

/-! Area bound for the analytic part of a univalent reciprocal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OddRotation

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.Golusin
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b R : ℝ}

variable {γ η : ℝ → ℂ}

theorem scale_area (h : Loop γ) (c : ℂ) :
    area (fun t => c * γ t) = ‖c‖^2 * area γ := by
  have ht : pair (fun t => c * γ t) (fun t => c * γ t) =
      ↑(‖c‖^2:ℝ) * pair γ γ := by
    rw [scale_pair,h.swap (h.scale c),scale_pair,map_mul,starRingEnd_self_apply,
      ← mul_neg,← mul_assoc,← Complex.normSq_eq_conj_mul_self,normSq_eq_norm_sq,
      ← h.swap h]
  rw [area,ht,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,area]

theorem circle_area (hr : 0 ≤ r) : area (traceOn r id) = 2*Real.pi*r^2 := by
  have hd (t : ℝ) : deriv (traceOn r id) t = circleMap 0 r t * I :=
    (hasDerivAt_circleMap 0 r t).deriv
  have he (t : ℝ) :
      conj (traceOn r id t) * deriv (traceOn r id) t = ↑(r^2:ℝ) * I := by
    rw [hd,traceOn,id_eq,← mul_assoc,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,
      norm_circleMap_zero,abs_of_nonneg hr]
  rw [area,pair,show (fun t => conj (traceOn r id t) * deriv (traceOn r id) t) =
    (fun _ => ↑(r^2:ℝ)*I) from funext he,intervalIntegral.integral_const]
  simp [real_smul, mul_im,mul_re,pow_two]

def linear (r : ℝ) (z : ℂ) := -(↑(r^2:ℝ):ℂ)⁻¹ * z

theorem linear_analytic (r : ℝ) : AnalyticOnNhd ℂ (linear r) (closedBall 0 r) :=
  fun _ _ => analyticAt_const.mul analyticAt_id

theorem linear_area (hr : 0 < r) : area (traceOn r (linear r)) = 2*Real.pi/r^2 := by
  change area (fun t => -(↑(r^2:ℝ):ℂ)⁻¹ * traceOn r id t) = _
  rw [scale_area (trace_loop hr.le (fun _ _ => analyticAt_id)),circle_area hr.le,
    norm_neg,norm_inv,norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  field_simp

theorem tail_trace (hf : IsSchlicht f) (hr : 0 < r) (t : ℝ) :
    traceOn r (tail f) t - conj (traceOn r (linear r) t) = (f (circleMap 0 r t))⁻¹ := by
  have hn : circleMap (0:ℂ) r t ≠ 0 := circleMap_ne_center hr.ne'
  have he : (circleMap 0 r t)⁻¹ = (↑(r^2:ℝ):ℂ)⁻¹ * conj (circleMap 0 r t) := by
    apply mul_right_cancel₀ hn
    rw [inv_mul_cancel₀ hn,mul_assoc,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,
      norm_circleMap_zero,abs_of_pos hr]
    exact (inv_mul_cancel₀ (ofReal_ne_zero.mpr (sq_pos_of_pos hr).ne')).symm
  rw [traceOn,traceOn,linear,tail_eq hf hn,map_mul,map_neg,map_inv₀,conj_ofReal,he]
  ring

theorem tail_neq (hf : IsSchlicht f) (hr : 0 < r) (hr' : r < 1) :
    area (traceOn r (tail f)) ≠ 2*Real.pi/r^2 := by
  have ha := (tail_analytic hf).mono (closedBall_subset_ball hr')
  have h := trace_loop hr.le ha
  have k := trace_loop hr.le (linear_analytic r)
  apply sub_ne_zero.mp
  rw [← linear_area hr,← h.area_sub_reflect k (trace_orthogonal hr.le ha (linear_analytic r))]
  apply (h.sub k.reflect).area_ne
  intro s hs t ht he
  dsimp only at he
  rw [tail_trace hf hr s,tail_trace hf hr t,inv_inj] at he
  apply injOn_circleMap_of_abs_sub_le' hr.ne' (by linarith) hs ht
  exact hf.injOn (closedBall_subset_ball hr' (circleMap_mem_closedBall _ hr.le _))
    (closedBall_subset_ball hr' (circleMap_mem_closedBall _ hr.le _)) he

theorem tail_area (hf : IsSchlicht f) (hr : 0 < r) (hr' : r < 1) :
    area (traceOn r (tail f)) ≤ 2*Real.pi/r^2 := by
  let G := fun t => area (traceOn t (tail f)) * t^2
  have hc : ContinuousOn G (Icc 0 r) :=
    (trace_area_continuous ((tail_analytic hf).mono (closedBall_subset_ball hr'))).mul
      (continuous_id.pow 2).continuousOn
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  by_contra! h
  have ht : 2*Real.pi ∈ Icc (G 0) (G r) := ⟨by simpa [G] using Real.two_pi_pos.le,h.le⟩
  obtain ⟨t,⟨ht1,ht2⟩,he⟩ := intermediate_value_Icc hr.le hc ht
  have hn : 0 < t := ht1.lt_of_ne (by
    rintro rfl
    simp [G] at he)
  exact tail_neq hf hn (ht2.trans_lt hr') ((eq_div_iff (sq_pos_of_pos hn).ne').mpr he)

end LeanLibrary.OddRotation
