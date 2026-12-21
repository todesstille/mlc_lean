module

public import LeanLibrary.ComplexDynamics.Beltrami.Reciprocal
public import LeanLibrary.ComplexDynamics.HybridRigidity.Charts
import LeanLibrary.ComplexDynamics.DirectMotion.Result

/-! A bounded displacement isotopy supplies logarithms at every anchor. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open scoped ComplexConjugate
open HybridRigidity
variable {H : ℂ ≃ₜ ℂ} {ν : ℂ → ℂ}

theorem displacement_bound (hc : Continuous F)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    ∃ B : ℝ, ∀ z, ‖F z - z‖ ≤ B := by
  rw [cobounded_eq_cocompact] at ht
  obtain ⟨S,hS,ho⟩ := mem_cocompact.mp (ht (ball_mem_nhds _ one_pos))
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn (hc.sub continuous_id).continuousOn
  refine ⟨max B 1, fun z => ?_⟩
  by_cases hz : z ∈ S
  · exact (hB z hz).trans (le_max_left _ _)
  · have hh : F z - z ∈ ball (0:ℂ) 1 := ho hz
    exact (mem_ball_zero_iff.mp hh).le.trans (le_max_right _ _)

theorem direct_bounded {B : ℝ} (hc : Continuous F) (hi : Injective F)
    (hb : ∀ z, ‖F z - z‖ ≤ B) : DirectMotion.Direct F := by
  let t (p : unitInterval × ℂ) : ℂ := (p.1.val : ℂ)
  let d (p : unitInterval × ℂ) := t p * (F (p.2 / t p) - p.2 / t p)
  have ht : Continuous t := by unfold t; fun_prop
  have hd : Continuous d := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hz : t p = 0
    · have hlim := (ht.norm.tendsto p).mul_const B
      rw [hz,norm_zero,zero_mul] at hlim
      rw [ContinuousAt,show d p = 0 by simp [d,hz]]
      refine squeeze_zero_norm (fun y => ?_) hlim
      unfold d
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · have hv := continuous_snd.continuousAt.div ht.continuousAt hz
      exact ht.continuousAt.mul ((hc.continuousAt.comp hv).sub hv)
  let f (p : unitInterval × ℂ) := p.2 + d p
  have he (s : unitInterval) (w : ℂ) (hs : (s.val : ℂ) ≠ 0) :
      f (s,w) = (s.val : ℂ) * F (w / (s.val : ℂ)) := by
    simp [f,d,t,mul_sub,mul_div_cancel₀ _ hs]
  apply DirectMotion.direct_of_motion (F:=f)
  refine ⟨continuous_snd.add hd,fun w => by simp [f,d,t],fun w => by simp [f,d,t],?_⟩
  intro s x y hxy
  change f (s,x) = f (s,y) at hxy
  by_cases hs : (s.val : ℂ) = 0
  · simpa only [f,d,t,hs,zero_mul,add_zero] using hxy
  rw [he s x hs,he s y hs] at hxy
  exact (div_left_inj₀ hs).mp (hi (mul_left_cancel₀ hs hxy))

theorem direct_at_of_normalized {K : Set ℂ} {x : ℂ} (hx : x ∈ K) (hc : Continuous F)
    (hi : Injective F) (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    DirectAt F K x := by
  obtain ⟨B,hB⟩ := displacement_bound hc ht
  let G (w : ℂ) := F (w+x) - x
  have hG : Injective G := fun _ _ he => add_right_cancel (hi (sub_left_inj.mp he))
  have hb (w : ℂ) : ‖G w - w‖ ≤ B := by
    simpa [G,sub_sub,add_comm x w] using hB (w+x)
  obtain ⟨A,hA,hE⟩ := direct_bounded (show Continuous G by unfold G; fun_prop) hG hb
  have hn : MapsTo (fun z => z-x) (univ ∩ Kᶜ) DirectMotion.puncturedPlane :=
    fun z hz => sub_ne_zero.mpr fun e => hz.2 (e.symm ▸ hx)
  refine ⟨univ,fun z => A (z-x),isOpen_univ,subset_univ _,
    hA.comp (continuous_id.sub continuous_const).continuousOn hn,fun z hz => ?_⟩
  simpa [G] using hE (z-x) (hn hz)

end LeanLibrary.Beltrami
