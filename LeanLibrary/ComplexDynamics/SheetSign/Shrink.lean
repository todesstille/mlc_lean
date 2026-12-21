module

public import LeanLibrary.ComplexDynamics.MarkedBlock.Result

/-! Real radial deformations of normalized disk injections. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetSign

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

def shrink (f : ℂ → ℂ) (r : ℝ) (t : ℂ) := dslope f 0 (r*t)*t

theorem shrink_zero (hf : IsSchlicht f) (t : ℂ) : shrink f 0 t = t := by
  rw [shrink,ofReal_zero,zero_mul,dslope_same,hf.deriv_zero,one_mul]

theorem shrink_eq (hf : IsSchlicht f) (hr : r ≠ 0) :
    shrink f r = fun t => f (r*t)/(r:ℂ) := by
  ext1 t
  rw [shrink,eq_div_iff (ofReal_ne_zero.mpr hr),mul_assoc,mul_comm t, mul_comm _ (r*t)]
  simpa only [smul_eq_mul,hf.map_zero,sub_zero] using sub_smul_dslope f 0 (r*t)

theorem shrink_one (hf : IsSchlicht f) (t : ℂ) : shrink f 1 t = f t := by
  rw [shrink_eq hf one_ne_zero];simp

theorem shrink_mem (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ ball (0:ℂ) 1) :
    (r:ℂ)*t ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt (mem_ball_zero_iff.mp ht)

theorem shrink_schlicht (hf : IsSchlicht f) (hr : r ∈ Icc (0:ℝ) 1) :
    IsSchlicht (shrink f r) := by
  by_cases hn : r = 0
  · subst r
    rw [funext (shrink_zero hf)]
    exact Complex.isSchlicht_iff.mpr ⟨differentiableOn_id,injOn_id _,rfl,by rw [deriv_id'']⟩
  have hp := ofReal_ne_zero.mpr hn
  rw [shrink_eq hf hn]
  have hm : MapsTo (fun z : ℂ => (r:ℂ)*z) (ball (0:ℂ) 1) (ball (0:ℂ) 1) :=
    fun _ hz => shrink_mem hr hz
  refine Complex.isSchlicht_iff.mpr ⟨(hf.differentiableOn.comp
    (differentiableOn_id.const_mul (r:ℂ)) hm).div_const _,?_,?_,?_⟩
  · intro z hz w hw he
    exact mul_left_cancel₀ hp (hf.injOn (hm hz) (hm hw) ((div_left_inj₀ hp).mp he))
  · simp [hf.map_zero]
  · have hh : HasDerivAt f 1 ((r:ℂ)*0) := by
      rw [mul_zero]
      exact ((hf.differentiableOn.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt).congr_deriv
        hf.deriv_zero
    have hl := (hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ)
    simpa [Function.comp_def,hp] using ((hh.comp 0 hl).div_const (r:ℂ)).deriv

theorem shrink_continuous (hf : IsSchlicht f) (ht : t ∈ disk) :
    ContinuousOn (fun r => shrink f r t) (Icc (0:ℝ) 1) := by
  have ha := (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr hf.differentiableOn
  exact (ha.continuousOn.comp (f := fun r : ℝ => (r:ℂ)*t) (by fun_prop)
    (fun _ hr => shrink_mem hr (mem_ball_zero_iff.mpr (disk_small ht)))).mul continuousOn_const

end LeanLibrary.SheetSign
