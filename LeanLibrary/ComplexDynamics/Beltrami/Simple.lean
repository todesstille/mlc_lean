module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Linear extension from square-integrable simple functions for interpolation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

open MeasureTheory.Lp

/-- Only the values on integrable simple functions will be used. -/
theorem simple_extension (T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)) :
    ∃ U : SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ),
      ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume), U s = (T (hs.toLp s)).val := by
  let S : Submodule ℂ (SimpleFunc ℂ ℂ) :=
    { carrier := {f | MemLp f 2 volume}
      zero_mem' := MemLp.zero
      add_mem' := fun hf hg => MemLp.add hf hg
      smul_mem' := fun c _ hf => MemLp.const_smul hf c }
  let j : S →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
    { toFun := fun s => (show MemLp (s.val : ℂ → ℂ) 2 volume from s.property).toLp _
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by simp)
      map_smul' := fun c a => by
        rw [RingHom.id_apply,← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by simp) }
  obtain ⟨J,hJ⟩ := LinearMap.exists_extend j
  let v := (LpSubmodule ℂ ℂ 2 (volume : Measure ℂ)).subtype
  refine ⟨v.comp (T.toLinearMap.comp J),fun s hs => ?_⟩
  have he : J s = hs.toLp s := LinearMap.congr_fun hJ ⟨s,hs⟩
  exact congrArg (fun w => v (T w)) he

end LeanLibrary.Beltrami
