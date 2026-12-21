module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Uniqueness

/-! The chart interface is realized in every degree, including positive-area filled sets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

open Polynomial
open scoped Polynomial

/-- Sanity check on the whole interface. The hypotheses on an individual
chart are simultaneously satisfiable for each P of degree at least two. -/
theorem identity_chart {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    HybridStraightening (fun z => P.eval z) P.filledJuliaSet P (OpenPartialHomeomorph.refl ℂ) := by
  obtain ⟨U,hu,hi,_,hk⟩ := exists_open_between_and_isCompact_closure
    (isCompact_filledJuliaSet hd) isOpen_univ (subset_univ _)
  let V : Opens ℂ := ⟨U,hu⟩
  have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr (hk.isBounded.subset subset_closure).measure_lt_top.ne
  let D := fun _ : ℂ => ContinuousLinearMap.id ℝ ℂ
  have hw : HasWeakFDerivOn volume V (id : ℂ → ℂ) D := by
    have he : fderiv ℝ (id : ℂ → ℂ) = D := funext fun _ => fderiv_id
    rw [← he]
    exact hasWeakFDerivOn_of_differentiableOn (by
      rw [he]; exact continuousOn_const.locallyIntegrableOn hu.measurableSet) (fun _ _ => differentiableAt_id)
  have he : MemLp D 2 (volume.restrict V) := memLp_const _
  refine ⟨⟨image_id _,univ,isOpen_univ,subset_univ _,subset_univ _,mapsTo_univ _ _,fun _ _ => rfl⟩,
    ?_,⟨V,D,hi,continuousOn_id,hw,he,?_⟩,
    ⟨V,D,1,hi,continuousOn_id,injOn_id _,hw,he,zero_le_one,?_⟩⟩
  · intro x hx
    refine ⟨univ,fun _ => 0,isOpen_univ,subset_univ _,continuousOn_const,fun z hz => ?_⟩
    change Complex.exp 0 = (z-x)/(z-x)
    exact Complex.exp_zero.trans (div_self (sub_ne_zero.mpr (fun (e : z = x) => hz.2 (e.symm ▸ hx)))).symm
  · exact .of_forall fun z => by simp [D]
  · refine .of_forall fun z => ⟨hasFDerivAt_id _,?_⟩
    simp [D,ContinuousLinearMap.det]

end LeanLibrary.HybridRigidity
