module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem flip_data :
    Collision (fun t z => (t - 1) * z + z ^ 2) 2 0 ∧
    Parent (fun t z => (t - 1) * z + z ^ 2) 0 (fun _ => 0) ∧
    HasDerivAt (old (fun t z => (t - 1) * z + z ^ 2) (fun _ => 0) 2) (-2) 0 := by
  -- BEGIN PROOF
  let f : Family := fun t z => (t - 1) * z + z ^ 2
  change Collision f 2 0 ∧ Parent f 0 (fun _ => 0) ∧
    HasDerivAt (old f (fun _ => 0) 2) (-2) 0
  have hfst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, 0) := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (0, 0) := analyticAt_snd
  have han : AnalyticAt ℂ (uncurry f) (0, 0) :=
    ((hfst.fun_sub analyticAt_const).fun_mul hsnd).fun_add (hsnd.fun_pow 2)
  have hfix (t : ℂ) : f t 0 = 0 := by simp [f]
  have hderiv (t : ℂ) : deriv (f t) 0 = t - 1 := by
    have h : HasDerivAt (f t) (t - 1) 0 := by
      simpa [f] using (((hasDerivAt_id' (0 : ℂ)).const_mul (t - 1)).fun_add
        ((hasDerivAt_id' (0 : ℂ)).fun_pow 2))
    exact h.deriv
  have hfactor (z : ℂ) : gap (f 0) 2 z = z ^ 3 * (2 - z) := by
    change z - (f 0)^[Nat.succ 1] z = _
    rw [Function.iterate_succ_apply, Function.iterate_one]
    dsimp [f]
    ring
  have hunit : AnalyticAt ℂ (fun z : ℂ => 2 - z) 0 :=
    analyticAt_const.fun_sub analyticAt_id
  have hgap : AnalyticAt ℂ (gap (f 0) 2) 0 :=
    ((analyticAt_id.fun_pow 3).fun_mul hunit).congr (Eventually.of_forall fun z => (hfactor z).symm)
  have horder : analyticOrderAt (gap (f 0) 2) 0 = ((2 + 1 : ℕ) : ℕ∞) := by
    refine hgap.analyticOrderAt_eq_natCast.mpr ⟨_, hunit, by norm_num, ?_⟩
    exact Eventually.of_forall fun z => by simpa [smul_eq_mul] using hfactor z
  refine ⟨⟨by decide, han, hfix 0, ?_, horder⟩,
    ⟨analyticAt_const, rfl, Eventually.of_forall hfix⟩, ?_⟩
  · rw [hderiv, zero_sub]
    exact IsPrimitiveRoot.neg_one 0 (by decide)
  · have hold : old f (fun _ => 0) 2 = (fun t : ℂ => (t - 1) ^ 2) := by
      funext t
      rw [old, hderiv]
    rw [hold]
    have hshift : HasDerivAt (fun t : ℂ => t - 1) 1 0 :=
      (hasDerivAt_id' (0 : ℂ)).sub_const 1
    convert hshift.pow 2 using 1 <;> norm_num
  -- END PROOF

end LeanLibrary.Satellite
