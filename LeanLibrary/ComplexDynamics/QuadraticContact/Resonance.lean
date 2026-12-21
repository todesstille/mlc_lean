module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem resonance_identity {F G h : ℂ → ℂ} {a : ℂ} {ν : ℕ}
    (hF : Continuous F) (hG : Continuous G) (hf : F a = a) (hg : G a = a)
    (hcomm : Function.Commute F G) (hh : ContinuousAt h a)
    (he : (fun z => F z - z) =ᶠ[𝓝 a] fun z => (z - a) ^ (ν + 1) * h z)
    (D : ℂ → ℂ → ℂ) (hD : Continuous (uncurry D))
    (hsec : ∀ x y, G x - G y = (x - y) * D x y) :
    D a a ^ (ν + 1) * h a = h a * D a a := by
  -- BEGIN PROOF
  have hGt : Tendsto G (𝓝 a) (𝓝 a) := by
    simpa only [hg] using (hG.continuousAt : ContinuousAt G a).tendsto
  have hcomp : ∀ᶠ z in 𝓝 a, F (G z) - G z = (G z - a) ^ (ν + 1) * h (G z) :=
    hGt.eventually he
  have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  have heq : (fun z ↦ D z a ^ (ν + 1) * h (G z)) =ᶠ[𝓝[≠] a]
      fun z ↦ h z * D (F z) z := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      hcomp.filter_mono nhdsWithin_le_nhds, hne] with z hz hzG hza
    have hsecG : G z - a = (z - a) * D z a := by
      simpa only [hg] using hsec z a
    apply mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hza))
    calc
      (z - a) ^ (ν + 1) * (D z a ^ (ν + 1) * h (G z)) = F (G z) - G z := by
        rw [hzG, hsecG, mul_pow, mul_assoc]
      _ = (z - a) ^ (ν + 1) * (h z * D (F z) z) := by
        rw [hcomm z, hsec (F z) z, hz, mul_assoc]
  have hleft : ContinuousAt (fun z ↦ D z a ^ (ν + 1) * h (G z)) a :=
    ((hD.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)).pow _).mul
      ((hg.symm ▸ hh).comp hG.continuousAt)
  have hright : ContinuousAt (fun z ↦ h z * D (F z) z) a :=
    hh.mul (hD.continuousAt.comp (hF.continuousAt.prodMk continuousAt_id))
  simpa only [hg, hf] using tendsto_nhds_unique_of_eventuallyEq
    hleft.continuousWithinAt.tendsto hright.continuousWithinAt.tendsto heq
  -- END PROOF

end LeanLibrary.QuadraticContact
