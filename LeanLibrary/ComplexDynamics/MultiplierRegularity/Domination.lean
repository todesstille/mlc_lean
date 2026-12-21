module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem mass_domination {c : ℂ} {P S : Set ℂ} {H : ℂ → ℂ}
    (hi : Invariant c P H) (hs : S ⊆ Pᶜ) (hc : ContinuousOn H S)
    (ht : IsCompact (quadraticMap c ⁻¹' S))
    (hd : ContinuousOn H (quadraticMap c ⁻¹' S)) (hm : MeasurableSet half) :
    (∫ w in (quadraticMap c ⁻¹' S) ∩ half, ‖2 * w‖^2 * ‖H (quadraticMap c w)‖) ≤
      ∫ w in (quadraticMap c ⁻¹' S) ∩ half, ‖H w‖ + ‖H (-w)‖ := by
  -- BEGIN PROOF
  let T := quadraticMap c ⁻¹' S
  have hQ : Continuous (quadraticMap c) := (differentiable_quadraticMap c).continuous
  have hweight : Continuous (fun w : ℂ ↦ ‖2 * w‖ ^ 2) :=
    ((continuous_const.mul continuous_id).norm).pow 2
  have hleft : ContinuousOn (fun w ↦ ‖2 * w‖ ^ 2 * ‖H (quadraticMap c w)‖) T :=
    hweight.continuousOn.mul (hc.norm.comp hQ.continuousOn (fun _ hw ↦ hw))
  have hneg : MapsTo (fun w : ℂ ↦ -w) T T := by
    intro w hw
    change quadraticMap c (-w) ∈ S
    rw [quadraticMap_def, neg_sq, ← quadraticMap_def]
    exact hw
  have hright : ContinuousOn (fun w ↦ ‖H w‖ + ‖H (-w)‖) T :=
    hd.norm.add (hd.norm.comp continuous_neg.continuousOn hneg)
  refine setIntegral_mono_on ((hleft.integrableOn_compact ht).mono_set inter_subset_left)
    ((hright.integrableOn_compact ht).mono_set inter_subset_left) (ht.measurableSet.inter hm) ?_
  intro w hw
  by_cases hw0 : w = 0
  · subst w
    simp
  · have heq : ‖2 * w‖ ^ 2 * ‖H (quadraticMap c w)‖ = ‖H w + H (-w)‖ := by
      simpa only [norm_mul, norm_pow] using
        congrArg (fun z : ℂ ↦ ‖z‖) (hi w hw0 (hs hw.1))
    exact heq.le.trans (norm_add_le _ _)
  -- END PROOF

end LeanLibrary.MultiplierRegularity
