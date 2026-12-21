module

public import LeanLibrary.ComplexDynamics.DirichletReplacement.Result

/-! Part II §5, support of the inverse lift on physical period cells. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalLiftSupport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.KoenigsGerms
open LeanLibrary.StraightenedOrbits LeanLibrary.OrientedGerms LeanLibrary.MultiplierRegularity
open LeanLibrary.Surgery LeanLibrary.HybridRigidity
variable {a b x y z M L : ℂ} {f g u v U V H F h : ℂ → ℂ} {Φ A : ℂ ≃ₜ ℂ}
variable {K S : Set ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

open LeanLibrary.LiftDifferentials LeanLibrary.PeriodTiles LeanLibrary.PeriodIntegrals
open LeanLibrary.ExteriorSheets LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.SatellitePlanes LeanLibrary.ExternalSeries

/-- Null exceptional sets in the target can be discarded in a weak
derivative identity even without assuming that their preimages are null. -/
theorem inverse_null (hq : QCOn {z} H) (hS : volume S = 0) :
    Local H (H ⁻¹' S) z := by
  obtain ⟨O,D,k,ho,hc,hi,hw,hm,hk,hd⟩ := hq
  let N := toMeasurable volume S
  let B : ℂ → ℂ →L[ℝ] ℂ := N.indicator (fun _ => ContinuousLinearMap.id ℝ ℂ)
  have hn : volume N = 0 := (measure_toMeasurable S).trans hS
  have hb : Measurable B := measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hg := pull_bound (U:=⊤) hk hd hi (mapsTo_univ H _) B
  have he : (∫⁻ w in (↑(⊤ : Opens ℂ) : Set ℂ), ‖B w‖ₑ ^ 2) = 0 := by
    rw [Opens.coe_top,Measure.restrict_univ]
    have hn' : ∀ᵐ w : ℂ, w ∉ N := by simpa [ae_iff] using hn
    refine (lintegral_eq_zero_iff' (hb.aemeasurable.eNorm.pow_const _)).mpr ?_
    filter_upwards [hn'] with w hw
    simp [B,hw,← ofReal_norm]
  rw [he,mul_zero] at hg
  have hm' := pull_measurable hc hm.aestronglyMeasurable hb
  have ht := (lintegral_eq_zero_iff' (hm'.aemeasurable.eNorm.pow_const 2)).mp
    (le_zero_iff.mp hg)
  refine ⟨O,D,ho (mem_singleton _),hw,?_⟩
  filter_upwards [ht] with w hw he
  have hx : H w ∈ N := subset_toMeasurable volume S he
  have ha : pull H D B w = D w := by simp [pull,B,hx]
  rw [ha] at hw
  have hz : D w = 0 := by simpa [← ofReal_norm] using hw
  simp [hz]

theorem union (hh : Local H K z) (hg : Local H S z) : Local H (K ∪ S) z := by
  obtain ⟨U,D,hu,hd,hk⟩ := hh
  obtain ⟨W,T,hw,ht,hs⟩ := hg
  have hi := hd.mono (inf_le_left : U ⊓ W ≤ U)
  refine ⟨U ⊓ W,D,⟨hu,hw⟩,hi,?_⟩
  filter_upwards [hi.ae_eq (ht.mono inf_le_right),ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left (s:=(U : Set ℂ)) (t:=(W : Set ℂ))) hk,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hs] with w hw hx hy hz
  exact hz.elim hx (fun h => hw.symm ▸ hy h)

end LeanLibrary.PhysicalLiftSupport
