module

public import LeanLibrary.ComplexDynamics.PhysicalLiftSupport.Retreat

/-! PhysicalLiftSupport — Model. -/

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

/-- Pull back a model set consisting of the filled part and a null
remainder. Only the original hybrid trace is used for the former. -/
theorem inverse_lift (hv : Linear g y b U V) (hu : Linear f x a u v)
    (hy : Φ x = y) (hh : PlaneQC Φ) (ht : TraceOn S Φ) (hs : IsCompact S)
    (he : Φ '' S = K) (hk : ∀ w, g w ∈ K ↔ w ∈ K)
    (hm : Complex.exp M = b) (hl : Complex.exp L = a)
    (hd : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L)
    {J : Set ℂ} (hj : volume (J \ stays M V K) = 0) :
    ∃ E, HasWeakFDerivOn volume ⊤ (⇑A.symm) E ∧
      ∀ᵐ z : ℂ, A.symm z ∈ J → bar E z = 0 := by
  have h₀ : ∀ w, QCOn {w} Φ :=
    fun w => (hh.local_bounds (isCompact_singleton (x:=w)).isBounded).1
  have hf := (Φ.continuous.continuousAt.comp hu.inverse.continuousAt).tendsto
  rw [comp_apply,hu.center,hy] at hf
  obtain ⟨r,hr⟩ := far_left ((hf.eventually hv.regular.left).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hS⟩ := uniform_stays hv hm hk
  obtain ⟨t,hT⟩ := hd.second
  obtain ⟨l,hL⟩ := far_left (hv.inverse.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)
  apply global_weak (K:=A.symm ⁻¹' J)
  intro z
  refine by_retreat hu hv hy Φ.continuous hl hd.inverse hd.second z ?_
  filter_upwards [retreat_more (log_positive hl hu.expands) z (min r t),
    retreat_more (log_positive hm hv.expands) (A.symm z) (min s l)] with n hn hn'
  let W := {w : ℂ | (w-n*M).re < l}
  let N := representative M V n '' ((J \ stays M V K) ∩ W)
  have hN : volume N = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume _
      (measure_mono_null inter_subset_left hj)
    intro w hw
    have hg : AnalyticAt ℂ (representative M V n) w :=
      (hL _ hw.2).comp_of_eq
        ((show AnalyticAt ℂ (fun u : ℂ => u-n*M) w from analyticAt_id.sub analyticAt_const).cexp) rfl
    exact (hg.differentiableAt.restrictScalars ℝ).differentiableWithinAt
  refine ⟨S ∪ Φ ⁻¹' N,fun w => union (chart_local h₀ ht hs w) (inverse_null (h₀ w) hN),?_⟩
  have h₁ : Continuous (fun w : ℂ => (w-n*L).re) := by fun_prop
  have h₂ : Continuous (fun w : ℂ => (A.symm w-n*M).re) := by fun_prop
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds hn),
    h₂.continuousAt.eventually (gt_mem_nhds hn')] with w hw hw' hwJ
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hw
  obtain ⟨hc,hd'⟩ := lt_min_iff.mp hw'
  have eq : Φ (representative L v n w) = representative M V n (A.symm w) := by
    rw [representative,representative,← hd.inverse.translate,hT _ hb]
    exact (hr _ ha).symm
  by_cases hwk : A.symm w ∈ stays M V K
  · left
    have hin := (hS _ _ hc).mp hwk
    rw [← eq,← he] at hin
    exact Φ.injective.mem_set_image.mp hin
  · right
    exact ⟨_,⟨⟨hwJ,hwk⟩,hd'⟩,eq.symm⟩

end LeanLibrary.PhysicalLiftSupport
