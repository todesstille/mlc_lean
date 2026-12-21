module

public import LeanLibrary.ComplexDynamics.Beltrami.Distortion
public import LeanLibrary.ComplexDynamics.HybridRigidity.Trace

/-! Compatibility with the analytic hypotheses of hybrid rigidity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open HybridRigidity
variable {K : Set ℂ}

theorem Solution.qcOn (h : Solution μ p F u v) (hk : k < 1) (d : Data μ k R)
    (hp : 2 ≤ p) (hK : Bornology.IsBounded K) : QCOn K F := by
  obtain ⟨H,rfl⟩ := h.homeomorphism hk d hp
  obtain ⟨r,hr⟩ := hK.subset_ball 0
  let V : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have hb : Bornology.IsBounded (V : Set ℂ) := isBounded_ball
  have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  refine ⟨V,_,(1+(k:ℝ))/(1-k),hr,h.continuous.continuousOn,H.injective.injOn,h.weak V,
    (h.local_mem hb).mono_exponent hp,by positivity,?_⟩
  filter_upwards [ae_restrict_of_ae (h.distortion hk d hp)] with z hz
  exact ⟨hz.1,hz.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))⟩

theorem Solution.traceOn (h : Solution μ p F u v) (hp : 2 ≤ p)
    (hK : Bornology.IsBounded K) (hm : ∀ᵐ z ∂volume.restrict K, μ z = 0) : TraceOn K F := by
  obtain ⟨r,hr⟩ := hK.subset_ball 0
  let V : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have hb : Bornology.IsBounded (V : Set ℂ) := isBounded_ball
  have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine ⟨V,_,hr,h.continuous.continuousOn,h.weak V,(h.local_mem hb).mono_exponent hp,?_⟩
  filter_upwards [hm,ae_restrict_of_ae h.equation] with z hz he
  simp [he,hz,wirtingerPartsCLM_apply,← mul_assoc]

theorem Solution.holomorphic (h : Solution μ p F u v) {U : Opens ℂ}
    (hm : ∀ᵐ z ∂volume.restrict (U : Set ℂ), μ z = 0) : DifferentiableOn ℂ F U := by
  have hv : v =ᵐ[volume.restrict (U : Set ℂ)] 0 := by
    filter_upwards [hm,ae_restrict_of_ae h.equation] with z hz he
    simp [he,hz]
  obtain ⟨g,hg,he⟩ := ((weak_bar (h.weak U)).congr_ae_deriv hv).exists_differentiableOn_ae_eq
  exact hg.congr (Measure.eqOn_of_ae_eq he h.continuous.continuousOn hg.continuousOn
    (by rw [U.isOpen.interior_eq]; exact subset_closure))

end LeanLibrary.Beltrami
