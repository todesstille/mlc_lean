module

public import LeanLibrary.ComplexDynamics.Tuning.MovingInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Uniqueness after changing coordinates in a finite pullback. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

namespace Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

/-- A continuous lift through a nonconstant entire function is entire.
Critical values of the projection cause only removable singularities. -/
theorem analytic_lift (hf : Differentiable ℂ f) (hg : Continuous g)
    (hh : Differentiable ℂ (f ∘ g)) (hn : ∃ a b, (f ∘ g) a ≠ (f ∘ g) b) :
    Differentiable ℂ g := by
  obtain ⟨a,b,hn⟩ := hn
  intro x
  have he : ∀ᶠ z in 𝓝[≠] x, (f ∘ g) z ≠ (f ∘ g) x := by
    apply ((hh.analyticAt x).eventually_eq_or_eventually_ne
      (analyticAt_const (v:=(f ∘ g) x))).resolve_left
    intro ht
    have hc := (show AnalyticOnNhd ℂ (f ∘ g) univ from fun y _ => hh.analyticAt y).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_univ (mem_univ x) ht
    exact hn ((hc (mem_univ a)).trans (hc (mem_univ b)).symm)
  have hz : ∀ᶠ z in 𝓝[≠] (g x), deriv f z ≠ 0 := by
    apply (hf.analyticAt (g x)).deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro ht
    have hc := (show AnalyticOnNhd ℂ (deriv f) univ from fun y _ => (hf.analyticAt y).deriv)
      |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
        (mem_univ (g x)) ht
    exact hn (is_const_of_deriv_eq_zero hf (fun z => hc (mem_univ z)) _ _)
  have ht : Tendsto g (𝓝[≠] x) (𝓝[≠] g x) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      he.mono fun z h => show g z ≠ g x from fun hu => h (congrArg f hu)⟩
  apply removable hg
  filter_upwards [ht.eventually hz] with z h
  have hu := (hf.analyticAt (g z)).hasStrictDerivAt
  exact ((hu.to_localInverse h).hasDerivAt.differentiableAt.comp z (hh z)).congr_of_eventuallyEq
    (((hg.tendsto z).eventually (hu.eventually_left_inverse h)).mono fun _ h => h.symm)

theorem smooth_energy (h : ContDiff ℝ 1 f) (x : ℂ) : EnergyAt f (fderiv ℝ f) x := by
  let V : Opens ℂ := ⟨ball x 1,isOpen_ball⟩
  have hd := h.continuous_fderiv one_ne_zero
  have hb : IsBounded (V : Set ℂ) := isBounded_ball
  refine ⟨V,mem_ball_self one_pos,hb,hasWeakFDerivOn_of_differentiableOn
    (hd.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)
    (fun z _ => h.differentiable one_ne_zero z),?_⟩
  exact (memLpLoc_iff.mp hd.continuousOn.memLpLoc _ (subset_univ _) hb.isCompact_closure).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

def Resolved (f : ℂ → ℂ) (H : ℂ ≃ₜ ℂ) : Prop :=
  Differentiable ℂ (f ∘ H.symm) ∧ Tendsto (fun z => H z - z) (cobounded ℂ) (𝓝 0)

theorem resolved_of_solution (hf : ContDiff ℝ 1 f)
    (he : ∀ z, second f z = μ z * first f z)
    (h : Solution μ p H u v) (hp : 2 ≤ p) (hk : k < 1) (hd : Data μ k R) : Resolved f H := by
  refine ⟨fun z => factor h hp hk hd hf.continuous (measurable_fderiv ℝ _)
    (smooth_energy hf _) (.of_forall fun x => ⟨first f x,?_⟩),h.infinity⟩
  rw [← he]
  exact fderiv_eq_wirtingerPartsCLM _ _

/-- The selected lift has to agree globally with the transition of
normalized solutions. Regularity of the lift itself is not assumed. -/
theorem Resolved.compare (hf : Resolved f H) (hg : Resolved g L)
    (hl : Continuous u) (he : f ∘ u = g) (ho : u =ᶠ[cobounded ℂ] id)
    (hn : ∃ a b, g a ≠ g b) : H ∘ u = L := by
  let T := H ∘ u ∘ L.symm
  have ht : (f ∘ H.symm) ∘ T = g ∘ L.symm := by
    funext z
    simp [T,← he]
  have hT : Differentiable ℂ T := by
    refine analytic_lift hf.1 (H.continuous.comp (hl.comp L.symm.continuous)) (ht ▸ hg.1) ?_
    obtain ⟨a,b,h⟩ := hn
    rw [ht]
    exact ⟨L a,L b,by simpa⟩
  have hb : Tendsto (T - id) (cocompact ℂ) (𝓝 0) := by
    have hu := hf.2.sub hg.2
    rw [sub_zero,cobounded_eq_cocompact] at hu
    rw [cobounded_eq_cocompact] at ho
    have hs := (isProperMap_iff_tendsto_cocompact.mp L.symm.isProperMap).2
    apply (hu.comp hs).congr'
    filter_upwards [hs.eventually ho] with z hz
    simp [T,show u (L.symm z) = L.symm z from hz]
  have h₀ := (hT.sub differentiable_id).eq_const_of_tendsto_cocompact hb
  funext z
  simpa [T] using sub_eq_zero.mp (congrFun h₀ (L z))

end Variation

end LeanLibrary.Tuning
