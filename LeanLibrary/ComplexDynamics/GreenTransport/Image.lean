module

public import LeanLibrary.ComplexDynamics.GreenTransport.Jacobian
public import TauCeti.Analysis.Green.IndexOne

/-! GreenTransport — Image. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.GreenTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Green Bornology LeanLibrary.Beltrami
open scoped ComplexConjugate
variable {Ω : Opens ℂ} {F G l : ℂ → ℂ} {U K : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}

theorem smooth_image (h : Positive γ a b) (hl : AnalyticOnNhd ℂ l (hull γ a b))
    (hi : InjOn l (inside γ a b)) (hf : ContDiff ℝ 1 F) :
    (∫ t in a..b, F (l (γ t)) * (deriv l (γ t) * deriv γ t)) =
      2*I * ∫ z in l '' inside γ a b, conjWirtingerDeriv F z 1 := by
  let V := {z | AnalyticAt ℂ l z}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hz =>
    (show AnalyticAt ℂ l _ from hz).eventually_analyticAt
  have ha : AnalyticOnNhd ℂ l V := fun _ hz => hz
  have hc : ContDiffOn ℝ 1 (fun w => F (l w) * deriv l w) V :=
    (hf.comp_contDiffOn ((ha.contDiffOn ho.uniqueDiffOn).restrict_scalars ℝ)).mul
      ((ha.deriv.contDiffOn ho.uniqueDiffOn).restrict_scalars ℝ)
  rw [image_integral h.open_inside (hl.mono sdiff_subset) hi (hf.differentiable one_ne_zero),
    ← smooth h ho (fun z hz => hl z hz) hc]
  exact intervalIntegral.integral_congr (fun _ _ => (mul_assoc _ _ _).symm)

/-- Green's formula for inner-univalent holomorphic images. Neither
nonvanishing boundary derivatives nor boundary injectivity are assumed.
The field is continuous with locally integrable distributional dbar. -/
theorem weak_image (h : Positive γ a b) (hl : AnalyticOnNhd ℂ l (hull γ a b))
    (hi : InjOn l (inside γ a b)) (hs : l '' hull γ a b ⊆ Ω)
    (hf : ContinuousOn F Ω) (hg : HasWeakConjWirtingerDerivOn volume Ω F G) :
    (∫ t in a..b, F (l (γ t)) * (deriv l (γ t) * deriv γ t)) =
      2*I * ∫ z in l '' inside γ a b, G z := by
  have hk := h.compact.image_of_continuousOn hl.continuousOn
  obtain ⟨u,hu,ht,ha⟩ := InteriorDbar.limits hg hf hk hs
  have hw : IntervalIntegrable (fun t => deriv l (γ t) * deriv γ t) volume a b :=
    h.ac.intervalIntegrable_deriv_of_finiteDimensional.continuousOn_mul
      (hl.deriv.continuousOn.comp h.ac.continuousOn h.boundary)
  have hc := hl.continuousOn.comp h.ac.continuousOn h.boundary
  have hm : MapsTo (l ∘ γ) (uIcc a b) (l '' hull γ a b) :=
    (mapsTo_image l _).comp h.boundary
  have hb := InteriorDbar.boundary_limit hk (fun n => (hu n).continuous)
    (hf.mono hs) ht hc hm hw
  have hd := (ha (l '' inside γ a b) (image_mono sdiff_subset)).const_mul (2*I)
  exact tendsto_nhds_unique_of_eventuallyEq hb hd
    (Eventually.of_forall (fun n => smooth_image h hl hi (hu n)))

end LeanLibrary.GreenTransport
