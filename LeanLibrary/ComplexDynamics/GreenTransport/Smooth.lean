module

public import LeanLibrary.ComplexDynamics.GreenTransport.Orientation
public import TauCeti.Analysis.Green.IndexOne

/-! GreenTransport — Smooth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.GreenTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Green Bornology LeanLibrary.Beltrami
open scoped ComplexConjugate
variable {Ω : Opens ℂ} {F G l : ℂ → ℂ} {U K : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}

theorem projected (h : Positive γ a b) (ho : IsOpen U) (hs : hull γ a b ⊆ U)
    (hf : ContDiffOn ℝ 1 F U) (L : ℂ →L[ℝ] ℝ) :
    L (∫ t in a..b, F (γ t) * deriv γ t) =
      L (∫ z in inside γ a b, 2*I*conjWirtingerDeriv F z 1) := by
  have hp := L.contDiff.comp_contDiffOn hf
  have hq := L.contDiff.comp_contDiffOn (quarterTurn.contDiff.comp_contDiffOn hf)
  have he := (green_ac_index_one h.lt h.ac h.closed ho hs hp hq h.index).2.2
  have hc : ContinuousOn (fun z => 2*I*conjWirtingerDeriv F z 1) U := by
    have hd := hf.continuousOn_fderiv_of_isOpen ho le_rfl
    simp only [conjWirtingerDeriv_apply,smul_eq_mul,mul_one]
    exact continuousOn_const.mul (continuousOn_const.mul
      ((hd.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hd.clm_apply continuousOn_const))))
  have hw : IntervalIntegrable (fun t => F (γ t) * deriv γ t) volume a b :=
    h.ac.intervalIntegrable_deriv_of_finiteDimensional.continuousOn_mul
      (hf.continuousOn.comp h.ac.continuousOn (h.boundary.mono_right hs))
  have hi : IntegrableOn (fun z => 2*I*conjWirtingerDeriv F z 1) (inside γ a b) :=
    ((hc.mono hs).integrableOn_compact h.compact).mono_set sdiff_subset
  rw [← L.intervalIntegral_comp_comm hw,← L.integral_comp_comm hi]
  refine Eq.trans ?_ (he.trans ?_)
  · exact intervalIntegral.integral_congr (fun t _ => (line L F γ t).symm)
  exact setIntegral_congr_fun h.open_inside.measurableSet (fun z hz =>
    area L ((hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hs hz.1))))

theorem smooth (h : Positive γ a b) (ho : IsOpen U) (hs : hull γ a b ⊆ U)
    (hf : ContDiffOn ℝ 1 F U) :
    (∫ t in a..b, F (γ t) * deriv γ t) =
      2*I * ∫ z in inside γ a b, conjWirtingerDeriv F z 1 := by
  rw [← integral_const_mul]
  exact Complex.ext (projected h ho hs hf reCLM) (projected h ho hs hf imCLM)

end LeanLibrary.GreenTransport
