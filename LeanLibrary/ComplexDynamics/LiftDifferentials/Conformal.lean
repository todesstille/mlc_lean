module

public import LeanLibrary.ComplexDynamics.LiftDifferentials.Trace
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-! LiftDifferentials — Conformal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDifferentials

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.KoenigsGerms
open LeanLibrary.StraightenedOrbits LeanLibrary.OrientedGerms LeanLibrary.MultiplierRegularity
open LeanLibrary.Surgery LeanLibrary.HybridRigidity
variable {a b x y z M L : ℂ} {f g u v U V H F h : ℂ → ℂ} {Φ A : ℂ ≃ₜ ℂ}
variable {K S : Set ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

theorem conformal_product {D : ℂ →L[ℝ] ℂ}
    (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v x)
    (hd : D 1 + I * D I = 0) :
    let T := (fderiv ℝ v x).comp (D.comp (fderiv ℝ u z))
    T 1 + I * T I = 0 := by
  dsimp only
  rw [hu.hasDerivAt.complexToReal_fderiv.fderiv,hv.hasDerivAt.complexToReal_fderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    one_apply_eq_self,smul_eq_mul]
  rw [scalar_differential hd (deriv u z * 1),scalar_differential hd (deriv u z * I)]
  linear_combination (deriv v x * deriv u z * D 1) * I_mul_I

theorem Local.transport (h : Local H K (u z)) (hc : Continuous H)
    (hu : AnalyticAt ℂ u z) (hd : deriv u z ≠ 0) (hv : AnalyticAt ℂ v (H (u z)))
    (he : ∀ᶠ w in 𝓝 z, F w = v (H (u w)))
    (hs : ∀ᶠ w in 𝓝 z, w ∈ S → u w ∈ K) : Local F S z := by
  obtain ⟨V,D,hw,hh,hk⟩ := h
  obtain ⟨_,hg⟩ := coordinate_of_regular hu hd
  obtain ⟨A,ha,hi⟩ := hg.univalent
  obtain ⟨W,hW,hW',hw'⟩ := _root_.mem_nhds_iff.mp hv.eventually_analyticAt
  have hp := hu.continuousAt.eventually (V.isOpen.eventually_mem hw)
  have ht := (hc.continuousAt.comp hu.continuousAt).eventually (hW'.eventually_mem hw')
  obtain ⟨B,hB,hB',hb⟩ := _root_.mem_nhds_iff.mp (he.and (hs.and (hp.and (ht.and
    (hu.eventually_analyticAt.and ((hu.deriv.continuousAt.eventually_ne hd).and
    (eventually_mem_set.mpr ha)))))))
  let T : Opens ℂ := ⟨B,hB'⟩
  have hu' (w : ℂ) (hw : w ∈ T) : AnalyticAt ℂ u w := (hB hw).2.2.2.2.1
  have huu : ContDiffOn ℝ 1 u T :=
    fun w hw => (hu' w hw).restrictScalars.contDiffAt.contDiffWithinAt
  have hvv : ContDiffOn ℝ 1 v W :=
    fun w hw => (show AnalyticAt ℂ v w from hW hw).restrictScalars.contDiffAt.contDiffWithinAt
  have hii : InjOn u T := hi.mono fun _ hw => (hB hw).2.2.2.2.2.2
  have hdd (w : ℂ) (hw : w ∈ T) : (fderiv ℝ u w).det ≠ 0 :=
    (analytic_det (hu' w hw).differentiableAt (hB hw).2.2.2.2.2.1).ne'
  have hm : MapsTo u T V := fun _ hw => (hB hw).2.2.1
  have hm' : MapsTo (fun w => H (u w)) T W := fun _ hw => (hB hw).2.2.2.1
  have hx := (hh.comp_contDiffOn_diffeo huu hii hdd hm).contDiffOn_comp
    (hc.comp_continuousOn huu.continuousOn) hW' hvv hm'
  refine ⟨T,_,hb,hx.congr_ae ?_,?_⟩
  · filter_upwards [ae_restrict_mem T.isOpen.measurableSet] with w hw using (hB hw).1.symm
  · have hy := ae_restrict_comp_of_differentiableOn volume T.isOpen
      (huu.differentiableOn one_ne_zero) hii hdd hm hk
    filter_upwards [hy,ae_restrict_mem T.isOpen.measurableSet] with w hw hw' hw''
    exact conformal_product (hu' w hw').differentiableAt
      (show AnalyticAt ℂ v (H (u w)) from hW (hm' hw')).differentiableAt
      (hw ((hB hw').2.1 hw''))

end LeanLibrary.LiftDifferentials
