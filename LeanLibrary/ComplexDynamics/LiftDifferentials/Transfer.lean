module

public import LeanLibrary.ComplexDynamics.LiftDifferentials.Representatives
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-! LiftDifferentials — Transfer. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDifferentials

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.KoenigsGerms
open LeanLibrary.StraightenedOrbits LeanLibrary.OrientedGerms LeanLibrary.MultiplierRegularity
open LeanLibrary.Surgery LeanLibrary.HybridRigidity
variable {a b x y z M L : ℂ} {f g u v U V H F h : ℂ → ℂ} {Φ A : ℂ ≃ₜ ℂ}
variable {K S : Set ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

theorem left_regular (hv : Linear g y b U V) (hu : Linear f x a u v)
    (hy : H y = x) (hh : Continuous H) :
    ∃ r : ℝ, ∀ w : ℂ, w.re < r →
      AnalyticAt ℂ V (Complex.exp w) ∧ deriv V (Complex.exp w) ≠ 0 ∧
        AnalyticAt ℂ u (H (V (Complex.exp w))) := by
  have hn := hv.inverse.deriv.continuousAt.eventually_ne
    (show deriv V 0 ≠ 0 by rw [hv.normal.deriv];exact one_ne_zero)
  have ht := (hh.continuousAt.comp hv.inverse.continuousAt).tendsto
  rw [comp_apply,hv.center,hy] at ht
  exact far_left ((hv.inverse.eventually_analyticAt.and
    (hn.and (ht.eventually hu.regular.analytic.eventually_analyticAt))).filter_mono nhdsWithin_le_nhds)

theorem local_lift (hv : Linear g y b U V) (hu : Linear f x a u v)
    (hy : H y = x) (hh : Continuous H)
    (hl : ∀ w, Local H K w) (hk : ∀ w, g w ∈ K ↔ w ∈ K)
    (hm : Complex.exp M = b) (hd : Deck F M L)
    (he : ∃ t : ℝ, ∀ w : ℂ, w.re < t → Complex.exp (F w) = u (H (V (Complex.exp w))))
    (z : ℂ) : Local F (stays M V K) z := by
  obtain ⟨r,hr⟩ := left_regular hv hu hy hh
  obtain ⟨s,hs⟩ := uniform_stays hv hm hk
  obtain ⟨t,ht⟩ := he
  obtain ⟨n,hn⟩ := retreat (log_positive hm hv.expands) z (min r (min s t))
  simp only [lt_min_iff] at hn
  obtain ⟨ha,hb,hc⟩ := hr _ hn.1
  let p (w : ℂ) := w-n*M
  have hp : Continuous p := continuous_id.sub continuous_const
  have he' : HasDerivAt (fun w : ℂ => Complex.exp (p w)) (Complex.exp (p z)) z := by
    simpa only [mul_one] using! ((hasDerivAt_id' z).sub_const ((n:ℂ)*M)).cexp
  have ht' : AnalyticAt ℂ (representative M V n) z :=
    ha.comp_of_eq ((show AnalyticAt ℂ p z from analyticAt_id.sub analyticAt_const).cexp) rfl
  have hd' : deriv (representative M V n) z ≠ 0 := by
    have hc' : HasDerivAt (representative M V n)
        (deriv V (Complex.exp (p z)) * Complex.exp (p z)) z :=
      HasDerivAt.comp z ha.differentiableAt.hasDerivAt he'
    rw [hc'.deriv]
    exact mul_ne_zero hb (Complex.exp_ne_zero _)
  obtain ⟨q,hq⟩ := coordinate_of_regular (Complex.differentiable_exp.analyticAt (F (p z)))
    (by rw [Complex.deriv_exp];exact Complex.exp_ne_zero _)
  have hq' := hq.inverse
  rw [ht _ hn.2.2] at hq'
  have hh' : AnalyticAt ℂ (fun w => q (u w) + n*L) (H (representative M V n z)) :=
    (hq'.comp hc).add analyticAt_const
  refine (hl _).transport hh ht' hd' hh' ?_ ?_
  · filter_upwards [(Complex.continuous_re.comp hp).continuousAt.eventually (gt_mem_nhds hn.2.2),
      (hd.cont.comp hp).continuousAt.eventually hq.left] with w hw hw'
    change q (Complex.exp (F (w-n*M))) = F (w-n*M) at hw'
    rw [ht _ hw,hd.translate] at hw'
    exact (eq_sub_iff_add_eq.mp hw').symm
  · filter_upwards [(Complex.continuous_re.comp hp).continuousAt.eventually (gt_mem_nhds hn.2.1)]
      with w hw using (hs w n hw).mp

end LeanLibrary.LiftDifferentials
