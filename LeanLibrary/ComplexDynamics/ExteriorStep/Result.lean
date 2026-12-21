module

public import LeanLibrary.ComplexDynamics.ExteriorStep.Metric

/-! Invariant half-planes, with the exact disk-coordinate bound at the marked depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStep

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

open LeanLibrary.NearParabolicFamily
variable {e : ℂ} {s : ℝ}

/-- Inward normal making angle π/6 with the positive real axis. -/
def upper : ℂ := ↑(Real.sqrt 3 / 2) + I / 2

theorem upper_re : upper.re = Real.sqrt 3 / 2 := by norm_num [upper]
theorem upper_im : upper.im = 1/2 := by norm_num [upper]

theorem upper_direction : Direction upper := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg 3
  constructor
  · have he : ‖upper‖^2 = 1 := by
      rw [← normSq_eq_norm_sq,normSq_apply,upper_re,upper_im]
      nlinarith
    nlinarith [norm_nonneg upper]
  · rw [upper_re]
    nlinarith
  · rw [upper_re]
    nlinarith

theorem lower_direction : Direction (conj upper) :=
  ⟨(norm_conj _).trans upper_direction.unit,upper_direction.lo,upper_direction.hi⟩

theorem half_open (e : ℂ) (s : ℝ) : IsOpen (Golusin.half e s) :=
  isOpen_lt continuous_const (continuous_re.comp (continuous_id.mul continuous_const))

theorem half_maps (hf : f ∈ baseClass) (he : Direction e) :
    MapsTo (F f) (Golusin.half e 12.5) (Golusin.half e 12.5) := by
  intro z hz
  change 12.5 < (z * conj e).re at hz
  change 12.5 < (F f z * conj e).re
  linarith [(advance hf he hz.le).1]

theorem half_univalent (hf : f ∈ baseClass) (he : Direction e) :
    AnalyticOnNhd ℂ (F f) (Golusin.half e 12.5) ∧ InjOn (F f) (Golusin.half e 12.5) :=
  ⟨fun z hz => common_analytic hf (lt_of_lt_of_le hz (proj_norm e he.unit z)),
    (common_inj hf he).mono (fun z hz => le_of_lt (show 12.5 < (z * conj e).re from hz))⟩

theorem half_fatou_estimate (hf : f ∈ baseClass) (he : Direction e)
    (hg : AnalyticOnNhd ℂ g (Golusin.half e 12.5)) (hi : InjOn g (Golusin.half e 12.5))
    (ha : ∀ u ∈ Golusin.half e 12.5, g (F f u) = g u + 1)
    (hz : 23.38 ≤ (z * conj e).re) :
    Golusin.derivativeBound g (F f) z (-Real.log (1-0.43^2)) := by
  have hm : z ∈ Golusin.half e 12.5 := show 12.5 < (z * conj e).re by linarith
  apply Golusin.derivativeBound_mono _ (Golusin.cost_mono (half_ratio hf he hz) (by norm_num))
  exact Golusin.fatou_half_plane hg hi he.unit hm (half_maps hf he hm)
    ((half_univalent hf he).1 z hm) (((half_open e 12.5).eventually_mem hm).mono ha)

end LeanLibrary.ExteriorStep
