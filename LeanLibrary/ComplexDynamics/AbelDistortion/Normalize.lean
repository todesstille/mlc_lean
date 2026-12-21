module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem rescale_schlicht {ψ : ℂ → ℂ} {w d : ℂ} {R : ℝ} (h : AbelDisk ψ w d R)
    (hr : 0 < R) (hd : deriv ψ w ≠ 0)
    (hm : MapsTo (fun z : ℂ => w + R*z) (ball 0 1) (ball w R))
    (hi : Injective (fun z : ℂ => w + R*z)) : IsSchlicht (rescale ψ w R) := by
  -- BEGIN PROOF
  have hR : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn := mul_ne_zero hR hd
  have ha (z : ℂ) : HasDerivAt (fun t : ℂ => w + R * t) (R : ℂ) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (R : ℂ)).const_add w
  have hres (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      HasDerivAt (rescale ψ w R)
        (deriv ψ (w + R * z) * R / (R * deriv ψ w)) z :=
    ((((h.analytic _ (hm hz)).differentiableAt.hasDerivAt).comp z (ha z)).sub_const
      (ψ w)).div_const (R * deriv ψ w)
  refine Complex.isSchlicht_iff.mpr ⟨fun z hz => (hres z hz).differentiableAt.differentiableWithinAt,
    ?_, by simp [rescale], ?_⟩
  · intro x hx y hy he
    change (ψ (w + R * x) - ψ w) / (R * deriv ψ w) =
      (ψ (w + R * y) - ψ w) / (R * deriv ψ w) at he
    exact hi (h.injective (hm hx) (hm hy) (sub_left_inj.mp ((div_left_inj₀ hn).mp he)))
  · rw [(hres 0 (mem_ball_self zero_lt_one)).deriv]
    simp only [mul_zero, add_zero]
    rw [mul_comm (deriv ψ w), div_self hn]
  -- END PROOF

end LeanLibrary.AbelDistortion
