module

public import LeanLibrary.ComplexDynamics.Tuning.Resolvent
public import LeanLibrary.ComplexDynamics.Tuning.Selection

/-! Invariant complex structures for quadratic maps, with equality only almost everywhere. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.ExteriorLogarithm
open Polynomial LeanLibrary.ExternalUniformization LeanLibrary.MilnorGeometry
open LeanLibrary.MarkedStraightening LeanLibrary.DirectMotion LeanLibrary.CanonicalRays
open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

variable {c d t : ℂ} {n : ℕ}

def Preserved (c : ℂ) (μ : ℂ → ℂ) : Prop :=
  ∀ᵐ z ∂volume, μ (quadraticMap c z) * conj (2*z) = μ z * (2*z)

theorem Preserved.scale (h : Preserved c μ) (t : ℂ) : Preserved c (t • μ) := by
  filter_upwards [h] with z hz
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,hz]

theorem quadratic_derivative (c z : ℂ) :
    HasFDerivAt (quadraticMap c) (wirtingerPartsCLM (2*z) 0) z := by
  convert (hasDerivAt_quadraticMap c z).hasFDerivAt.restrictScalars ℝ using 1
  ext1 w
  simp [wirtingerPartsCLM_apply,mul_comm]

theorem regular_quadratic (c : ℂ) (hz : z ≠ 0) :
    RegularAt (quadraticMap c) (fun w => wirtingerPartsCLM (2*w) 0) z := by
  have he : (fun w => wirtingerPartsCLM (2*w) 0) = fderiv ℝ (quadraticMap c) :=
    funext fun _ => (quadratic_derivative _ _).fderiv.symm
  have he' : (fun w => wirtingerPartsCLM (first (quadraticMap c) w)
      (second (quadraticMap c) w)) = fderiv ℝ (quadraticMap c) :=
    funext fun _ => (fderiv_eq_wirtingerPartsCLM _ _).symm
  rw [he,← he']
  apply regular_smooth (k:=0) ((differentiable_quadraticMap _).contDiff.restrict_scalars ℝ)
    zero_lt_one (fun w => by simp [second_zero (differentiable_quadraticMap c w)])
  exact analytic_det (differentiable_quadraticMap _ _) (by simp [hz])

theorem Preserved.holomorphic (hi : Preserved c μ) (hm : Measurable μ)
    (h : Solution μ p H u v) (hp : 2 ≤ p) (hk : k < 1) (hd : Data μ k R) :
    Differentiable ℂ (H ∘ quadraticMap c ∘ H.symm) := by
  have hc := continuous_quadraticMap c
  apply remove_finite (finite_singleton (H 0)) (H.continuous.comp (hc.comp H.symm.continuous))
  intro x hx
  obtain ⟨b,hb,he⟩ := h.borel_parts hm
  have hr := regular_quadratic c (show H.symm x ≠ 0 from fun e =>
    hx ((H.apply_symm_apply x).symm.trans (congrArg H e)))
  have hw := hr.chain hc h.continuous hb (energy_of_solution h hp he _)
  apply factor h hp hk hd (h.continuous.comp hc)
    (measurable_pull hc.measurable (measurable_parts (by fun_prop) measurable_const) hb) hw
  filter_upwards [hi] with z hz
  refine ⟨(2*z)*b (quadraticMap c z),?_⟩
  ext1 w
  rw [← mul_assoc (μ z),← hz]
  simp only [pull,ContinuousLinearMap.comp_apply,wirtingerPartsCLM_apply,smul_eq_mul,
    mul_zero,add_zero,map_mul]
  ring

theorem quadratic_lead (c : ℂ) : Leading (quadraticMap c) 2 1 := by
  have hh := ((tendsto_inv₀_cobounded (α:=ℂ)).pow 2).const_mul c
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  have ht := hh.const_add 1
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hz
  rw [quadraticMap,add_div,div_self (pow_ne_zero _ hz),div_eq_mul_inv,inv_pow]

def centered (H : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := H.trans (Homeomorph.addRight (-(H 0)))

theorem center_apply (H : ℂ ≃ₜ ℂ) (z : ℂ) : centered H z = H z - H 0 := rfl

theorem center_plane (h : PlaneQC H) : PlaneQC (centered H) := by
  let G := H.trans (affine 1 (-(H 0)) one_ne_zero)
  have he : centered H = G := Homeomorph.ext fun z => by
    change H z + -(H 0) = 1 * H z + -(H 0)
    rw [one_mul]
  rw [he]
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨⟨C,hC,fun L hL =>
    ⟨affine_qc (hb L hL).1 one_ne_zero _,affine_inverse (fun S hs => (hb S hs).2) one_ne_zero _ hL⟩⟩,
    fun L x hx => affine_direct (h.direct L x hx) one_ne_zero _⟩

theorem center_formula {P : ℂ[X]} (hd : P.natDegree = 2) (hl : P.leadingCoeff = 1)
    (he : ∀ z, H (quadraticMap c z) = P.eval (H z)) :
    Semiconj (centered H) (quadraticMap c) (quadraticMap (centered H c)) := by
  have h2 : P.coeff 2 = 1 := by rw [← hd,coeff_natDegree,hl]
  have hp (z) : H (quadraticMap c z) = (H z)^2 + P.coeff 1 * H z + P.coeff 0 := by
    rw [he,eval_eq_sum_range,hd]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,h2]
    ring
  have hs : ∀ᶠ z : ℂ in 𝓝[≠] 0, H z + H (-z) + P.coeff 1 = 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hh := hp (-z)
    rw [show quadraticMap c (-z) = quadraticMap c z by simp [quadraticMap],hp] at hh
    have hn : H z - H (-z) ≠ 0 := sub_ne_zero.mpr (H.injective.ne (by
      intro h; exact hz (show z = 0 by linear_combination h / 2)))
    apply (mul_eq_zero.mp (show (H z-H (-z)) * (H z+H (-z)+P.coeff 1) = 0 by
      linear_combination hh)).resolve_left hn
  have ht : Continuous (fun z => H z + H (-z) + P.coeff 1) := by fun_prop
  have h0 := tendsto_nhds_unique (ht.continuousWithinAt (s:={(0:ℂ)}ᶜ) (x:=0)).tendsto
    (tendsto_const_nhds.congr' (hs.mono fun _ hz => hz.symm))
  simp only [neg_zero] at h0
  have hc := hp 0
  rw [quadraticMap_zero_right] at hc
  intro z
  rw [center_apply,center_apply,center_apply,hp,hc]
  unfold quadraticMap
  linear_combination (H z - H 0) * h0

theorem Preserved.conjugacy (hi : Preserved c μ) (hm : Measurable μ)
    (h : Solution μ p H u v) (hp : 2 ≤ p) (hk : k < 1) (hd : Data μ k R) :
    Semiconj (centered H) (quadraticMap c) (quadraticMap (centered H c)) := by
  obtain ⟨P,hP,hL,he⟩ := ((quadratic_lead c).conjugate (by decide) h.infinity).polynomial
    (hi.holomorphic hm h hp hk hd) (by decide) one_ne_zero
  exact center_formula hP hL fun z => by simpa using congrFun he (H z)

theorem centered_filled (h : Semiconj H (quadraticMap c) (quadraticMap d)) :
    H '' filled c = filled d := by
  apply conjugate_filled (P:=quadraticPoly c) (Q:=quadraticPoly d) (H:=H)
  simpa only [eval_quadraticPoly] using h

theorem centered_mem (hc : c ∈ mandelbrotSet) (h : Semiconj H (quadraticMap c) (quadraticMap d))
    (h0 : H 0 = 0) : d ∈ mandelbrotSet := by
  rw [mem_mandelbrotSet_iff] at hc ⊢
  change (0:ℂ) ∈ filled d
  rw [← centered_filled h,← h0]
  exact mem_image_of_mem H hc

end LeanLibrary.Tuning
