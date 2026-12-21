module

public import LeanLibrary.ComplexDynamics.Tuning.Matching
public import LeanLibrary.ComplexDynamics.Tuning.MotionRigidity

/-! A holomorphic tubing for iterated quadratics, obtained by lifting
the identity one quadratic factor at a time near the diagonal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}

variable {n : ℕ} {c : ℂ}

/-- The selected branch is anchored at the input, rather than at an
arbitrary square root of the output. -/
def liftAt (c : ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => Prod.snd
  | n+1 => fun p => p.2 * Complex.exp (Complex.log
      ((liftAt c n (p.1, quadraticMap c p.2) - p.1) / p.2^2) / 2)

theorem lift_base (n : ℕ) (c z : ℂ) : liftAt c n (c,z) = z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    by_cases hz : z = 0
    · simp [liftAt,hz]
    simp [liftAt,ih,quadraticMap,hz]

theorem lift_regular (hn : deriv ((quadraticMap c)^[n]) z ≠ 0) :
    AnalyticAt ℂ (liftAt c n) (c,z) ∧
    ∀ᶠ p : ℂ × ℂ in 𝓝 (c,z), (quadraticMap p.1)^[n] (liftAt c n p) = (quadraticMap c)^[n] p.2 := by
  induction n generalizing z with
  | zero => exact ⟨analyticAt_snd,.of_forall fun _ => rfl⟩
  | succ n ih =>
    rw [iterate_succ,deriv_comp _ ((differentiable_quadraticMap c).iterate n _)
      (differentiable_quadraticMap c _),(hasDerivAt_quadraticMap _ _).deriv] at hn
    have hz : z ≠ 0 := fun h => hn (by simp [h])
    obtain ⟨ha,he⟩ := ih (z:=quadraticMap c z) (left_ne_zero_of_mul hn)
    let Y := fun p : ℂ × ℂ => (p.1,quadraticMap c p.2)
    let W := fun p : ℂ × ℂ => (liftAt c n (Y p) - p.1)/p.2^2
    have hy : AnalyticAt ℂ Y (c,z) :=
      analyticAt_fst.prod ((analyticAt_snd.pow 2).add analyticAt_const)
    have hw : AnalyticAt ℂ W (c,z) := ((ha.comp_of_eq hy rfl).sub analyticAt_fst).div
      (analyticAt_snd.pow 2) (pow_ne_zero 2 hz)
    have h1 : W (c,z) = 1 := by simp [W,Y,lift_base,quadraticMap,hz]
    refine ⟨analyticAt_snd.mul (((hw.clog (h1.symm ▸ one_mem_slitPlane)).div
      analyticAt_const two_ne_zero).cexp),?_⟩
    filter_upwards [hy.continuousAt.eventually he,hw.continuousAt.eventually_ne
      (show W (c,z) ≠ 0 by rw [h1]; exact one_ne_zero),
      continuous_snd.continuousAt.eventually_ne (show (c,z).2 ≠ 0 from hz)] with p hp hw' hz'
    have hq : quadraticMap p.1 (liftAt c (n+1) p) = liftAt c n (Y p) := by
      change (p.2 * Complex.exp (Complex.log (W p)/2))^2 + p.1 = _
      rw [mul_pow,← Complex.exp_nat_mul, Nat.cast_ofNat,
        mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),Complex.exp_log hw']
      dsimp only [W]
      field_simp
      ring
    rw [iterate_succ_apply,iterate_succ_apply,hq]
    exact hp

variable {φ : ℂ → ℂ} {Y : ℂ × ℂ → ℂ}

def blend (φ : ℂ → ℂ) (Y : ℂ × ℂ → ℂ) (t z : ℂ) :=
  z + φ z * (Y (t,z) - z)

theorem blend_base (φ : ℂ → ℂ) (c : ℂ) (n : ℕ) : blend φ (liftAt c n) c = id := by
  ext1 z
  simp [blend,lift_base]

theorem blend_outside (hz : z ∉ tsupport φ) (t : ℂ) : blend φ Y t =ᶠ[𝓝 z] id := by
  filter_upwards [isClosed_tsupport φ |>.isOpen_compl |>.eventually_mem hz] with y hy
  have h : φ y = 0 := notMem_support.mp fun ha => hy (subset_closure ha)
  simp [blend,h]

theorem blend_smooth (hφ : ContDiff ℝ 1 φ) (ht : z ∈ tsupport φ → AnalyticAt ℂ Y (t,z)) :
    ContDiffAt ℝ 1 (uncurry (blend φ Y)) (t,z) := by
  by_cases hz : z ∈ tsupport φ
  · have hc : ContDiffAt ℝ 1 Y (t,z) := (ht hz).contDiffAt.restrict_scalars _
    exact contDiffAt_snd.add ((hφ.contDiffAt.comp _ contDiffAt_snd).mul (hc.sub contDiffAt_snd))
  apply contDiffAt_snd.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    ((isClosed_tsupport φ).isOpen_compl.eventually_mem hz)] with p hp
  exact (blend_outside (Y:=Y) hp p.1).eq_of_nhds

theorem blend_differential (hφ : ContDiff ℝ 1 φ)
    (ht : z ∈ tsupport φ → AnalyticAt ℂ Y (t,z)) (v : ℂ) :
    DifferentiableAt ℂ (fun a => fderiv ℝ (blend φ Y a) z v) t := by
  by_cases hz : z ∈ tsupport φ
  · let i := fun a : ℂ => (a,z)
    have hi : DifferentiableAt ℂ i t := differentiableAt_id.prodMk (differentiableAt_const _)
    have ha := ht hz
    have hu := (ha.differentiableAt.comp t hi).sub_const z
    have hd := ((ha.fderiv.differentiableAt.comp t hi).clm_apply
      (differentiableAt_const ((0:ℂ),v))).sub_const v
    apply ((differentiableAt_const v).add ((hd.const_mul (φ z)).add
      (hu.mul_const (fderiv ℝ φ z v)))).congr_of_eventuallyEq
    filter_upwards [hi.continuousAt.eventually ha.eventually_analyticAt] with a h
    have hs := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z
      ((hasFDerivAt_const (𝕜:=ℝ) a z).prodMk (hasFDerivAt_id z))
    have h' := (hasFDerivAt_id (𝕜:=ℝ) z).add
      ((hφ.differentiable one_ne_zero z).hasFDerivAt.mul (hs.sub (hasFDerivAt_id z)))
    change fderiv ℝ (blend φ Y a) z v = _
    have he : fderiv ℝ (blend φ Y a) z = _ := h'.fderiv
    rw [he]
    simp [ContinuousLinearMap.comp_apply,smul_eq_mul,i]
  have he : (fun a => fderiv ℝ (blend φ Y a) z v) = fun _ => v := by
    funext a
    rw [(blend_outside (Y:=Y) hz a).fderiv_eq,fderiv_id]
    rfl
  rw [he]
  exact differentiableAt_const _

theorem blend_parts (hφ : ContDiff ℝ 1 φ) (ht : z ∈ tsupport φ → AnalyticAt ℂ Y (t,z)) :
    DifferentiableAt ℂ (fun a => first (blend φ Y a) z) t ∧
    DifferentiableAt ℂ (fun a => second (blend φ Y a) z) t := by
  have hr := blend_differential hφ ht 1
  have hi := (blend_differential hφ ht (I • (1:ℂ))).const_smul I
  simp only [first,second,wirtingerDeriv_apply,conjWirtingerDeriv_apply]
  exact ⟨(hr.sub hi).const_smul (2:ℂ)⁻¹,(hr.add hi).const_smul (2:ℂ)⁻¹⟩

end Variation

end LeanLibrary.Tuning
