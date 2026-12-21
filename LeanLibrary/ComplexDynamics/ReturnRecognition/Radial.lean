module

public import LeanLibrary.ComplexDynamics.ReturnRecognition.Power

/-! Transport of a tangent multiplier branch to the radial parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnRecognition

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem compare (hj : AnalyticAt ℂ J 0) (hh : AnalyticAt ℂ H 1)
    (he : J 0 = H 1) (hd : deriv J 0 = kappa * deriv H 1) (hn : deriv H 1 ≠ 0) :
    ∃ B, B 1 = 0 ∧ HasDerivAt B kappa⁻¹ 1 ∧
      (∀ᶠ u in 𝓝 (1:ℂ), J (B u) = H u) ∧ HasDerivAt (turn ∘ B) 1 1 := by
  have hj' := hj.hasStrictDerivAt
  have hne := hd.trans_ne (mul_ne_zero kappa_size.2.2 hn)
  let f := hj'.localInverse J (deriv J 0) 0 hne
  have h₀ : f (J 0) = 0 := (hj'.eventually_left_inverse hne).self_of_nhds
  have hb : f (H 1) = 0 := he ▸ h₀
  have hi : HasDerivAt f (deriv J 0)⁻¹ (H 1) := by
    rw [← he]
    exact (hj'.to_localInverse hne).hasDerivAt
  have he' : HasDerivAt (f ∘ H) kappa⁻¹ 1 := by
    convert hi.comp 1 hh.differentiableAt.hasDerivAt using 1
    rw [hd,mul_inv]
    field_simp
  refine ⟨f ∘ H,hb,he',?_,?_⟩
  · have ht : Tendsto H (𝓝 1) (𝓝 (J 0)) := he.symm ▸ hh.continuousAt.tendsto
    exact ht.eventually (hj'.eventually_right_inverse hne)
  have ht : HasDerivAt turn kappa ((f ∘ H) 1) := by
    rw [comp_apply,hb]
    exact turn_jet.2.2
  simpa only [mul_inv_cancel₀ kappa_size.2.2] using ht.comp 1 he'

theorem radial_bounds (hB : B 1 = 0) (h : HasDerivAt (turn ∘ B) 1 1) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, (t:ℂ) ∈ disk ∧ ‖turn (B t)‖ < 1 ∧
      ‖(t:ℂ)‖^2 < ‖turn (B t)‖ := by
  have hc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := (1:ℝ)) (s := Iio 1)).tendsto
  filter_upwards [hc.eventually (h.isLittleO.def (by norm_num : (0:ℝ) < 1/4)),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with t hh ht hl
  change t < 1 at ht
  apply radial hl ht
  simp only [comp_apply,hB,turn_jet.2.1,smul_eq_mul,mul_one,sub_sub_sub_cancel_right] at hh
  rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr ht)] at hh
  linarith

end LeanLibrary.ReturnRecognition
