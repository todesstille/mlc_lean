module

public import LeanLibrary.ComplexDynamics.SignedFamily.Result
public import LeanLibrary.ComplexDynamics.DigitTime.Result

/-! The two inverse parameter changes with a common error bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DigitReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem reflection_branch (hr : 0 < r) :
    Branch (fun z => -z) (fun z => -z) r := by
  have hc : 0 < lossR r := by unfold lossR;positivity
  refine ⟨hr,fun _ _ => analyticAt_id.neg,fun _ _ => neg_neg _,?_,?_,?_⟩
  · intro z _
    rw [norm_neg]
    linarith [norm_nonneg z]
  · intro z _
    simp only [neg_add_cancel,norm_zero]
    positivity
  intro z _
  have he : deriv (fun z : ℂ => -z) z = -1 := (hasDerivAt_id' z).neg.deriv
  rw [he,neg_add_cancel,norm_zero]
  positivity

theorem unorient {k : ℝ} (ht : SectorTime k a r) :
    sector a ∧ ‖a⁻¹ + (k:ℂ)‖ ≤ 2 * errDigit r := by
  obtain ⟨hn,hc,he,_⟩ := ht
  by_cases hk : k < 0
  · simp only [oriented,ite_eq_left hk,abs_of_neg hk,ofReal_neg,sub_neg_eq_add] at hn hc he
    exact ⟨⟨hn,hc.trans (le_abs_self _)⟩,he⟩
  simp only [oriented,ite_eq_right hk,abs_of_nonneg (le_of_not_gt hk),angleMirror] at hn hc he
  refine ⟨⟨by simpa using hn,?_⟩,?_⟩
  · simp at hc
    exact hc.trans (neg_le_abs _)
  rw [show (-conj a)⁻¹-(k:ℂ) = -conj (a⁻¹+(k:ℂ)) by
    rw [map_add,map_inv₀,conj_ofReal,inv_neg];ring,norm_neg,norm_conj] at he
  exact he

theorem data (h : Chart b g m r) (hm : Large r m) (hv : v ∈ ball (0:ℂ) r) :
    sector (digit g m v) ∧ ‖(digit g m v)⁻¹+(m:ℂ)‖ ≤ 2 * errDigit r := by
  have he : ((m:ℝ):ℂ) = m := ofReal_intCast m
  rw [← he] at h hm ⊢
  exact unorient (chart_sector h hm hv)

def parameter (F : ℂ → ℂ → ℂ) (r : ℝ) (s : ℂ) (m : ℤ) (v : ℂ) :=
  if s = 1 then fraction m v else digit (chi F r) m v

structure Change (F : ℂ → ℂ → ℂ) (r : ℝ) (s : ℂ) (m : ℤ) (A : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ A (ball 0 r)
  injective : InjOn A (ball 0 r)
  maps : MapsTo A (ball 0 r) (ball 0 (r/2))
  value : ∀ v ∈ ball (0:ℂ) r, ‖A v-s*(m:ℂ)⁻¹‖ ≤ errDigit r / ‖(m:ℂ)‖^2
  slope : ∀ v ∈ ball (0:ℂ) r, ‖deriv A v-s*((m:ℂ)⁻¹)^2‖ ≤ errDigit r / ‖(m:ℂ)‖^3
  sectorial : ∀ v ∈ ball (0:ℂ) r, sector (A v)
  reciprocal : ∀ v ∈ ball (0:ℂ) r, ‖(A v)⁻¹-s*m‖ ≤ 2*errDigit r
  output : ∀ v ∈ ball (0:ℂ) r, -angle (F (A v)) (A v) s = v-m

theorem change (hr : SmallAngles r) (hf : HolomorphicBase F r)
    (hs : Sign s) (hm : Large r m) : Change F r s m (parameter F r s m) := by
  rcases hs with rfl|rfl
  · have h := chart_of_branch (reflection_branch hr.pos) hr.small hm
    let T := digit (fun z => -z) m
    have ht : parameter F r 1 m = fun v => -T v := by
      funext v
      simp [T,parameter,digit]
    rw [ht]
    refine ⟨fun _ hv => (h.analytic _ hv).neg,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun _ hx _ hy he => h.injective hx hy (neg_injective he)
    · intro v hv
      simpa only [mem_ball_zero_iff,norm_neg] using h.maps hv
    · intro v hv
      rw [one_mul,neg_sub_left,norm_neg,add_comm]
      exact h.value _ hv
    · intro v hv
      have hd : deriv (fun v => -T v) v = -deriv T v := (h.analytic _ hv).differentiableAt.hasDerivAt.neg.deriv
      rw [one_mul,hd,
        neg_sub_left,norm_neg,add_comm]
      exact h.slope _ hv
    · intro v hv
      simpa [sector] using (data h hm hv).1
    · intro v hv
      rw [inv_neg,one_mul,neg_sub_left,norm_neg,add_comm]
      exact (data h hm hv).2
    intro v hv
    simpa [angle,T] using h.output _ hv
  have h := chart_of_branch (beta_inverse hr hf) hr.small hm
  rw [show parameter F r (-1) m = digit (chi F r) m by
    funext v;norm_num [parameter]]
  refine ⟨h.analytic,h.injective,h.maps,?_,?_,fun _ hv => (data h hm hv).1,?_,?_⟩
  · intro v hv
    simpa using h.value _ hv
  · intro v hv
    simpa using h.slope _ hv
  · intro v hv
    simpa using (data h hm hv).2
  intro v hv
  simpa [angle,betaFamily,show (-1:ℂ) ≠ 1 by norm_num] using h.output _ hv

end LeanLibrary.DigitReturn
