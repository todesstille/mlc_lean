module

public import LeanLibrary.ComplexDynamics.Tuning.RootEscape

/-! An analytic companion multiplier at the fold of a primitive root. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization
open LeanLibrary.ParabolicRoots LeanLibrary.BoundaryExtension LeanLibrary.CardioidPortrait
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.ReturnFilledSet LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnLocus LeanLibrary.CanonicalRays

variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

open Bornology LeanLibrary.FixedPairUniqueness

variable {B : ℝ}

/-- Local deck involution of a simple critical point. -/
theorem folded_chart (ha : AnalyticAt ℂ g 1) (h0 : deriv g 1 = 0)
    (h2 : deriv (deriv g) 1 ≠ 0) :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p 1 ∧ p 1 = 1 ∧ deriv p 1 = -1 ∧
      ∀ᶠ t in 𝓝 (1:ℂ), g (p t) = g t ∧ p (p t) = t := by
  let H := dslope (dslope g 1) 1
  have hh : AnalyticAt ℂ H 1 := (ha.dslope 1).dslope 1
  have hn : H 1 ≠ 0 := by
    rw [show H 1 = deriv (dslope g 1) 1 from dslope_same _ _,first_quotient_derivative ha]
    exact div_ne_zero h2 two_ne_zero
  obtain ⟨s,hs,hs',he⟩ := analytic_square_root hh hn
  let k := fun t : ℂ => (t-1)*s t
  have hk : AnalyticAt ℂ k 1 := (analyticAt_id.fun_sub analyticAt_const).fun_mul hs
  have hv : k 1 = 0 := by simp [k]
  have hd : HasDerivAt k (s 1) 1 := by
    simpa using ((hasDerivAt_id' (1:ℂ)).sub_const 1).fun_mul hs.differentiableAt.hasDerivAt
  have hq : ∀ᶠ t in 𝓝 (1:ℂ), k t ^ 2 = g t - g 1 := by
    filter_upwards [he] with t ht
    have hu : (t-1) * H t = dslope g 1 t - dslope g 1 1 := sub_smul_dslope (dslope g 1) 1 t
    rw [dslope_same,h0,sub_zero] at hu
    rw [show k t = (t-1)*s t from rfl,show ((t-1)*s t)^2 = (t-1)*((t-1)*(s t)^2) by ring,ht,hu]
    exact sub_smul_dslope g _ _
  obtain ⟨l,hl⟩ := coordinate_of_regular hk (hd.deriv.trans_ne hs')
  have hl' : AnalyticAt ℂ l 0 := hv ▸ hl.inverse
  have hl0 : l 0 = 1 := by rw [← hv]; exact hl.left.self_of_nhds
  have ht : Tendsto (fun t => -k t) (𝓝 1) (𝓝 0) := by
    simpa only [hv,neg_zero] using hk.continuousAt.tendsto.neg
  let p := fun t => l (-k t)
  have hp : AnalyticAt ℂ p 1 := hl'.comp_of_eq hk.neg (by simp [hv])
  have hp0 : p 1 = 1 := by simp [p,hv,hl0]
  have hr : ∀ᶠ t in 𝓝 (1:ℂ), k (p t) = -k t :=
    ht.eventually (show ∀ᶠ t in 𝓝 (0:ℂ), k (l t) = t from hv ▸ hl.right)
  refine ⟨p,hp,hp0,?_,?_⟩
  · have hh' := (hd.comp_of_eq 1 hp.differentiableAt.hasDerivAt hp0.symm).deriv
    have hm : k ∘ p =ᶠ[𝓝 1] -k := hr
    rw [hm.deriv_eq,hd.neg.deriv] at hh'
    exact mul_left_cancel₀ hs' (by rw [← hh',mul_neg_one])
  · have hpt := hp.continuousAt.tendsto
    rw [hp0] at hpt
    filter_upwards [hr,hl.left,hq,hpt.eventually hq] with t ht ht' hq' hq''
    rw [ht,neg_sq,hq'] at hq''
    exact ⟨sub_left_inj.mp hq''.symm,by unfold p at *; rw [ht,neg_neg,ht']⟩

/-- A companion multiplier rules out a full half-disk of approaches
to the parabolic parameter whenever the return has no attracting point. -/
def Companion (n : ℕ) (g p : ℂ → ℂ) (r : ℝ) : Prop :=
  AnalyticAt ℂ p 1 ∧ p 1 = 1 ∧ deriv p 1 = -(r:ℂ) ∧
    ∀ᶠ t in 𝓝[≠] (1:ℂ), NoAttractor n (g t) → 1 ≤ ‖p t‖

theorem primitive_companion (hb : Branch n w z 1 g) (h0 : deriv g 1 = 0)
    (h2 : deriv (deriv g) 1 ≠ 0) : ∃ p, Companion n g p 1 := by
  obtain ⟨p,ha,hv,hd,he⟩ := folded_chart hb.analytic h0 h2
  have ht := ha.continuousAt.tendsto
  rw [hv] at ht
  refine ⟨p,ha,hv,by simpa using hd,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds he,mem_nhdsWithin_of_mem_nhds
    (ht.eventually hb.realizes)] with t h h' hn
  by_contra! hlt
  obtain ⟨y,hy,hy'⟩ := h' (mem_ball_zero_iff.mpr hlt)
  rw [h.1] at hy hy'
  exact hlt.not_ge (hy' ▸ hn y (hy ▸ iterate_minimalPeriod))

end LeanLibrary.Tuning
